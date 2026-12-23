module

public import Bost.LocallyCompact.CosetReducedWindowBorel
public import Bost.LocallyCompact.CosetExteriorSeparation
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff

namespace Bost.LocallyCompact.Timeline

variable {X : Type*} [DecidableEq X]

def beforeWindowCut (w : WindowCoordinates X) (i : ℕ) : X :=
  if i = 0 then w.1 else (w.2.2 (i-1)).2

def afterWindowCut (w : WindowCoordinates X) (i : ℕ) : X := (w.2.2 i).2

omit [DecidableEq X] in
theorem beforeWindowCut_ne_after (o : X) {w : WindowCoordinates X} (hw : w ∈ ReducedWindow o)
    (i : ℕ) (hi : i < w.2.1) : beforeWindowCut w i ≠ afterWindowCut w i := by
  cases i with
  | zero => simpa [beforeWindowCut,afterWindowCut] using hw.2.2.1 hi
  | succ i =>
    simpa only [beforeWindowCut,afterWindowCut,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one] using hw.2.2.2.1 i hi

def windowCutDerivative (φ : ℝ → ℝ) (a : X) (w : WindowCoordinates X) (i : ℕ) : ℝ :=
  φ (w.2.2 i).1 * ((if beforeWindowCut w i = a then 1 else 0) - (if afterWindowCut w i = a then 1 else 0))

def windowExterior {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X)
    (z : WindowCoordinates X × Finset ℕ) : ℝ :=
  if h : z.2.card = d then
    Matrix.det (Matrix.of fun i j => windowCutDerivative (φ i) (a i) z.1 (z.2.orderEmbOfFin h j))
  else 0

variable [TopologicalSpace X] [DiscreteTopology X]

omit [DecidableEq X] [DiscreteTopology X] in
private theorem continuous_beforeWindowCut (i : ℕ) : Continuous fun w : WindowCoordinates X => beforeWindowCut w i := by
  unfold beforeWindowCut
  split
  · exact continuous_fst
  · exact continuous_snd.comp ((continuous_apply _).comp (continuous_snd.comp continuous_snd))

omit [DecidableEq X] [DiscreteTopology X] in
private theorem continuous_afterWindowCut (i : ℕ) : Continuous fun w : WindowCoordinates X => afterWindowCut w i :=
  continuous_snd.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

theorem continuous_windowCutDerivative {φ : ℝ → ℝ} (hφ : Continuous φ) (a : X) (i : ℕ) :
    Continuous fun w : WindowCoordinates X => windowCutDerivative φ a w i := by
  have hleft : Continuous (fun b : X => if b = a then (1:ℝ) else 0) := continuous_of_discreteTopology
  have htime : Continuous (fun w : WindowCoordinates X => (w.2.2 i).1) :=
    continuous_fst.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  exact (hφ.comp htime).mul ((hleft.comp (continuous_beforeWindowCut i)).sub
    (hleft.comp (continuous_afterWindowCut i)))

theorem continuous_windowExterior {d : ℕ} {φ : Fin d → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i))
    (a : Fin d → X) (J : Finset ℕ) : Continuous fun w : WindowCoordinates X => windowExterior φ a (w,J) := by
  by_cases hJ : J.card = d
  · simp only [windowExterior,hJ,dite_true]
    exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      continuous_windowCutDerivative (hφ i) (a i) (J.orderEmbOfFin hJ j))
  · simp only [windowExterior,hJ,dite_false]
    exact continuous_const

theorem measurable_windowExterior [MeasurableSpace X] [BorelSpace X] [Countable X]
    {d : ℕ} {φ : Fin d → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i)) (a : Fin d → X) :
    Measurable (windowExterior φ a) := by
  intro E hE
  have he : windowExterior φ a ⁻¹' E = ⋃ J : Finset ℕ,
      Prod.fst ⁻¹' ((fun w => windowExterior φ a (w,J)) ⁻¹' E) ∩ Prod.snd ⁻¹' {J} := by
    ext ⟨w,K⟩
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    exact ⟨fun h => ⟨K,h,rfl⟩,fun ⟨J,h,hKJ⟩ => by subst hKJ; exact h⟩
  rw [he]
  exact MeasurableSet.iUnion fun J =>
    (measurable_fst ((continuous_windowExterior hφ a J).measurable hE)).inter
      (measurable_snd (measurableSet_singleton J))

omit [TopologicalSpace X] [DiscreteTopology X] in
theorem norm_windowExterior_le {d : ℕ} {φ : Fin d → ℝ → ℝ} (hφ : ∀ i t, ‖φ i t‖ ≤ 1)
    (a : Fin d → X) (z : WindowCoordinates X × Finset ℕ) :
    ‖windowExterior φ a z‖ ≤ Fintype.card (Equiv.Perm (Fin d)) := by
  unfold windowExterior
  split_ifs with h
  · rw [Matrix.det_apply']
    refine (norm_sum_le _ _).trans ?_
    have hb (j : Fin d) (i : Fin d) :
        ‖windowCutDerivative (φ i) (a i) z.1 (z.2.orderEmbOfFin h j)‖ ≤ 1 := by
      unfold windowCutDerivative
      rw [norm_mul]
      refine (mul_le_mul (hφ i _) ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      by_cases ha : beforeWindowCut z.1 (z.2.orderEmbOfFin h j) = a i <;>
        by_cases hb : afterWindowCut z.1 (z.2.orderEmbOfFin h j) = a i <;>
        simp [ha,hb]
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin d), (1:ℝ) := Finset.sum_le_sum fun σ _ => by
        have hσ : ‖((↑(Equiv.Perm.sign σ) : ℤ):ℝ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [norm_mul,hσ,one_mul,norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i (σ i))
      _ = _ := by simp
  · simp

private theorem timeBump_near {n : ℕ} (v : Fin n → ℝ) (hv : Injective v)
    (hV : ∀ i, v i ∈ Ioo (-1:ℝ) 0) (k : Fin n) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ioo (-1:ℝ) 0 ∧
      (∀ t, ‖φ t‖ ≤ 1) ∧ ∀ᶠ w in 𝓝 v, ∀ i, φ (w i) = if i = k then 1 else 0 := by
  let U := Ioo (-1:ℝ) 0 \ (v '' (({k} : Set (Fin n))ᶜ))
  have hU : IsOpen U := isOpen_Ioo.sdiff ((Set.toFinite _).image v).isClosed
  have hk : v k ∈ U := ⟨hV k,by rintro ⟨j,hj,he⟩; exact hj (mem_singleton_iff.mpr (hv he))⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU (v k) hk
  let f : ContDiffBump (v k) := ⟨r/4,r/2,by positivity,by linarith⟩
  have hts : tsupport (f : ℝ → ℝ) ⊆ U := by
    rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r/2 < r; linarith)).trans hball
  refine ⟨f,f.contDiff,fun t ht => (hts ht).1,fun t => by rw [Real.norm_of_nonneg f.nonneg]; exact f.le_one,?_⟩
  have hnear (i : Fin n) : ∀ᶠ w in 𝓝 v, dist (w i) (v i) < r/4 := by
    have h := (continuous_apply i).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (v i) (show (0:ℝ) < r/4 by positivity))
    exact h
  filter_upwards [Filter.eventually_all.mpr hnear] with w hw i
  by_cases hi : i = k
  · subst i
    simp only [ite_true]
    exact f.one_of_mem_closedBall (Metric.mem_closedBall.mpr (hw k).le)
  · rw [ite_eq_right hi]
    apply Function.notMem_support.mp
    intro h
    have hfar : r ≤ dist (v i) (v k) := le_of_not_gt
      (fun e => (hball (Metric.mem_ball.mpr e)).2 ⟨i,fun h => hi (mem_singleton_iff.mp h),rfl⟩)
    have hclose : dist (w i) (v k) < r/2 := by simpa only [f.support_eq,Metric.mem_ball] using h
    linarith [dist_triangle (v i) (w i) (v k),dist_comm (v i) (w i),hw i]

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
private theorem mark_mem_range {w : WindowCoordinates X} {J : Finset ℕ}
    (hJ : J ⊆ Finset.range w.2.1) (j : Fin J.card) : J.orderEmbOfFin rfl j < w.2.1 :=
  Finset.mem_range.mp (hJ (J.orderEmbOfFin_mem rfl j))

theorem exists_windowExterior_near (o : X) (w : ReducedWindow o)
    (J : Finset ℕ) (hJ : J ⊆ Finset.range w.val.2.1) :
    ∃ (φ : Fin J.card → ℝ → ℝ) (a : Fin J.card → X) (U : Set (ReducedWindow o)),
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ tsupport (φ i) ⊆ Ioo (-1:ℝ) 0 ∧ ∀ t, ‖φ i t‖ ≤ 1) ∧
      IsOpen U ∧ w ∈ U ∧ ∀ z ∈ U, ∀ K, windowExterior φ a (z.val,K) = if K = J then 1 else 0 := by
  let c (i : Fin J.card) : Fin w.val.2.1 := ⟨J.orderEmbOfFin rfl i,mark_mem_range hJ i⟩
  let v (k : Fin w.val.2.1) := (w.val.2.2 k.val).1
  have hv : Injective v := Function.Injective.of_lt_imp_ne fun i j h =>
    ne_of_lt (w.property.2.1 i.val j.val h j.isLt)
  choose φ hφ hsupport hb hnear using fun i => timeBump_near v hv (fun j => w.property.1 j.val j.isLt) (c i)
  let cuts (z : ReducedWindow o) (i : Fin w.val.2.1) := (z.val.2.2 i.val).1
  have hcuts : Continuous cuts := continuous_pi fun i => continuous_fst.comp
    ((continuous_apply i.val).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have hcut : ∀ᶠ z in 𝓝 w, ∀ i k, φ i (cuts z k) = if k = c i then 1 else 0 :=
    (hcuts.continuousAt.eventually (Filter.eventually_all.mpr hnear))
  let a (i : Fin J.card) := beforeWindowCut w.val (c i).val
  have hleft (i : Fin J.card) :
      ∀ᶠ z in 𝓝 w, beforeWindowCut z.val (c i).val = a i :=
    ((continuous_beforeWindowCut _).comp continuous_subtype_val).continuousAt
      ((isOpen_discrete ({a i} : Set X)).mem_nhds (mem_singleton _))
  have hright (i : Fin J.card) :
      ∀ᶠ z in 𝓝 w, afterWindowCut z.val (c i).val = afterWindowCut w.val (c i).val :=
    ((continuous_afterWindowCut _).comp continuous_subtype_val).continuousAt
      ((isOpen_discrete ({afterWindowCut w.val (c i).val} : Set X)).mem_nhds (mem_singleton _))
  have hsize : ∀ᶠ z in 𝓝 w, z.val.2.1 = w.val.2.1 :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      ((isOpen_discrete ({w.val.2.1} : Set ℕ)).mem_nhds (mem_singleton _))
  have hAll : ∀ᶠ z in 𝓝 w, ∀ K, windowExterior φ a (z.val,K) = if K = J then 1 else 0 := by
    filter_upwards [hcut,Filter.eventually_all.mpr hleft,Filter.eventually_all.mpr hright,hsize]
      with z hz hl hr hs K
    have hentry (i : Fin J.card) (j : ℕ) :
        windowCutDerivative (φ i) (a i) z.val j = if j = (c i).val then 1 else 0 := by
      by_cases hj : j < w.val.2.1
      · let k : Fin w.val.2.1 := ⟨j,hj⟩
        have he := hz i k
        change φ i (z.val.2.2 j).1 = if k = c i then 1 else 0 at he
        unfold windowCutDerivative
        by_cases h : j = (c i).val
        · subst j
          rw [ite_eq_left (Fin.ext rfl)] at he
          rw [ite_eq_left rfl]
          have hne : afterWindowCut w.val (c i).val ≠ a i :=
            (beforeWindowCut_ne_after o w.property _ (c i).isLt).symm
          simp only [he,hl i,hr i,hne,ite_true,ite_false,sub_zero,one_mul]
        · rw [ite_eq_right (fun e => h (congrArg Fin.val e))] at he
          rw [he,zero_mul,ite_eq_right h]
      · have hpad := z.property.2.2.2.2 j (by rw [hs]; omega)
        have hφ₀ : φ i 0 = 0 := Function.notMem_support.mp (fun hp => (lt_irrefl _ (hsupport i (subset_tsupport _ hp)).2))
        have hne : j ≠ (c i).val := fun e => hj (e.symm ▸ (c i).isLt)
        simp only [windowCutDerivative,hpad,hφ₀,zero_mul,ite_eq_right hne]
    by_cases hK : K = J
    · subst K
      simp only [windowExterior,dite_true,ite_true]
      have hdiag : (Matrix.of fun i j => windowCutDerivative (φ i) (a i) z.val
        (J.orderEmbOfFin rfl j)) = (1 : Matrix (Fin J.card) (Fin J.card) ℝ) := by
        ext i j
        simp only [Matrix.of_apply,hentry,c,Matrix.one_apply,(J.orderEmbOfFin rfl).injective.eq_iff,eq_comm]
      rw [hdiag,Matrix.det_one]
    · rw [ite_eq_right hK]
      unfold windowExterior
      split_ifs with hk
      · obtain ⟨i,hiJ,hi⟩ : ∃ i ∈ J, i ∉ K := by
          by_contra! hh
          exact hK (Finset.eq_of_subset_of_card_le hh hk.le).symm
        obtain ⟨i',hi'⟩ : i ∈ range (J.orderEmbOfFin (k := J.card) rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hiJ
        apply Matrix.det_eq_zero_of_row_eq_zero i'
        intro j
        have hh : K.orderEmbOfFin hk j ≠ (c i').val := fun e =>
          hi ((e.trans hi') ▸ K.orderEmbOfFin_mem hk j)
        simp only [Matrix.of_apply,hentry,ite_eq_right hh]
      · rfl
  obtain ⟨U,hU,hopen,hw⟩ := mem_nhds_iff.mp hAll
  exact ⟨φ,a,U,fun i => ⟨hφ i,hsupport i,hb i⟩,hopen,hw,fun _ hz => hU hz⟩

end Bost.LocallyCompact.Timeline
