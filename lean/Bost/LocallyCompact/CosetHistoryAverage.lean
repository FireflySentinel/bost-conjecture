module

public import Bost.LocallyCompact.HaarStateContinuity
public import Bost.An.Conn.RawValue
public import Bost.An.Rows.Near
public import Bost.An.Rows.UniformOp

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Classical

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops Bost.An.Cn Bost.An.Rows Gr

universe uState
variable {G : Type uState} {X : Type*} [Group G] [MulAction G X]

omit [Group G] in
theorem avg_extend_at_current (E : ℝ → ℝ) (hE : E 0 = 0) (x : History G)
    (c : G) (v : ℤ → ℝ) :
    avg E v (x.extend c) (v 0) = avg E v x.b (v 0) := by
  obtain ⟨j,hj⟩ := exists_bL x.tame
  have hb : bL (x.extend c) = bL x.b := by
    refine bL_eq (x.tame_extend c) (i0 := min j 0) fun i hi => ?_
    rw [History.extend,ite_eq_left (hi.trans (min_le_right _ _)),hj i (hi.trans (min_le_left _ _))]
  rw [avg,avg,hb]
  congr 1
  apply finsum_congr
  intro i
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · simp only [jmp,History.extend,hi.le,ite_true,show i+1 ≤ 0 by omega]
  · simp [hE]
  · simp [jmp,History.extend,hi.not_ge,show ¬ i+1 ≤ 0 by omega,x.tail i hi.le,x.tail (i+1) (by omega),jump]

theorem avg_inserted_at_current (E : ℝ → ℝ) (hE : E 0 = 0)
    {x y : History G} {k : ℤ} (h : Inserted x y k) (v : ℤ → ℝ) :
    avg E (v ∘ collapse k) y.b (v 0) = avg E v x.b (v 0) := by
  have h0 : (v ∘ collapse k) 0 = v 0 := by simp [collapse_of_ge h.old]
  let c : G := 1
  have ht (i : ℤ) : insV k (fun j => v (j+1)) i = (v ∘ collapse k) i := by
    by_cases hi : i < k
    · simp [insV,collapse_apply,hi]
    · simp [insV,collapse_apply,hi]
  have he := avg_ins ((x.tame_extend c).shift 1) E (fun j => v (j+1)) k (y.b k) (v 0)
  rw [funext ht,← h.extend c,avg_shift (x.tame_extend c)] at he
  rw [← avg_extend_at_current E hE x c v,← he,← h0,avg_extend_at_current E hE y c]

def cosetIndicator (o y : X) (c : G) (g : G) : ℝ :=
  if (c⁻¹*g) • o = y then 1 else 0

def cosetHistoryAverage (E : ℝ → ℝ) (o y : X) (x : History G) (c : G) (v : ℤ → ℝ) : ℝ :=
  ev (cosetIndicator o y c) (avg E v x.b (v 0))

theorem cosetHistoryAverage_face (E : ℝ → ℝ) (hE : E 0 = 0) (o y₀ : X)
    {x y : History G} {k : ℤ} (h : Inserted x y k) (c : G) (v : ℤ → ℝ) :
    cosetHistoryAverage E o y₀ y c (v ∘ collapse k) = cosetHistoryAverage E o y₀ x c v := by
  simp only [cosetHistoryAverage,Function.comp_apply,collapse_of_ge h.old]
  exact congrArg (ev (cosetIndicator o y₀ c)) (avg_inserted_at_current E hE h v)

theorem cosetHistoryAverage_chart (E : ℝ → ℝ) (o y : X) (x : History G) (c : G) (v : ℤ → ℝ)
    (s : Finset ℤ) (hs : ∀ i, x.b i ≠ x.b (i+1) → i ∈ s) :
    cosetHistoryAverage E o y x c v =
      cosetIndicator o y c (bL x.b) - ∑ i ∈ s,
        E (v 0-v i)*(cosetIndicator o y c (x.b i)-cosetIndicator o y c (x.b (i+1))) := by
  rw [cosetHistoryAverage,ev_avg x.tame,finsum_eq_sum_of_support_subset _ (s := s)]
  exact fun i hi => hs i fun he => hi (by simp [he])

theorem cosetHistoryAverage_pd_of_old (E : ℝ → ℝ) (o y : X) (x : History G) (c : G) (v : ℤ → ℝ)
    {i : ℤ} (hi : i ≠ 0) {r : ℝ} (hE : ∀ s ≥ r, E s = 1) (hr : r < v 0-v i) :
    Gr.pd i (cosetHistoryAverage E o y x c) v = 0 := by
  let S := x.tame.toFinset
  have hs (j : ℤ) (hj : x.b j ≠ x.b (j+1)) : j ∈ S := x.tame.mem_toFinset.mpr hj
  have he : (fun t => cosetHistoryAverage E o y x c (Function.update v i t)) =ᶠ[𝓝 (v i)]
      (fun _ => cosetHistoryAverage E o y x c v) := by
    filter_upwards [Iio_mem_nhds (show v i < v 0-r by linarith)] with t ht
    rw [cosetHistoryAverage_chart E o y x c _ S hs,cosetHistoryAverage_chart E o y x c v S hs]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.update_of_ne hi.symm]
    by_cases hj : j = i
    · subst j
      rw [Function.update_self,hE _ hr.le,hE _ (by change t < v 0-r at ht; linarith)]
    rw [Function.update_of_ne hj]
  rw [Gr.pd,he.deriv_eq]
  simp

theorem cosetHistoryAverage_pd (E : ℝ → ℝ) (o y : X) (x : History G) (c : G) (v : ℤ → ℝ)
    {i : ℤ} (hi : i ≠ 0) {dE : ℝ} (hE : HasDerivAt E dE (v 0-v i)) :
    Gr.pd i (cosetHistoryAverage E o y x c) v =
      dE*(cosetIndicator o y c (x.b i)-cosetIndicator o y c (x.b (i+1))) := by
  classical
  let S := insert i x.tame.toFinset
  let Δ := fun j => cosetIndicator o y c (x.b j)-cosetIndicator o y c (x.b (j+1))
  let f := fun j s => E (v 0-Function.update v i s j)*Δ j
  have hf (j : ℤ) : HasDerivAt (f j) (if j = i then -dE*Δ j else 0) (v i) := by
    by_cases hj : j = i
    · subst j
      simp only [f,Function.update_self,ite_true]
      have h := (hasDerivAt_id' (v i)).const_sub (v 0)
      simpa only [Function.comp_def,mul_neg,neg_mul,one_mul,mul_one] using (hE.comp (v i) h).mul_const (Δ i)
    · simp only [f,Function.update_of_ne hj,ite_eq_right hj]
      exact hasDerivAt_const _ _
  have hs (j : ℤ) (h : x.b j ≠ x.b (j+1)) : j ∈ S :=
    Finset.mem_insert_of_mem (x.tame.mem_toFinset.mpr h)
  have he (s : ℝ) : cosetHistoryAverage E o y x c (Function.update v i s) =
      cosetIndicator o y c (bL x.b)-∑ j ∈ S, f j s := by
    rw [cosetHistoryAverage_chart E o y x c _ S hs]
    simp only [Function.update_of_ne hi.symm,Δ,f]
  have hd := (hasDerivAt_const (v i) (cosetIndicator o y c (bL x.b))).sub
    (HasDerivAt.fun_sum (u := S) (fun j _ => hf j))
  have hd' := hd.deriv
  unfold Gr.pd
  simp_rw [he]
  have hd'' : deriv (fun t => cosetIndicator o y c (bL x.b) - ∑ j ∈ S, f j t) (v i) = _ :=
    hd'.trans rfl
  rw [hd'',Finset.sum_eq_single i]
  · simp [Δ]
  · intro j _ h; simp [h]
  · exact fun h => False.elim (h (Finset.mem_insert_self _ _))

private theorem cosetHistoryAverage_window (E : ℝ → ℝ) (o y : X) (x : History G) (c : G)
    {v : ℤ → ℝ} (hv : Ordered v) {l : ℤ} (hl : l < 0)
    (hE₀ : E 0 = 0) {r : ℝ} (hE₁ : ∀ t ≥ r, E t = 1) (hleft : r ≤ v 0-v l) :
    cosetHistoryAverage E o y x c v = cosetIndicator o y c (x.b (l+1)) -
      ∑ i ∈ Finset.Ioo l 0,
        E (v 0-v i)*(cosetIndicator o y c (x.b i)-cosetIndicator o y c (x.b (i+1))) := by
  let w := fun i : ℤ => v (min i 0)
  have hw₀ : w 0 = v 0 := by simp [w]
  have hw : avg E v x.b (v 0) = avg E w x.b (v 0) := by
    unfold avg
    congr 1
    apply finsum_congr
    intro i
    by_cases hi : i ≤ 0
    · simp [w,min_eq_left hi]
    · simp [jmp,x.tail i (le_of_not_ge hi),x.tail (i+1) (by omega),jump]
  rw [cosetHistoryAverage,hw,avg_window x.tame hl (fun i hi => ?_) (fun i hi => ?_)]
  · rw [map_sub,ev_single,one_mul,map_sum]
    simp only [map_smul,ev_jmp,smul_eq_mul]
    refine congrArg (fun u => cosetIndicator o y c (x.b (l+1))-u) (Finset.sum_congr rfl fun i hi => ?_)
    have ho := (Finset.mem_Ioo.mp hi).2.le
    simp only [w,min_eq_left ho]
  · apply hE₁
    have hle := hv.mono hi
    change r ≤ v 0-w i
    have hw' : w l = v l := by simp [w,min_eq_left hl.le]
    change w i ≤ w l at hle
    linarith
  · have he : w i = v 0 := by simp [w,min_eq_right hi]
    rw [he,sub_self,hE₀]

theorem cosetHistoryAverage_eq_of_near (E : ℝ → ℝ) (o y₀ : X) {x y : History G} {c d : G}
    {v w : ℤ → ℝ} {l : ℤ} (h : Near x y c d v w l) (hE₀ : E 0 = 0) {r : ℝ}
    (hE₁ : ∀ t ≥ r, E t = 1) (hv : r ≤ v 0-v l) (hw : r ≤ w 0-w l) :
    cosetHistoryAverage E o y₀ x c v = cosetHistoryAverage E o y₀ y d w := by
  rw [cosetHistoryAverage_window E o y₀ x c h.left h.neg hE₀ hE₁ hv,
    cosetHistoryAverage_window E o y₀ y d h.right h.neg hE₀ hE₁ hw]
  congr 1
  · simp only [cosetIndicator,h.letters (l+1) (by omega) (by have := h.neg; omega)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hl,ho⟩ := Finset.mem_Ioo.mp hi
    simp only [cosetIndicator,h.now,h.times i hl ho.le,h.letters i hl ho.le,
      h.letters (i+1) (by omega) (by omega)]

theorem smoothFamily_cosetHistoryAverage {T : Type uState} {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    (o y : X) (x : T → History G) (c : T → G) (s : Finset ℤ)
    (hs : ∀ t i, (x t).b i ≠ (x t).b (i+1) → i ∈ s) :
    SmoothFamily fun t v => cosetHistoryAverage E o y (x t) (c t) v := by
  have hconstant (g : T → G) : SmoothFamily fun t _ => cosetIndicator o y (c t) (g t) :=
    SmoothFamily.const (C := 1) fun t => by unfold cosetIndicator; split <;> norm_num
  simp_rw [cosetHistoryAverage_chart E o y _ _ _ s (hs _)]
  have hneg (F : T → (ℤ → ℝ) → ℝ) (hF : SmoothFamily F) : SmoothFamily (fun t w => -F t w) := by
    simpa only [neg_one_zsmul] using hF.zsmul (-1)
  have hSum : SmoothFamily (fun t v => ∑ i ∈ s, E (v 0-v i)*(cosetIndicator o y (c t) ((x t).b i)-cosetIndicator o y (c t) ((x t).b (i+1)))) := by
    refine SmoothFamily.sum s fun i _ => ?_
    have hdiff := (hconstant (fun t => (x t).b i)).add (hneg _ (hconstant (fun t => (x t).b (i+1))))
    simpa only [sub_eq_add_neg,smul_eq_mul] using hdiff.smul (fun w hw => hE.comp ((hw 0).sub (hw i)))
  simpa only [sub_eq_add_neg] using (hconstant (fun t => bL (x t).b)).add (hneg _ hSum)

theorem integral_historyStep_eq_cosetHistoryAverage (φ : ℝ → ℝ) (hφ : Integrable φ)
    (hφ₁ : (∫ s, φ s) = 1) (o y : X) (x : History G) (c : G) (v : ℤ → ℝ) :
    let E := fun r => ∫ s in Ioi (-r), φ s
    (∫ s, φ s*ev (cosetIndicator o y c) (stepP v x.b (v 0) s)) =
      cosetHistoryAverage E o y x c v := by
  dsimp only
  let s := x.tame.toFinset
  let a := cosetIndicator o y c
  have hs (i : ℤ) (hi : x.b i ≠ x.b (i+1)) : i ∈ s := x.tame.mem_toFinset.mpr hi
  let d := fun i : ℤ => a (x.b i)-a (x.b (i+1))
  have he (i : ℤ) (r : ℝ) : φ r*heav (r-(v i-v 0)) = (Ioi (v i-v 0)).indicator φ r := by
    by_cases h : v i-v 0 < r <;> simp [heav,indicator,sub_pos,h]
  have hsub (r : ℝ) : φ r*ev a (stepP v x.b (v 0) r) = φ r*a (bL x.b) -
      ∑ i ∈ s, ((Ioi (v i-v 0)).indicator φ r)*d i := by
    rw [step_eval x.tame hs,mul_sub,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,he]
  have hI (i : ℤ) (_ : i ∈ s) :
      Integrable (fun r => ((Ioi (v i-v 0)).indicator φ r)*d i) :=
    (hφ.indicator measurableSet_Ioi).mul_const _
  rw [cosetHistoryAverage_chart _ o y x c v s hs]
  rw [show (fun r => φ r*ev a (stepP v x.b (v 0) r)) = _ from funext hsub]
  rw [integral_sub (hφ.mul_const _) (integrable_finsetSum s hI),integral_mul_const,hφ₁,one_mul,
    integral_finsetSum _ hI]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const,integral_indicator measurableSet_Ioi,neg_sub]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul G X]

theorem continuous_cosetHistoryAverage {T : Type*} [TopologicalSpace T] {E : ℝ → ℝ} (hE : Continuous E)
    (o y : X) (x : T → History G) (c : T → G) (v : T → ℤ → ℝ) (s : Finset ℤ)
    (hs : ∀ t i, (x t).b i ≠ (x t).b (i+1) → i ∈ s)
    (hx : ∀ i, Continuous fun t => (x t).b i) (hc : Continuous c) (hv : ∀ i, Continuous fun t => v t i) :
    Continuous fun t => cosetHistoryAverage E o y (x t) (c t) (v t) := by
  let S := insert (0:ℤ) s
  let j₀ := S.min' ⟨0,Finset.mem_insert_self _ _⟩
  have hleft (t : T) : bL (x t).b = (x t).b j₀ :=
    bL_spec (x t).tame fun i hi => Finset.min'_le _ _ (Finset.mem_insert_of_mem (hs t i hi))
  have hlabel (g : T → G) (hg : Continuous g) : Continuous fun t => cosetIndicator o y (c t) (g t) :=
    (continuous_of_discreteTopology (f := fun z : X => (if z = y then 1 else 0 : ℝ))).comp
      ((hc.inv.mul hg).smul (continuous_const (y := o)))
  simp_rw [cosetHistoryAverage_chart E o y _ _ _ s (hs _),hleft]
  exact (hlabel (fun t => (x t).b j₀) (hx j₀)).sub (continuous_finsetSum s fun i _ =>
    (hE.comp ((hv 0).sub (hv i))).mul
      ((hlabel (fun t => (x t).b i) (hx i)).sub (hlabel (fun t => (x t).b (i+1)) (hx (i+1)))))

def cosetCylinderState (E : ℝ → ℝ) (o y : X) : State G ℝ :=
  fun x c v => Gr.scalar (cosetHistoryAverage E o y x c v)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cosetCylinderState_supported (E : ℝ → ℝ) (o y : X) : Supported (cosetCylinderState (G := G) E o y) := by
  intro x c
  constructor
  · intro v w he
    have hJ (i : ℤ) (hi : x.b i ≠ x.b (i+1)) : i ∈ x.cuts := History.mem_cuts.mpr (Or.inr hi)
    simp only [cosetCylinderState,cosetHistoryAverage_chart E o y x c v x.cuts hJ,
      cosetHistoryAverage_chart E o y x c w x.cuts hJ]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [he 0 (by simp),he i hi]
  · intro v I i hi _
    simp only [cosetCylinderState,Gr.scalar_apply,ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cosetCylinderState_faces {E : ℝ → ℝ} (hE : E 0 = 0) (o y : X) :
    Faces (cosetCylinderState (G := G) E o y) := by
  intro x z k h c v hv I hI
  simp only [cosetCylinderState,pull,push_scalar,cosetHistoryAverage_face E hE o y h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cosetCylinderState_smooth {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (o y : X) :
    SmoothState (cosetCylinderState (G := G) E o y) := by
  constructor
  intro T x c s hs I
  by_cases hi : I = ∅
  · simpa only [cosetCylinderState,Gr.scalar_apply,hi,ite_true] using smoothFamily_cosetHistoryAverage hE o y x c s hs
  · simpa only [cosetCylinderState,Gr.scalar_apply,hi,ite_false] using (SmoothFamily.zero (ι := T) (A := ℝ))

theorem cosetCylinderState_continuous {E : ℝ → ℝ} (hE : Continuous E) (o y : X) :
    ContinuousPathState (cosetCylinderState (G := G) E o y) := by
  intro T _ _ x c v s hs hx hc hv I
  by_cases hi : I = ∅
  · simpa only [cosetCylinderState,Gr.scalar_apply,hi,ite_true] using
      continuous_cosetHistoryAverage hE o y x c v s hs hx hc hv
  · simpa only [cosetCylinderState,Gr.scalar_apply,hi,ite_false] using (continuous_const : Continuous (fun _ : T => (0:ℝ)))

end Bost.LocallyCompact
