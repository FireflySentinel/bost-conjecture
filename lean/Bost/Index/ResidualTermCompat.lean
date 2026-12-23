module

public import Bost.Index.ActualFiniteTerms
public import Bost.Index.CollapseSimplex
public import Bost.Index.ResidualWindow

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.LocallyCompact.HaarWords

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem jumps_insertion {b : ℤ → X} (hb : FiniteJumps b) (p : ℤ) (c : X) :
    FiniteJumps (insL p c (drop 1 b)) := by
  have hpair : (insert p ({p-1} : Set ℤ)).Finite := Set.finite_insert.mpr (Set.finite_singleton _)
  refine ((hb.image (fun i => i-1)).union (hb.union hpair)).subset ?_
  intro i hi
  simp only [Set.mem_union,Set.mem_image,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq] at *
  by_cases h₀ : i < p-1
  · left
    exact ⟨i+1,by simpa [insL,drop,show i < p by omega,show i+1 < p by omega] using hi,by omega⟩
  by_cases h₁ : p < i
  · right; left
    simpa [insL,drop,h₁.not_gt,h₁.ne',show ¬ i+1 < p by omega,show i+1 ≠ p by omega] using hi
  right; right
  omega

theorem ext_insert_old (m : ℕ) (g : Fin (m+1) → Gh) {p : ℤ} (hp : p ≤ 0) (c : X) (b : ℤ → X) :
    S.ext (insL p c (drop 1 b)) g = insL p c (drop 1 (S.ext b g)) := by
  funext i
  by_cases hi : i ≤ 0
  · rcases lt_trichotomy i p with h|rfl|h
    · simp [Setting.ext,extLabels,hi,insL,drop,h,show i+1 ≤ 0 by omega]
    · simp [Setting.ext,extLabels,hp,insL]
    · simp [Setting.ext,extLabels,hi,insL,drop,h.not_gt,h.ne',sub_add_cancel]
  · simp [Setting.ext,extLabels,hi,insL,drop,show ¬ i < p by omega,show i ≠ p by omega,sub_add_cancel]

theorem col_insert_old (m : ℕ) (g : Fin (m+1) → Gh) {p : ℤ} (hp : p ≤ 0) (c : X) (b : ℤ → X) :
    S.col (insL p c (drop 1 b)) g =
      insL (p-m) ((S.W.total g)⁻¹ • c) (drop 1 (S.col b g)) := by
  funext i
  simp only [Setting.col,S.ext_insert_old m g hp,insL,drop,Nat.cast_one]
  by_cases h : i+(m:ℤ) < p
  · simp only [ite_eq_left h,ite_eq_left (show i < p-m by omega)]
    congr 2; omega
  by_cases he : i+(m:ℤ) = p
  · simp only [ite_eq_right h,ite_eq_left he,ite_eq_right (show ¬ i < p-m by omega),ite_eq_left (show i = p-m by omega)]
  · simp only [ite_eq_right h,ite_eq_right he,ite_eq_right (show ¬ i < p-m by omega),ite_eq_right (show i ≠ p-m by omega)]
    congr 2; omega

theorem lift_ext_compatible_old {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ) (g : Fin (m+1) → Gh)
    {p : ℤ} (hp : p ≤ 0) (c : X) :
    S.C.Compatible (S.lift (S.ext b g)) (S.lift (S.ext (insL p c (drop 1 b)) g)) (collapse p) := by
  let a := S.lift (S.ext (insL p c (drop 1 b)) g)
  have he : eraseClock p a = S.lift (S.ext b g) := by
    funext i
    simp only [eraseClock,a,Setting.lift,comp_apply,S.ext_insert_old m g hp,insL,drop,Nat.cast_one]
    by_cases h : i ≤ p
    · simp only [ite_eq_left h,ite_eq_left (show i-1 < p by omega),sub_add_cancel]
    · simp only [ite_eq_right h,ite_eq_right (show ¬ i < p by omega),ite_eq_right (show i ≠ p by omega),sub_add_cancel]
  have H := compatible_eraseClock (k := p) S.C (tame_lift S (jumps_ext S (jumps_insertion hb p c) g))
  change S.C.Compatible (eraseClock p a) a (collapse p) at H
  rw [he] at H
  exact H

theorem collapse_shift_old (p : ℤ) (m : ℕ) (i : ℤ) :
    ((collapse p).comp (Reidx.shift m)) i = ((Reidx.shift m).comp (collapse (p-m))) i := by
  simp only [collapse_apply,Reidx.comp_apply,Reidx.shift_apply]
  split_ifs <;> omega

theorem residualEven_kernel_on_monoTo (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) (g : Fin (m+1) → Gh)
    {v : ℤ → ℝ} (hv : MonoTo m v) :
    residualCoeffForm S .even m (S.ext b g) v = Kernel.R S.C (S.lift (S.ext b g)) v m 0 := by
  let L := S.ext b g
  let a := S.lift L
  have ha : Tame a := tame_lift S (jumps_ext S hb g)
  let J : Finset ℤ := ha.toFinset ∪ Finset.Icc 0 m
  have hJ (j : ℤ) (hj : a j ≠ a (j+1)) : j ∈ J :=
    Finset.mem_union_left _ (ha.mem_toFinset.mpr hj)
  have hK (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j ≤ (0:ℤ)+m) : j ∈ J :=
    Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hj₀,by simpa using hj₁⟩)
  let w := fun i => v (min i m)
  have he (i : ℤ) (hi : i ≤ m) : v i = w i := by simp [w,min_eq_left hi]
  have h₁ := S.residualCoeffForm_clockPast .even m hb g v w he
  have h₂ := (Based.kernelR S.C hJ ha m 0 hK).eq v w fun j hj => he _ (by
    rcases Finset.mem_union.mp hj with hj | hj
    · exact S.extLift_jumps_le m b g j (ha.mem_toFinset.mp hj)
    · exact (Finset.mem_Icc.mp hj).2)
  rw [h₁,h₂]
  ext I
  exact S.Rpart_clockJet_eq_monotone m L hv.monotone_clamp (jumps_ext S hb g) I []

theorem collapse_integrand_of_coeff (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) (g : Fin (m+1) → Gh)
    {p : ℤ} (hp : p ≤ 0) (c : X) {f : Form X D} {n : WithTop ℕ∞} (hf : InputForm n f)
    {a : Form X ℝ} (v : ℤ → ℝ) (hv : OpenTo m v)
    (hCoeff : push (collapse p) (a (S.ext (insL p c (drop 1 b)) g) (v ∘ collapse p)) =
      a (S.ext b g) v) :
    pull (collapse p) (S.integrand m a f (insL p c (drop 1 b)) g) v = S.integrand m a f b g v := by
  let π := collapse p
  let b' := insL p c (drop 1 b)
  have hπ (i : ℤ) (hi : 0 ≤ i) : π i = i := collapse_of_ge (hp.trans hi)
  have hc := S.lift_ext_compatible_old hb m g hp c
  have hz : S.transport (S.ext b' g) m (v ∘ π) = S.transport (S.ext b g) m v := by
    unfold Setting.transport
    rw [hc.z v,hπ 0 le_rfl,hπ m (by positivity)]
  have hshift : OpenTo 0 (v ∘ Reidx.shift m) := by
    have H := openCuts_shift hv m (by positivity)
    have he : tailFix 0 (v ∘ Reidx.shift m) = tailFix m v ∘ Reidx.shift m := by
      funext i
      change tailFix 0 (v ∘ Reidx.shift m) i = tailFix m v (Reidx.shift m i)
      have hi' : Reidx.shift m i ≤ (m:ℤ) ↔ i ≤ 0 := by rw [Reidx.shift_apply]; omega
      unfold tailFix
      by_cases hi : i ≤ 0
      · rw [ite_eq_left hi,ite_eq_left (hi'.2 hi)]
        rfl
      · rw [ite_eq_right hi,ite_eq_right (fun h => hi (hi'.1 h))]
        simp only [comp_apply,Reidx.shift_apply,zero_add,sub_zero,Int.cast_zero]
        push_cast
        ring
    change OpenCuts (tailFix 0 (v ∘ Reidx.shift m))
    rw [he]
    exact H
  have hcol : pull π (pull (Reidx.shift m) (f (S.col b' g))) v = pull (Reidx.shift m) (f (S.col b g)) v := by
    rw [S.col_insert_old m g hp c b,pull_pull,pull_congr (collapse_shift_old p m),← pull_pull]
    exact pull_congr_pt (hf.compat _ (by omega) _ _ _ (jumps_col S hb g) hshift)
  unfold Setting.integrand
  rw [pull, map_mul,push_mapHom,push_smul,hz,hCoeff]
  exact congrArg (mapHom (algebraMap ℝ D) (S.transport (S.ext b g) m v • a (S.ext b g) v) * ·) hcol

theorem collapse_monoTo {p : ℤ} (hp : p ≤ 0) {v : ℤ → ℝ} {m : ℕ} (hv : OpenTo m v) :
    MonoTo m v ∧ MonoTo m (v ∘ collapse p) := by
  have h : MonoTo m v := by
    intro i j hij hj
    simpa only [tailFix,ite_eq_left (hij.trans hj),ite_eq_left hj] using hv.strict.monotone hij
  exact ⟨h,fun i j hij hj => h _ _ ((collapse p).mono hij)
    (((collapse p).mono hj).trans (le_of_eq (collapse_of_ge (hp.trans (by positivity)))))⟩

theorem collapse_integrand_residualEven (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) (g : Fin (m+1) → Gh)
    {p : ℤ} (hp : p ≤ 0) (c : X) {f : Form X D} {n : WithTop ℕ∞} (hf : InputForm n f)
    (v : ℤ → ℝ) (hv : OpenTo m v) :
    pull (collapse p) (S.integrand m (residualCoeffForm S .even m) f (insL p c (drop 1 b)) g) v =
      S.integrand m (residualCoeffForm S .even m) f b g v := by
  refine S.collapse_integrand_of_coeff m hb g hp c hf v hv ?_
  obtain ⟨hm,hm'⟩ := collapse_monoTo hp hv
  rw [S.residualEven_kernel_on_monoTo m (jumps_insertion hb p c) g hm',S.residualEven_kernel_on_monoTo m hb g hm]
  exact (S.lift_ext_compatible_old hb m g hp c).kernelR (fun _ h => collapse_of_ge (hp.trans h)) m 0 le_rfl v

theorem Wpart_kernel_on_monoTo (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) (g : Fin (m+1) → Gh)
    {v : ℤ → ℝ} (hv : MonoTo m v) :
    Wpart S m (S.ext b g) v = Kernel.cut (len v 0 m) • Kernel.W S.C (S.lift (S.ext b g)) v m 0 := by
  let L := S.ext b g
  let a := S.lift L
  have ha : Tame a := tame_lift S (jumps_ext S hb g)
  let J : Finset ℤ := ha.toFinset ∪ Finset.Icc 0 m
  have hJ (j : ℤ) (hj : a j ≠ a (j+1)) : j ∈ J :=
    Finset.mem_union_left _ (ha.mem_toFinset.mpr hj)
  have hK (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j ≤ (0:ℤ)+m) : j ∈ J :=
    Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hj₀,by simpa using hj₁⟩)
  let w := fun i => v (min i m)
  have he (i : ℤ) (hi : i ≤ m) : v i = w i := by simp [w,min_eq_left hi]
  have h₁ := (cut_ev_past S Kernel.cut (Setting.w_homog m)).past L (jumps_ext S hb g) v w he
  have h₂ := (Based.kernelW S.C hJ ha m 0 hK).eq v w fun j hj => he _ (by
    rcases Finset.mem_union.mp hj with hj | hj
    · exact S.extLift_jumps_le m b g j (ha.mem_toFinset.mp hj)
    · exact (Finset.mem_Icc.mp hj).2)
  have hlen : len v 0 m = len w 0 m := by simp only [len,zero_add,he _ le_rfl,he 0 (by positivity)]
  have hcoeff : S.coeffW m L w = Kernel.W S.C a w m 0 := by
    ext I
    exact S.coeffW_clockJet_eq_monotone m L hv.monotone_clamp ha I []
  change cut Kernel.cut m (S.ev (Ser.w m)) L v = _
  rw [h₁,h₂,hlen]
  simp only [cut,chiT,coeffW] at hcoeff ⊢
  simp only [len,zero_add,hcoeff]

theorem collapse_integrand_Wpart (m : ℕ) {b : ℤ → X} (hb : FiniteJumps b) (g : Fin (m+1) → Gh)
    {p : ℤ} (hp : p ≤ 0) (c : X) {f : Form X D} {n : WithTop ℕ∞} (hf : InputForm n f)
    (v : ℤ → ℝ) (hv : OpenTo m v) :
    pull (collapse p) (S.integrand m (Wpart S m) f (insL p c (drop 1 b)) g) v =
      S.integrand m (Wpart S m) f b g v := by
  refine S.collapse_integrand_of_coeff m hb g hp c hf v hv ?_
  obtain ⟨hm,hm'⟩ := collapse_monoTo hp hv
  rw [S.Wpart_kernel_on_monoTo m (jumps_insertion hb p c) g hm',S.Wpart_kernel_on_monoTo m hb g hm,push_smul]
  have hπ (j : ℤ) (hj : 0 ≤ j) : collapse p j = j := collapse_of_ge (hp.trans hj)
  rw [(S.lift_ext_compatible_old hb m g hp c).kernelW hπ m 0 le_rfl v]
  simp only [len,Function.comp_apply,zero_add,hπ 0 le_rfl,hπ m (by positivity)]

variable [Countable X]

theorem T_old_compat (hS : Good S) (hC : S.C.FinitePatterns) (m : ℕ)
    {f : Form X D} (hF : S.FormSmooth f) {a : Form X ℝ} (ha : S.FormSmooth a)
    {b : ℤ → X} (hb : FiniteJumps b) {p : ℤ} (hp : p ≤ 0) (c : X) {v : ℤ → ℝ} (hv : OpenTo 0 v)
    (hPast : ∀ b, FiniteJumps b → ClockPast 0 (oldPart (S.T m 9 a f) b))
    (hCollapse : ∀ (g : Fin (m+1) → Gh) w, OpenTo m w →
      pull (collapse p) (S.integrand m a f (insL p c (drop 1 b)) g) w = S.integrand m a f b g w) :
    pull (collapse p) (oldPart (S.T m 9 a f) (insL p c (drop 1 b))) v = oldPart (S.T m 9 a f) b v := by
  let π := collapse p
  let b' := insL p c (drop 1 b)
  have hb' : FiniteJumps b' := jumps_insertion hb p c
  let v' := tailFix 0 v
  have hv' : OpenCuts v' := hv
  have hpast (i : ℤ) (hi : i ≤ 0) : v i = v' i := (ite_eq_left hi).symm
  have he₀ := hPast b hb v v' hpast
  have he₁ := hPast b' hb' (v ∘ π) (v' ∘ π) (fun i hi => hpast _ ((collapse_pre hp).mpr hi))
  change push π (oldPart (S.T m 9 a f) b' (v ∘ π)) = oldPart (S.T m 9 a f) b v
  rw [he₀,he₁]
  ext I
  by_cases hi : ∀ i ∈ I, i ≤ (0:ℤ)
  · rw [oldPart_eq _ _ _ _ hi,push_apply]
    have hs (J : Finset ℤ) (hJ : J ∈ π.lifts I) :
        oldPart (S.T m 9 a f) b' (v' ∘ π) J = S.T m 9 a f b' (v' ∘ π) J :=
      oldPart_eq _ _ _ _ (collapse_old hp hi hJ)
    rw [Finset.sum_congr rfl hs]
    change (∑ J ∈ π.lifts I, ∫ᵛ g, simplex ((v' ∘ π) 0+9) m (S.integrand m a f b' g) (v' ∘ π) J
        ∂[rowMul; S.W.P (m+1)]) =
      ∫ᵛ g, simplex (v' 0+9) m (S.integrand m a f b g) v' I ∂[rowMul; S.W.P (m+1)]
    have hz : (v' ∘ π) 0 = v' 0 := congrArg v' (collapse_of_ge hp)
    simp only [hz]
    rw [← VectorMeasure.integral_finsetSum]
    · apply VectorMeasure.integral_congr_ae
      refine ae_of_all _ fun g => ?_
      have hG : GCD 0 (S.integrand m a f b' g) :=
        ((FormSmooth.gcd S (ha) (jumps_ext S hb' g)).smul
          (S.C.cd_z (tame_lift S (jumps_ext S hb' g)) 0 m)
          |>.mapHom _ (continuous_algebraMap ℝ D)
          |>.mul ((FormSmooth.gcd S hF (jumps_col S hb' g)).pull _)).of_le (by simp)
      change pull π (simplex (v' 0+9) m (S.integrand m a f b' g)) v' I = _
      rw [collapse_simplex hp (v' 0+9) hi m hG]
      simp only [simplex,Gr.mk_apply]
      congr 1
      refine simplexRaw_congr_strict (by linarith) hi m _ _ fun w J hw hw' _ _ => ?_
      exact congrArg (fun F : Gr D => F J)
        (hCollapse g w (openCuts_tailFix_chain hv' hw hw'))
    · intro J _
      obtain ⟨M,hM⟩ := (S.simplex_const_integrand_smooth hC ha hF m
        (v' 0+9) hb' J).bound (v' ∘ π)
      refine (integrable_const M).mono' (MeasureTheory.StronglyMeasurable.aestronglyMeasurable ?_)
        (ae_of_all _ hM)
      exact stronglyMeasurable_lab S hS hb' m (fun z => simplex (v' 0+9) m (igr S m a f z) (v' ∘ π) J)
  · have hz : oldPart (S.T m 9 a f) b v' I = 0 := ite_eq_right hi
    rw [hz,push_apply]
    refine Finset.sum_eq_zero fun J hJ => ?_
    exact ite_eq_right fun h => hi fun i hI => by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ((Reidx.mem_lifts.mp hJ).2.symm ▸ hI)
      exact (collapse_pre hp).mpr (h _ hj)

theorem residualEven_term_compat (hS : Good S) (hC : S.C.FinitePatterns) (m : ℕ)
    {f : Form X D} (hF : S.FormSmooth f) {n : WithTop ℕ∞} (hf : InputForm n f)
    {b : ℤ → X} (hb : FiniteJumps b) {p : ℤ} (hp : p ≤ 0) (c : X) {v : ℤ → ℝ} (hv : OpenTo 0 v) :
    pull (collapse p) (oldPart (S.T m 9 (residualCoeffForm S .even m) f) (insL p c (drop 1 b))) v =
      oldPart (S.T m 9 (residualCoeffForm S .even m) f) b v :=
  S.T_old_compat hS hC m hF (S.residualCoeffForm_smooth hC .even m) hb hp c hv
    (fun _ hb _ _ he => S.residual_term_past .even m hf.past hb he)
    (fun g w hw => S.collapse_integrand_residualEven m hb g hp c hf w hw)

omit [Countable X] in
theorem T_old_clockPast (m : ℕ) {a : Form X ℝ} {f : Form X D}
    (ha : ∀ b, FiniteJumps b → ∀ g : Fin (m+1) → Gh, ClockPast m (a (S.ext b g)))
    (hf : ∀ b, ClockPast 0 (f b)) (b : ℤ → X) (hb : FiniteJumps b) :
    ClockPast 0 (oldPart (S.T m 9 a f) b) := by
  intro v w he
  ext I
  by_cases hI : ∀ i ∈ I, i ≤ (0:ℤ)
  · rw [oldPart_eq _ _ _ _ hI, oldPart_eq _ _ _ _ hI]
    apply VectorMeasure.integral_congr_ae
    refine ae_of_all _ fun g => ?_
    have hF : LowEq m (S.integrand m a f b g) := by
      intro v w h
      simp only [Setting.integrand,S.transport_clockPast m b g v w h,ha b hb g v w h,pull]
      have he : f (S.col b g) (v ∘ Reidx.shift m) = f (S.col b g) (w ∘ Reidx.shift m) :=
        hf _ _ _ fun i hi => h (i+m) (by omega)
      rw [he]
    exact congrArg (fun F : Gr D => F I) (simplex_clockPast (B := 9) hF v w he)
  · exact (ite_eq_right hI).trans (ite_eq_right hI).symm

omit [Countable X] in
theorem old_T_lab (m : ℕ) (a : Form X ℝ) (f : Form X D) (b b' : ℤ → X)
    (h : ∀ i ≤ (0:ℤ), b i = b' i) : oldPart (S.T m 9 a f) b = oldPart (S.T m 9 a f) b' := by
  have he := S.T_lab m 9 a f b b' h
  unfold oldPart
  rw [he]

omit [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] in
theorem oldPart_deg (f : Form X D) (b : ℤ → X) (v : ℤ → ℝ) (I : Finset ℤ) (hI : ∃ i ∈ I, (0:ℤ) < i) :
    oldPart f b v I = 0 := by
  obtain ⟨i,hi,h⟩ := hI
  exact ite_eq_right fun H => h.not_ge (H i hi)

def evenTerm (m : ℕ) (f : Form X D) : Form X D :=
  finitePastForm (oldPart (S.T m 9 (residualCoeffForm S .even m) f))

theorem evenTerm_smooth (hS : Good S) (hC : S.C.FinitePatterns) (m : ℕ)
    {f : Form X D} (hf : S.FormSmooth f) : S.FormSmooth (S.evenTerm m f) :=
  FormSmooth.finitePastForm S (FormSmooth.oldPart S (FormSmooth.T S hS hC (S.residualCoeffForm_smooth hC .even m) hf m 9))

omit [Countable X] in
theorem evenTerm_eq (m : ℕ) (f : Form X D) {b : ℤ → X} (hb : FiniteJumps b) :
    S.evenTerm m f b = oldPart (S.T m 9 (residualCoeffForm S .even m) f) b :=
  finitePastForm_eq (S.old_T_lab m _ f) hb

theorem evenTerm_input (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M) (m : ℕ) {f : Form X D}
    (hF : S.FormSmooth f) {n : WithTop ℕ∞} (hf : InputForm n f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hBd : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b)) :
    InputForm 2 (S.evenTerm m f) := by
  obtain ⟨C,F,_,_,h⟩ := S.T_residual_formJetBound hS hCp hC .even m 1 hF hA hE hBd
  exact S.finiteOldForm_input (FormSmooth.oldPart S (FormSmooth.T S hS hCp (S.residualCoeffForm_smooth hCp .even m) hF m 9))
    (fun b hb v w he => S.residual_term_past .even m hf.past hb he)
    (oldPart_deg _) (fun p hp c b v hb hv => S.residualEven_term_compat hS hCp m hF hf hb hp c hv)
    (fun p c b hb => jumps_insertion hb p c) (S.old_T_lab m _ f) h

def Wterm (m : ℕ) (f : Form X D) : Form X D :=
  finitePastForm (oldPart (S.T m 9 (Wpart S m) f))

theorem Wterm_smooth (hS : Good S) (hC : S.C.FinitePatterns) (m : ℕ)
    {f : Form X D} (hf : S.FormSmooth f) : S.FormSmooth (S.Wterm m f) :=
  FormSmooth.finitePastForm S (FormSmooth.oldPart S (FormSmooth.T S hS hC (S.Wpart_smooth hC m) hf m 9))

omit [Countable X] in
theorem Wterm_eq (m : ℕ) (f : Form X D) {b : ℤ → X} (hb : FiniteJumps b) :
    S.Wterm m f b = oldPart (S.T m 9 (Wpart S m) f) b :=
  finitePastForm_eq (S.old_T_lab m _ f) hb

theorem Wterm_input (hS : Good S) (hCp : S.C.FinitePatterns)
    (hC : ∀ q, ∃ M : ℝ, 0 ≤ M ∧ ConnJointBound S.C q M) (m : ℕ) {f : Form X D}
    (hF : S.FormSmooth f) {n : WithTop ℕ∞} (hf : InputForm n f) {A E : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hBd : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 1 A E (f b)) :
    InputForm 2 (S.Wterm m f) := by
  obtain ⟨M,hM,hM₀⟩ := hC 2
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound 1
  have hWp : S.FormSmooth (Wpart S m) := S.Wpart_smooth hCp m
  obtain ⟨C,F,_,_,h⟩ := S.T_fixed_formJetBound (m := m) hS hCp (ConnJointBound.lower_order S hM₀ (by omega))
    hM hF hWp hA hE (by unfold kernelJetCost; positivity) hBd
    (V := (2:ℝ)^1*U*kernelJetCost 1 m) (fun b g v hb hv _ =>
      S.Wpart_formJetBound hM₀ hM hU hcut m (jumps_ext S hb g) hv)
  have hClock := S.T_old_clockPast m (a := Wpart S m) (f := f)
    (fun b hb g => (cut_ev_past S Kernel.cut (Setting.w_homog m)).past _ (jumps_ext S hb g)) hf.past
  exact S.finiteOldForm_input (FormSmooth.oldPart S (FormSmooth.T S hS hCp hWp hF m 9))
    hClock (oldPart_deg _)
    (fun p hp c b v hb hv => S.T_old_compat hS hCp m hF hWp hb hp c hv hClock
      (fun g w hw => S.collapse_integrand_Wpart m hb g hp c hf w hw))
    (fun p c b hb => jumps_insertion hb p c) (S.old_T_lab m _ f) (fun b v hb hv => oldPart_jetBound (h b v hb hv))

end Bost.Index.Setting
