import Bost.An.Finite.Flat

/-! # The scalar integral and the degree-one column -/
noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

open Kernel
variable [CompleteSpace A]

theorem cut_nine : (∫ t in (0:ℝ)..9, -deriv cut t) = 1 := by
  have hd : ContDiff ℝ 1 cut :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hd.differentiable one_ne_zero t)
    ((hd.continuous_deriv le_rfl).intervalIntegrable _ _),cut_zero (by norm_num),cut_one (by norm_num)]
  norm_num

theorem simplex_one : (∫ u in simplex 1, -deriv cut (time u 1)) = 1 := by
  have he : simplex 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc 0 9 := by
    ext u
    change (Monotone u ∧ ∀ i, u i ∈ Set.Icc (0:ℝ) 9) ↔ u 0 ∈ Set.Icc (0:ℝ) 9
    exact ⟨fun h => h.2 0,fun h => ⟨fun i j _ => le_of_eq (congrArg u (Subsingleton.elim _ _)),
      fun i => (Subsingleton.elim (0:Fin 1) i) ▸ h⟩⟩
  have hh := cut_nine
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 9),
    Measure.restrict_congr_set Ioc_ae_eq_Icc, ← (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _)] at hh
  have ht (u : Fin 1 → ℝ) : time u 1 = u 0 := time_pos u 0
  simp_rw [he,ht]
  exact hh

omit [Group H] [NormedAlgebra ℝ A] in
theorem two_letters {q : H → A} (hq : Summable fun i => ‖q i‖) :
    ∑' g : Fin (1+1) → H, product q g = (∑' i, q i)*(∑' i, q i) := by
  rw [tsum_mul_tsum_of_summable_norm hq hq,← (finTwoArrowEquiv H).tsum_eq]
  refine tsum_congr fun g => ?_
  simp only [product,List.ofFn_succ,List.ofFn_zero,List.map_nil,List.map_cons,
    List.prod_cons,List.prod_nil,mul_one]
  rfl

def scalarInput (B : A) : Sections H A :=
  sect (fun x _ => if x.J = ∅ then B else 0) (fun _ => continuousOn_const)
    ‖B‖ fun _ _ _ => by split <;> simp

omit [Group H] [CompleteSpace A] in
theorem scalarInput_apply (B : A) (ht : t ∈ simplex x.m) :
    ev x t (scalarInput B) = if x.J = ∅ then B else 0 :=
  ev_sect _ _ _ _ x ht

omit [Group H] [CompleteSpace A] in
theorem scalarInput_norm (B : A) : ‖scalarInput (H:=H) B‖ ≤ ‖B‖ := by
  refine sect_norm (norm_nonneg _) fun y u hu => ?_
  rw [scalarInput_apply B hu]; split <;> simp

omit [CompleteSpace A] in
theorem cell_off (q : H → A) (B : A) (hx : x.J = ∅) (t : Fin x.m → ℝ)
    {y : Chart H} (hy : y.m ≠ 1) :
    d.cell 0 q .r x t (scalarInput B) y = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  rw [scalarInput_apply B hu]
  by_cases h : y.J = ∅
  · rw [h,d.r_scalar hx,ite_eq_right hy,zero_smul]
  · rw [ite_eq_right h,mul_zero,smul_zero]

theorem cell_one (q : H → A) (B : A) (hx : x.J = ∅) (t : Fin x.m → ℝ)
    (g : Fin (1+1) → H) (J : ↥(choices 1)) :
    d.cell 0 q .r x t (scalarInput B) (target g J) = product q g * B := by
  have he : J.val = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    have := Finset.mem_Ioo.mp (mem_choices.mp J.property hi)
    omega
  calc
    _ = ∫ u in simplex 1, (-deriv cut (time u 1)) • (product q g * B) := by
      refine setIntegral_congr_fun (measurable_simplex 1) fun u hu => ?_
      rw [scalarInput_apply (x:=target g J) B hu,show (target g J).J = ∅ from he,
        ite_eq_left rfl,d.r_scalar hx,ite_eq_left (show (target g J).m = 1 from rfl)]
      rfl
    _ = _ := by rw [integral_smul_const,simplex_one,one_smul]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem choices_one (f : ↥(choices 1) → A) (a : A) (h : ∀ j, f j = a) :
    ∑ j, f j = a := by
  let k : ↥(choices 1) := ⟨∅,by simp⟩
  rw [Finset.sum_eq_single k,h]
  · intro j _ hj
    exfalso
    apply hj
    refine Subtype.ext (Finset.eq_empty_of_forall_notMem fun i hi => ?_)
    have := Finset.mem_Ioo.mp (mem_choices.mp j.property hi)
    omega
  · simp

omit [Group H] [NormedAlgebra ℝ A] in
theorem two_summable {q : H → A} (hq : Summable fun i => ‖q i‖) :
    Summable (fun g : Fin (1+1) → H => product q g) := by
  have hh := (finTwoArrowEquiv H).summable_iff.mpr (summable_mul_of_summable_norm hq hq)
  refine hh.congr fun g => ?_
  simp only [product,List.ofFn_succ,List.ofFn_zero,List.map_nil,List.map_cons,
    List.prod_cons,List.prod_nil,mul_one]
  rfl

theorem scalar_row {q : H → A} (hq : Moment L a M (fun i => ‖q i‖ₑ))
    (hs : Summable fun i => ‖q i‖) (B : A) (hx : x.J = ∅) (ht : t ∈ simplex x.m) :
    ev x t (d.op 0 hq long_r (scalarInput B)) = (∑' i, q i)*(∑' i, q i) * B := by
  have hh := (d.cell_summable hq long_r 0 ht (scalarInput B)).of_norm
  rw [d.op_eq hq long_r 0 ht,Chart.tsum hh,tsum_eq_single (1:ℕ),← two_letters hs,
    ← (two_summable hs).tsum_mul_right]
  · exact tsum_congr fun g => choices_one _ _ (d.cell_one q B hx t g)
  · intro m hm
    have hz (g : Fin (m+1) → H) (j : ↥(choices m)) :
        d.cell 0 q .r x t (scalarInput B) (target g j) = 0 :=
      d.cell_off q B hx t hm
    simp only [hz,Finset.sum_const_zero,tsum_zero]

end Bost.An.Rows.Scale
