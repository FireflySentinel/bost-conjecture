module

public import Bost.Almost.DeRhamLocalCompact

@[expose] public section

noncomputable section
open Set Topology Filter MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance deRhamVanishingMultiplierExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamVanishingMultiplierInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamVanishingMultiplierComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem hilbertPointField_sub_mul_cutoff_norm (t : ℝ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hsmall : ∀ x, R < ‖x‖ → ‖P x‖ ≤ δ) :
    let F := C.hilbertPointField t P hP hB hPb
    ‖F-F * C.smoothScalarHilbertOp (C.smoothHilbertCutoff R hR) t‖ ≤ δ := by
  let m := C.smoothHilbertCutoff R hR
  let F := C.hilbertPointField t P hP hB hPb
  let M := C.smoothScalarHilbertOp m t
  change ‖F-F*M‖ ≤ δ
  refine ContinuousLinearMap.opNorm_le_bound _ hδ fun x => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  change ∀ᵐ y ∂C.vol, ‖((F-F*M) x) y‖ ≤ δ * ‖x y‖
  filter_upwards [Lp.coeFn_sub (F x) (F (M x)),C.hilbertPointField_coe t P hP hB hPb x,
    C.hilbertPointField_coe t P hP hB hPb (M x),C.smoothScalarHilbertOp_coe m t x] with y h₀ h₁ h₂ h₃
  change ‖(F x-F (M x)) y‖ ≤ δ * ‖x y‖
  have he : P y (x y)-(m.f y : ℂ) • P y (x y) = (1-(m.f y : ℂ)) • P y (x y) := by
    rw [sub_smul,one_smul]
  rw [h₀,Pi.sub_apply,h₁,h₂,h₃,(P y).map_smul,he]
  by_cases hy : ‖y‖ ≤ R
  · rw [show m.f y = 1 from C.smoothHilbertCutoff_one hR y hy,Complex.ofReal_one,sub_self,zero_smul,norm_zero]
    positivity
  · have hm₀ : 0 ≤ m.f y := GraphCutoff.cut_nonneg R y
    have hm₁ : m.f y ≤ 1 := GraphCutoff.cut_le_one R y
    have hnorm : ‖(1 : ℂ)-(m.f y : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hm₁)]
      linarith
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
      (((P y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hsmall y (lt_of_not_ge hy)) (norm_nonneg _)))

private theorem isCompactOperator_of_leftCutoff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (F S : H →L[ℂ] H) (h : ∀ δ > 0, ∃ M : H →L[ℂ] H,
      IsCompactOperator (M*S) ∧ ‖F-F*M‖ ≤ δ) : IsCompactOperator (F*S) := by
  let A : Set (H →L[ℂ] H) := {T | IsCompactOperator T}
  have hA : IsClosed A := isClosed_setOfPred_isCompactOperator
  have hm : F*S ∈ closure A := Metric.mem_closure_iff.mpr fun ε hε => by
    let δ := ε/(2*(‖S‖+1))
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨M,hMS,hFM⟩ := h δ hδ
    refine ⟨F*(M*S),?_,?_⟩
    · change IsCompactOperator (↑(F*(M*S)) : H → H)
      exact hMS.clm_comp F
    rw [dist_eq_norm,← mul_assoc,← sub_mul]
    refine (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hFM (norm_nonneg _)).trans_lt ?_)
    dsimp only [δ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le (norm_nonneg S)]
  rw [hA.closure_eq] at hm
  exact hm

theorem smoothScalarHilbertOp_parameter_eq (m : C.SmoothRealMultiplier) (s t : ℝ) :
    C.smoothScalarHilbertOp m s = C.smoothScalarHilbertOp m t := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [C.smoothScalarHilbertOp_coe m s x,C.smoothScalarHilbertOp_coe m t x] with y hs ht
  rw [hs,ht]

theorem smoothHilbertCutoff_graphBounded_compact (t R : ℝ) (hR : 0 < R)
    (S : L2 →L[ℂ] L2) (c : ℝ) (hS : ∀ x, S x ∈ (C.twistedDirac hs).domain)
    (hBound : ∀ x, ‖Dirac.tot (E := L2) (C.twistedDirac hs) (S x)‖ ≤ c * ‖x‖) :
    IsCompactOperator (↑(C.smoothScalarHilbertOp (C.smoothHilbertCutoff R hR) t*S) : L2 → L2) := by
  let m := C.smoothHilbertCutoff R hR
  obtain ⟨T,hT⟩ := (C.smoothHilbertCutoff_hasCompactSupport hR).isBounded.subset_closedBall (0 : V)
  have he : C.smoothScalarHilbertOp m t = C.smoothScalarHilbertOp m s := C.smoothScalarHilbertOp_parameter_eq m t s
  change IsCompactOperator (↑(C.smoothScalarHilbertOp m t*S) : L2 → L2)
  rw [he]
  exact C.smoothScalarHilbertOp_graphBounded_compact hs m T hT S c hS hBound

private theorem isCompactOperator_of_leftCutoffFamily {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {I : Type*} (F S : H →L[ℂ] H) (M : I → H →L[ℂ] H)
    (hK : ∀ i, IsCompactOperator (M i*S)) (hN : ∀ δ > 0, ∃ i, ‖F-F*M i‖ ≤ δ) : IsCompactOperator (F*S) := by
  apply isCompactOperator_of_leftCutoff F S
  intro δ hδ
  obtain ⟨i,hi⟩ := hN δ hδ
  exact ⟨M i,hK i,hi⟩

private theorem hilbertPointField_cutoff_approxNorm (t : ℝ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B)
    (hfar : ∀ ε > 0, ∃ R, ∀ x, R < ‖x‖ → ‖P x‖ ≤ ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : Set.Ioi (0:ℝ),
      ‖C.hilbertPointField t P hP hB hPb - C.hilbertPointField t P hP hB hPb*
        C.smoothScalarHilbertOp (C.smoothHilbertCutoff R.val R.property) t‖ ≤ δ := by
  obtain ⟨r,hr⟩ := hfar δ hδ
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  exact ⟨⟨R,hR⟩,C.hilbertPointField_sub_mul_cutoff_norm t P hP hB hPb hR hδ.le
    (fun x hx => hr x ((le_max_right _ _).trans_lt hx))⟩

theorem hilbertPointField_graphBounded_compact (t : ℝ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B)
    (hfar : ∀ ε > 0, ∃ R, ∀ x, R < ‖x‖ → ‖P x‖ ≤ ε)
    (S : L2 →L[ℂ] L2) (c : ℝ) (hS : ∀ x, S x ∈ (C.twistedDirac hs).domain)
    (hBound : ∀ x, ‖Dirac.tot (E := L2) (C.twistedDirac hs) (S x)‖ ≤ c * ‖x‖) :
    IsCompactOperator (↑(C.hilbertPointField t P hP hB hPb * S) : L2 → L2) := by
  let F : L2 →L[ℂ] L2 := C.hilbertPointField t P hP hB hPb
  let M : Set.Ioi (0:ℝ) → L2 →L[ℂ] L2 := fun R => C.smoothScalarHilbertOp (C.smoothHilbertCutoff R.val R.property) t
  have hK (R : Set.Ioi (0:ℝ)) : IsCompactOperator (↑(M R*S) : L2 → L2) :=
    C.smoothHilbertCutoff_graphBounded_compact hs t R.val R.property S c hS hBound
  have hN (δ : ℝ) (hδ : 0 < δ) : ∃ R : Set.Ioi (0:ℝ), ‖F-F*M R‖ ≤ δ := C.hilbertPointField_cutoff_approxNorm t P hP hB hPb hfar δ hδ
  exact @isCompactOperator_of_leftCutoffFamily L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (NormedSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) (Set.Ioi (0:ℝ)) F S M hK hN

end Bost.Lafforgue.Chart
