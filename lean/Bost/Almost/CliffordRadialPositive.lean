module

public import Bost.Almost.CliffordRadialMultiplier
public import Bost.Almost.CliffordRadialBound
public import Bost.Almost.DiracRadialPositivityCore
public import Bost.Almost.DeRhamPhase

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexOrder

namespace Bost.Lafforgue.Dirac

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def PositiveAnticommutator (P F : H →L[ℂ] H) : Prop :=
  ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ (P*F+F*P+K).IsPositive

omit [CompleteSpace H] in
theorem anticommutator_pos_comm (P F : H →L[ℂ] H)
    (h : PositiveAnticommutator P F) : PositiveAnticommutator F P := by
  obtain ⟨K,hK,hP⟩ := h
  exact ⟨K,hK,by rw [add_comm (F*P) (P*F)]; exact hP⟩

omit [CompleteSpace H] in
theorem inner_lower_of_operatorNorm_le (Z : H →L[ℂ] H) {B : ℝ} (hZ : ‖Z‖ ≤ B) (u : H) :
    -B*‖u‖^2 ≤ RCLike.re (inner ℂ (Z u) u) := by
  have h₁ : ‖inner ℂ (Z u) u‖ ≤ B*‖u‖^2 := by
    calc
      _ ≤ ‖Z u‖*‖u‖ := norm_inner_le_norm _ _
      _ ≤ (B*‖u‖)*‖u‖ := mul_le_mul_of_nonneg_right
        ((Z.le_opNorm u).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have h₂ := (neg_le_abs (RCLike.re (inner ℂ (Z u) u))).trans
    ((RCLike.abs_re_le_norm _).trans h₁)
  linarith

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

local notation "H₂" => Lp H 2 μ
local instance lpRadialExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : InnerProductSpace ℂ H₂ := MeasureTheory.L2.innerProductSpace
local instance : CompleteSpace H₂ := MeasureTheory.Lp.instCompleteSpace

omit [CompleteSpace H] in
theorem lp_positive_of_ae_inner (A : H₂ →L[ℂ] H₂) (hA : A.IsSymmetric)
    (h : ∀ u : H₂, ∀ᵐ x ∂μ, 0 ≤ RCLike.re (inner ℂ (A u x) (u x))) : A.IsPositive := by
  refine ContinuousLinearMap.isPositive_def.mpr ⟨hA,fun u => ?_⟩
  change 0 ≤ RCLike.re (inner ℂ (A u) u)
  rw [MeasureTheory.L2.inner_def,← integral_re (MeasureTheory.L2.integrable_inner (A u) u)]
  exact integral_nonneg_of_ae (h u)

omit [CompleteSpace H] in
theorem lp_radial_correction_positive (Z P K : H₂ →L[ℂ] H₂)
    (Z₀ : X → H →L[ℂ] H) (r χ : X → ℝ) {s B : ℝ}
    (hB : 0 ≤ B) (hS : B ≤ s) (hZ : ∀ x, ‖Z₀ x‖ ≤ B)
    (hr : ∀ x, 0 ≤ r x) (hχ : ∀ x, 0 ≤ χ x)
    (hCover : ∀ x, χ x=1 ∨ 1/2 ≤ r x)
    (hZSA : Z.IsSymmetric) (hPSA : P.IsSymmetric) (hKSA : K.IsSymmetric)
    (hZcoe : ∀ u : H₂, ((Z u : H₂) : X → H) =ᵐ[μ] fun x => Z₀ x (u x))
    (hPcoe : ∀ u : H₂, ((P (P u) : H₂) : X → H) =ᵐ[μ] fun x => (r x:ℂ) • u x)
    (hKcoe : ∀ u : H₂, ((K u : H₂) : X → H) =ᵐ[μ] fun x => ((B*χ x:ℝ):ℂ) • u x) :
    (Z+((2*s:ℝ):ℂ) • (P*P)+K).IsPositive := by
  let D : H₂ →L[ℂ] H₂ := ((2*s:ℝ):ℂ) • (P*P)
  have hD : D.IsSymmetric := by
    intro x y
    change ⟪((2*s:ℝ):ℂ) • P (P x),y⟫_ℂ = ⟪x,((2*s:ℝ):ℂ) • P (P y)⟫_ℂ
    have hp₁ : ⟪P (P x),y⟫_ℂ=⟪P x,P y⟫_ℂ := hPSA (P x) y
    have hp₂ : ⟪P x,P y⟫_ℂ=⟪x,P (P y)⟫_ℂ := hPSA x (P y)
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,hp₁,hp₂]
  have hSumSym : (Z+D+K).IsSymmetric := by
    intro x y
    change ⟪Z x+D x+K x,y⟫_ℂ=⟪x,Z y+D y+K y⟫_ℂ
    have hz : ⟪Z x,y⟫_ℂ=⟪x,Z y⟫_ℂ := hZSA x y
    have hd : ⟪D x,y⟫_ℂ=⟪x,D y⟫_ℂ := hD x y
    have hk : ⟪K x,y⟫_ℂ=⟪x,K y⟫_ℂ := hKSA x y
    rw [inner_add_left,inner_add_left,inner_add_right,inner_add_right,hz,hd,hk]
  refine lp_positive_of_ae_inner μ (Z+D+K) hSumSym fun u => ?_
  have hDu : D u = ((2*s:ℝ):ℂ) • P (P u) := rfl
  have hDcoe : ((D u : H₂) : X → H) =ᵐ[μ] fun x => ((2*s*r x:ℝ):ℂ) • u x := by
    rw [hDu]
    filter_upwards [Lp.coeFn_smul ((2*s:ℝ):ℂ) (P (P u)),hPcoe u] with x h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,smul_smul,← Complex.ofReal_mul]
  have hSum : (Z+D+K) u = (Z u+D u)+K u := rfl
  filter_upwards [hZcoe u,hDcoe,hKcoe u,Lp.coeFn_add (Z u) (D u),
    Lp.coeFn_add (Z u+D u) (K u)] with x hz hd hk h₁ h₂
  rw [hSum,h₂,Pi.add_apply,h₁,Pi.add_apply,hz,hd,hk,inner_add_left,inner_add_left,
    inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.conj_ofReal,map_add,map_add]
  simp only [RCLike.re_to_complex,Complex.re_ofReal_mul]
  change 0 ≤ RCLike.re (inner ℂ (Z₀ x (u x)) (u x)) +
    2*s*r x * RCLike.re (inner ℂ (u x) (u x))+B*χ x*RCLike.re (inner ℂ (u x) (u x))
  rw [inner_self_eq_norm_sq]
  have hl := inner_lower_of_operatorNorm_le (Z₀ x) (hZ x) (u x)
  have hs0 : 0 ≤ s := hB.trans hS
  have hcoef : B ≤ 2*s*r x+B*χ x := by
    rcases hCover x with hc | hc
    · rw [hc,mul_one]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hs0) (hr x))
    · have h := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs0)
      nlinarith [mul_nonneg hB (hχ x)]
  have hpos := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖u x‖)
  nlinarith only [hl,hpos]

end Generic

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "L2" => Lp (Lam V) 2 C.vol
local instance radialPositiveExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance radialPositiveInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance radialPositiveComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance radialPositiveLamInner : InnerProductSpace ℂ (Lam V) := Dirac.instInnerProductSpaceLam
local instance radialPositiveLamComplete : CompleteSpace (Lam V) := Dirac.instCompleteSpaceLam
local notation "P" => C.radialCliffordMultiplier

theorem radialCliffordMultiplier_sq_coe (u : L2) :
    (((P) ((P) u) : L2) : V → Lam V) =ᵐ[C.vol] fun x =>
      (‖cliffordRadialVector x‖^2 : ℝ) • u x := by
  filter_upwards [C.radialCliffordMultiplier_coe ((P) u),C.radialCliffordMultiplier_coe u] with x hx hy
  rw [hx,hy]
  have h := DFunLike.congr_fun (cliff_sq (cliffordRadialVector x)) (u x)
  exact h

def radialCutoffCorrection (B : ℝ) : L2 →L[ℂ] L2 :=
  (B:ℂ) • C.smoothScalarHilbertOp (C.smoothHilbertCutoff 1 zero_lt_one) 0

theorem radialCutoffCorrection_compact (B : ℝ) :
    IsCompactOperator (↑(C.radialCutoffCorrection B*Dirac.res (C.twistedDirac_selfAdjoint hs)) : L2 → L2) := by
  have h := C.smoothHilbertCutoff_graphBounded_compact hs 0 1 zero_lt_one
    (Dirac.res (C.twistedDirac_selfAdjoint hs)) 1 (Dirac.res_mem (C.twistedDirac_selfAdjoint hs))
    (fun x => (one_mul ‖x‖).symm ▸ Dirac.resFun_T_norm_le (C.twistedDirac_selfAdjoint hs) x)
  exact h.smul (B:ℂ)

theorem radialCutoffCorrection_coe (B : ℝ) (u : L2) :
    ((C.radialCutoffCorrection B u : L2) : V → Lam V) =ᵐ[C.vol] fun x =>
      ((B*(C.smoothHilbertCutoff 1 zero_lt_one).f x:ℝ):ℂ) • u x := by
  let M := C.smoothScalarHilbertOp (C.smoothHilbertCutoff 1 zero_lt_one) 0
  filter_upwards [Lp.coeFn_smul (B:ℂ) (M u),C.smoothScalarHilbertOp_coe (C.smoothHilbertCutoff 1 zero_lt_one) 0 u] with x hx hy
  change ((B:ℂ) • M u) x = _
  rw [hx,Pi.smul_apply,hy,smul_smul,← Complex.ofReal_mul]

theorem radialPhase_positive_of_anticommutator (Z : L2 →L[ℂ] L2) (Z₀ : V → Lam V →L[ℂ] Lam V)
    (B : ℝ) (hB : 0 ≤ B) (hS : B ≤ s) (hZ : ∀ x, ‖Z₀ x‖ ≤ B)
    (hDom : ∀ x ∈ (C.unweightedDirac hs).domain, (P) x ∈ (C.unweightedDirac hs).domain)
    (hAnti : ∀ x ∈ (C.unweightedDirac hs).domain,
      Dirac.tot (C.unweightedDirac hs) ((P) x)+(P) (Dirac.tot (C.unweightedDirac hs) x)=Z x)
    (hZcoe : ∀ u : L2, ((Z u : L2) : V → Lam V) =ᵐ[C.vol] fun x => Z₀ x (u x)) :
    ∃ K : L2 →L[ℂ] L2, IsCompactOperator K ∧
      (C.deRhamHilbertPhase hs*(P)+(P)*C.deRhamHilbertPhase hs+K).IsPositive := by
  let K := C.radialCutoffCorrection B
  have hT (x : L2) (hx : x ∈ (C.unweightedDirac hs).domain) :
      Dirac.tot (C.twistedDirac hs) x=Dirac.tot (C.unweightedDirac hs) x+(s:ℂ) • (P) x :=
    ((C.unweightedDirac_to_twisted hs x hx).2.trans (add_assoc _ _ _)).trans
      (congrArg (fun y : L2 => Dirac.tot (C.unweightedDirac hs) x+y)
        (DFunLike.congr_fun (C.unweightedDiracPerturbation_radialClifford s) x))
  have hZSA := anticommutator_bounded_selfAdjoint (C.unweightedDirac_selfAdjoint hs)
    C.radialCliffordMultiplier_selfAdjoint hDom hAnti
  have hKSA : IsSelfAdjoint K := IsSelfAdjoint.smul
    (show IsSelfAdjoint (B:ℂ) from Complex.conj_ofReal B)
    (C.smoothScalarHilbertOp_selfAdjoint (C.smoothHilbertCutoff 1 zero_lt_one) 0)
  have hPositive := @lp_radial_correction_positive (Lam V) _ _ V _ C.vol Z (P) K Z₀
    (fun x => ‖cliffordRadialVector x‖^2)
    (C.smoothHilbertCutoff 1 zero_lt_one).f s B hB hS hZ
    (fun x => sq_nonneg _) (fun x => GraphCutoff.cut_nonneg 1 x)
    (fun x => by
      by_cases hx : ‖x‖ ≤ 1
      · exact Or.inl (C.smoothHilbertCutoff_one zero_lt_one x hx)
      · exact Or.inr (norm_cliffordRadialVector_sq_ge x (le_of_lt (lt_of_not_ge hx))))
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hZSA)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp C.radialCliffordMultiplier_selfAdjoint)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hKSA) hZcoe
    (C.radialCliffordMultiplier_sq_coe) (C.radialCutoffCorrection_coe B)
  exact @twisted_phase_anticommutator_positive L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.unweightedDirac hs) (C.twistedDirac hs) (C.twistedDirac_selfAdjoint hs) (P) Z s
    (C.twistedDirac_domain_iff_unweighted hs) hT hDom hAnti
    (C.twistedDirac_kernel_finiteDimensional hs) (C.twistedDirac_gap hs)
    C.radialCliffordMultiplier_selfAdjoint K (C.radialCutoffCorrection_compact hs B) hPositive

end Bost.Lafforgue.Chart
