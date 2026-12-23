module

public import Bost.Analytic.CornerHilbertModule
public import Bost.Analytic.KasparovDenseCycle
public import Bost.Analytic.HilbertModuleSeparable

@[expose] public section

noncomputable section
open Set ContinuousLinearMap TopologicalSpace

namespace Bost.Analytic

variable {A D : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D]
    (p q : D) (hq : IsSelfAdjoint q) (S : NonUnitalStarSubalgebra ℂ D) (hS : IsClosed (S : Set D))

local notation "U" => restrictedRectangularCorner p q S
local notation "B₀" => restrictedCoefficientCorner q hq S
local notation "N" => restrictedRectangularHilbertModule p q hq S hS

variable (π : A →⋆ₙₐ[ℂ] D) (hpπ : ∀ a, p * π a = π a)
    (hπ : ∀ a x, x ∈ S → π a * x ∈ S)
    (Γ F : D) (hpΓ : p * Γ = Γ) (hpF : p * F = F)
    (hpΓstar : p * star Γ = star Γ) (hpFstar : p * star F = star F)
    (hΓ : ∀ x ∈ S, Γ*x ∈ S) (hF : ∀ x ∈ S, F*x ∈ S)
    (hΓstar : ∀ x ∈ S, star Γ*x ∈ S) (hFstar : ∀ x ∈ S, star F*x ∈ S)

def CornerHasCompactAction (a : D) : Prop :=
  ∃ L : U →L[ℂ] U, L ∈ (N).compactOperators ∧ ∀ x : U, (L x).val = a*x.val

theorem cornerCompact_of_pointwise {L : U →L[ℂ] U} {a : D}
    (h : CornerHasCompactAction p q hq S hS a) (hL : ∀ x : U, (L x).val = a*x.val) :
    L ∈ (N).compactOperators := by
  obtain ⟨T,hT,hTx⟩ := h
  have he : L = T := ContinuousLinearMap.ext fun x => Subtype.ext ((hL x).trans (hTx x).symm)
  simpa only [he] using hT


theorem restrictedRectangularHilbertModule_countablyGenerated
    (h : SeparableSpace ↥(U)) : (N).CountablyGenerated := by
  let : IsClosed (B₀ : Set D) := isClosed_restrictedCoefficientCorner q hq S hS
  let : NonUnitalCStarAlgebra B₀ := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B₀
  let : ContinuousFunctionalCalculus ℝ D IsSelfAdjoint := IsSelfAdjoint.instContinuousFunctionalCalculus
  let : NonnegSpectrumClass ℝ D := CStarAlgebra.instNonnegSpectrumClass
  let : StarOrderedRing B₀ := Subtype.starOrderedRing B₀
  let : SeparableSpace (N).V := h
  exact (N).countablyGenerated_of_separableSpace

theorem cornerAdjointMultiplier_val (T : D) (hpT : p*T = T) (hT : ∀ x ∈ S, T*x ∈ S)
    (hpTstar : p*star T = star T) (hTstar : ∀ x ∈ S, star T*x ∈ S) :
    (star (leftMultiplierAdjointable p q hq S hS T hpT hT hpTstar hTstar)).val =
      leftMultiplierCLM p q S (star T) hpTstar hTstar := by
  let L := leftMultiplierAdjointable p q hq S hS T hpT hT hpTstar hTstar
  apply ((N).isAdjoint_star L).unique
  intro x y
  apply Subtype.ext
  let x₀ : U := x
  let y₀ : U := y
  change star (T*x₀.val)*y₀.val = star x₀.val*(star T*y₀.val)
  rw [star_mul,mul_assoc]

theorem cornerCompact_adjointDefect {R : (N).V →L[ℂ] (N).V} {T : D}
    (hpT : p*T = T) (hT : ∀ x ∈ S, T*x ∈ S)
    (hpTstar : p*star T = star T) (hTstar : ∀ x ∈ S, star T*x ∈ S) {b : D}
    (hR : ∀ x : U, (show U from R x).val = b*x.val)
    (h : CornerHasCompactAction p q hq S hS ((T-star T)*b)) :
    let L := leftMultiplierAdjointable p q hq S hS T hpT hT hpTstar hTstar
    (L.val-(star L).val)*R ∈ (N).compactOperators := by
  intro L
  apply cornerCompact_of_pointwise p q hq S hS h
  intro x
  have hStar : (star L).val =
      (show (N).V →L[ℂ] (N).V from leftMultiplierCLM p q S (star T) hpTstar hTstar) :=
    cornerAdjointMultiplier_val p q hq S hS T hpT hT hpTstar hTstar
  rw [hStar]
  change T*(show U from R x).val - star T*(show U from R x).val = ((T-star T)*b)*x.val
  rw [hR, mul_assoc (T-star T) b, sub_mul]

def cornerKasparovCycle (hN : (N).CountablyGenerated)
    (hΓs : star Γ = Γ) (hΓ₂ : Γ*Γ = p) (hEven : ∀ a, Γ*π a = π a*Γ) (hOdd : Γ*F = -(F*Γ))
    {W : Set A} (hW : Dense W)
    (hComm : ∀ a ∈ W, CornerHasCompactAction p q hq S hS (F*π a - π a*F))
    (hSquare : ∀ a ∈ W, CornerHasCompactAction p q hq S hS ((F*F-p)*π a))
    (hAdjoint : ∀ a ∈ W, CornerHasCompactAction p q hq S hS ((F-star F)*π a)) :=
  letI : IsClosed (B₀ : Set D) := isClosed_restrictedCoefficientCorner q hq S hS
  letI : NonUnitalCStarAlgebra B₀ := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B₀
  let γ := leftMultiplierAdjointable p q hq S hS Γ hpΓ hΓ hpΓstar hΓstar
  let T := leftMultiplierAdjointable p q hq S hS F hpF hF hpFstar hFstar
  let R := leftMultiplierRepresentation p q hq S hS π hpπ hπ
  let R₀ : A →ₙₐ[ℂ] ((N).V →L[ℂ] (N).V) :=
    ((N).adjointable.val.toNonUnitalAlgHom).comp R.toNonUnitalAlgHom
  have hγ : star γ = γ := by
    apply Subtype.ext
    apply ((N).isAdjoint_star γ).unique
    intro x y
    apply Subtype.ext
    let x₀ : U := x
    let y₀ : U := y
    change star (Γ*x₀.val)*y₀.val = star x₀.val*(Γ*y₀.val)
    rw [star_mul,hΓs,mul_assoc]
  have hγ₂ : γ*γ = 1 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    let x₀ : U := x
    change Γ*(Γ*x₀.val) = x₀.val
    rw [← mul_assoc,hΓ₂]
    exact x₀.property.2.1
  have hR₀ (a : A) : ‖R₀ a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le R a
  have hRstar (a : A) : (N).IsAdjoint (R₀ a) (R₀ (star a)) := by
    change (N).IsAdjoint (R a).val (R (star a)).val
    rw [map_star]
    exact (N).isAdjoint_star (R a)
  have hReven (a : A) : γ.val*R₀ a = R₀ a*γ.val := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    let x₀ : U := x
    change Γ*(π a*x₀.val) = π a*(Γ*x₀.val)
    rw [← mul_assoc Γ (π a),hEven,mul_assoc]
  have hTodd : γ*T = -(T*γ) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    let x₀ : U := x
    change Γ*(F*x₀.val) = -(F*(Γ*x₀.val))
    rw [← mul_assoc Γ F,← mul_assoc F Γ,hOdd,neg_mul]
  have hComm₀ (a : A) (ha : a ∈ W) : T.val*R₀ a - R₀ a*T.val ∈ (N).compactOperators :=
    cornerCompact_of_pointwise p q hq S hS (hComm a ha) (fun x => by
      change F*(π a*x.val) - π a*(F*x.val) = (F*π a-π a*F)*x.val
      rw [sub_mul,mul_assoc F (π a),mul_assoc (π a) F])
  have hSquare₀ (a : A) (ha : a ∈ W) : (T.val*T.val - 1)*R₀ a ∈ (N).compactOperators :=
    cornerCompact_of_pointwise p q hq S hS (hSquare a ha) (fun x => by
      have h : p*(π a*x.val) = π a*x.val := by rw [← mul_assoc,hpπ]
      change F*(F*(π a*x.val)) - π a*x.val = ((F*F-p)*π a)*x.val
      rw [mul_assoc (F*F-p) (π a),sub_mul,mul_assoc F F,h])
  have hAdjoint₀ (a : A) (ha : a ∈ W) : (T.val-(star T).val)*R₀ a ∈ (N).compactOperators :=
    cornerCompact_adjointDefect p q hq S hS (R := R₀ a) hpF hF hpFstar hFstar
      (fun _ => rfl) (hAdjoint a ha)
  KasparovCycle.ofDenseOrdinary (N) hN γ T hγ hγ₂ R₀ hR₀ hRstar hReven hTodd
    hW hComm₀ hSquare₀ hAdjoint₀

def cornerSubalgebraKasparovCycle (L : NonUnitalStarSubalgebra ℂ D) (hL : IsClosed (L : Set D))
    (hpL : ∀ a : L, p * a.val = a.val) (hLmul : ∀ (a : L) x, x ∈ S → a.val*x ∈ S)
    (Γ F : D) (hpΓ : p * Γ = Γ) (hpF : p * F = F)
    (hpΓstar : p * star Γ = star Γ) (hpFstar : p * star F = star F)
    (hΓ : ∀ x ∈ S, Γ*x ∈ S) (hF : ∀ x ∈ S, F*x ∈ S)
    (hΓstar : ∀ x ∈ S, star Γ*x ∈ S) (hFstar : ∀ x ∈ S, star F*x ∈ S)
    (hSep : SeparableSpace ↥(U))
    (hΓs : star Γ = Γ) (hΓ₂ : Γ*Γ = p) (hEven : ∀ a : L, Γ*a.val = a.val*Γ) (hOdd : Γ*F = -(F*Γ))
    {W : Set L} (hW : Dense W)
    (hComm : ∀ a ∈ W, CornerHasCompactAction p q hq S hS (F*a.val - a.val*F))
    (hSquare : ∀ a ∈ W, CornerHasCompactAction p q hq S hS ((F*F-p)*a.val))
    (hAdjoint : ∀ a ∈ W, CornerHasCompactAction p q hq S hS ((F-star F)*a.val)) :=
  letI : IsClosed (L : Set D) := hL
  letI : NonUnitalCStarAlgebra L := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra L
  let ι : L →⋆ₙₐ[ℂ] D := NonUnitalStarSubalgebraClass.subtype L
  cornerKasparovCycle (A := ↥L) p q hq S hS ι hpL hLmul
    Γ F hpΓ hpF hpΓstar hpFstar hΓ hF hΓstar hFstar
    (restrictedRectangularHilbertModule_countablyGenerated p q hq S hS hSep) hΓs hΓ₂ hEven hOdd
    (W := W) hW hComm hSquare hAdjoint

end Bost.Analytic
