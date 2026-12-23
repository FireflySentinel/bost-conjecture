module

public import Bost.Criterion.Haar.CompactGreenJulgAction
public import Bost.LocallyCompact.HaarDescentModule

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter

variable {𝕜 : Type} {A G : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarRing A] [CStarRing A]
  [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

local instance greenFixedReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance greenFixedTower : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable (E : EquivariantHilbertModule α) [E.StronglyContinuous]

local instance greenFixedModuleReal : NormedSpace ℝ E.hilbert.V :=
  NormedSpace.restrictScalars ℝ 𝕜 E.hilbert.V
local instance greenFixedModuleTower : IsScalarTower ℝ 𝕜 E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def greenFixedCoefficient (x y : E.hilbert.V) : C(G,A) :=
  ⟨fun g => E.hilbert.inner x (E.act g y),
    (E.hilbert.innerCLM x).continuous.comp
      (EquivariantHilbertModule.StronglyContinuous.continuous_orbit y)⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarModule 𝕜 A] [Fact (IsCStar 𝕜 A)]
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [CompactSpace G] [BorelSpace G]
  [α.StronglyContinuous] [α.PreservesStar] [μ.IsHaarMeasure] in
theorem greenFixedCoefficient_haarPairing (x y : E.hilbert.V) :
    E.haarPairing μ (greenFixedSection α E x) (greenFixedSection α E y) = greenFixedCoefficient α E x y :=
  funext (greenFixedSection_inner α E μ x y)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarModule 𝕜 A]
  [Fact (IsCStar 𝕜 A)] [α.PreservesStar] in
theorem greenFixedSection_haarRight (x : E.hilbert.V) (b : C(G,A)) (h : G) :
    E.haarRight μ (greenFixedSection α E x) (greenCrossedVector α b) h =
      greenFixedSection α E (greenTensorValue α E μ x b) h := by
  let : IsInvInvariant μ := compactHaarProbability_isInvInvariant μ
  let f := fun t => E.hilbert.right (α t (greenCrossedVector α b (t⁻¹*h))) (E.act t x)
  let L := (E.act h).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let u := greenTensorSection α E x b
  have hu : Integrable u μ := u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ t, f t ∂μ) = L (∫ t, u t ∂μ)
  rw [← L.integral_comp_comm hu]
  refine (integral_mul_left_eq_self (μ := μ) f h).symm.trans
    ((integral_inv_eq_self (fun t => f (h*t)) μ).symm.trans ?_)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change E.hilbert.right (α (h*t⁻¹) (α ((h*t⁻¹)⁻¹*h) (b ((h*t⁻¹)⁻¹*h)))) (E.act (h*t⁻¹) x) =
    E.act h (E.hilbert.right (b t) (E.act t⁻¹ x))
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,← α.mul_apply]
  simp only [mul_assoc,inv_mul_cancel,mul_one,E.act_right,← E.act_mul]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [StarModule 𝕜 A]
  [Fact (IsCStar 𝕜 A)] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] [α.PreservesStar] in
theorem greenFixedSection_operator (T : E.hilbert.V →L[𝕜] E.hilbert.V)
    (hT : ∀ g x, T (E.act g x) = E.act g (T x)) (x : E.hilbert.V) (g : G) :
    T (greenFixedSection α E x g) = greenFixedSection α E (T x) g := hT g x

variable [μ.WeaklyRegular]

local notation "M" => greenRegularModule (𝕜 := 𝕜) (B := A) μ
local notation "J" => greenContinuousEmbed (𝕜 := 𝕜) (B := A) μ
local notation "L" => greenRegularEquivariant α μ

theorem greenRegular_fixedCoefficient (b d : C(G,A)) (g : G) :
    greenFixedCoefficient α (L) (J b) (J d) g = ∫ t, star (b t) * α g (d (t*g)) ∂μ := by
  change (M).inner (J b) (greenRegularActionCLM α μ g (J d)) = _
  rw [greenRegularActionCLM_embed,greenContinuousEmbed_inner]
  rfl

end Bost.Criterion.Haar
