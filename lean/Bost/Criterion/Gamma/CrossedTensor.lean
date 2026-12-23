module

public import Bost.Criterion.Haar.ReducedFunctorBase
public import Bost.KK.External.TensorObject
public import Bost.LocallyCompact.HaarInvolution

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.External Haar OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (B R : Obj.{u} ℂ G)

local instance crossedTensorOrder (X : Obj.{u} ℂ G) : PartialOrder X.alg.carrier :=
  CStarAlgebra.spectralOrder _

local instance crossedTensorStarOrder (X : Obj.{u} ℂ G) : StarOrderedRing X.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance crossedTensorCStar (X : Obj.{u} ℂ G) : NonUnitalCStarAlgebra (reducedCarrier μ X) :=
  universalReducedHaarCStarAlgebra X.alg.action μ

def tensorElement (b : B.alg.carrier) (r : R.alg.carrier) : (B.tensor R).alg.carrier :=
  shrinkUp (minimalElementary b r)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem tensorElement_add_left (b b' : B.alg.carrier) (r : R.alg.carrier) :
    tensorElement B R (b + b') r = tensorElement B R b r + tensorElement B R b' r :=
  (congrArg shrinkUp (show minimalElementary (b + b') r = minimalElementary b r +
    minimalElementary b' r from Subtype.ext (spatialElementary_add_left _ _ _))).trans
    (map_add shrinkUp _ _)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem tensorElement_smul_left (c : ℂ) (b : B.alg.carrier) (r : R.alg.carrier) :
    tensorElement B R (c • b) r = c • tensorElement B R b r :=
  (congrArg shrinkUp (show minimalElementary (c • b) r = c • minimalElementary b r from
    Subtype.ext (spatialElementary_smul_left _ _ _))).trans (map_smul shrinkUp _ _)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem tensorElement_add_right (b : B.alg.carrier) (r r' : R.alg.carrier) :
    tensorElement B R b (r + r') = tensorElement B R b r + tensorElement B R b r' :=
  (congrArg shrinkUp (show minimalElementary b (r + r') = minimalElementary b r +
    minimalElementary b r' from Subtype.ext (spatialElementary_add_right _ _ _))).trans
    (map_add shrinkUp _ _)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem tensorElement_smul_right (c : ℂ) (b : B.alg.carrier) (r : R.alg.carrier) :
    tensorElement B R b (c • r) = c • tensorElement B R b r :=
  (congrArg shrinkUp (show minimalElementary b (c • r) = c • minimalElementary b r from
    Subtype.ext (spatialElementary_smul_right _ _ _))).trans (map_smul shrinkUp _ _)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem tensorElement_mul (b b' : B.alg.carrier) (r r' : R.alg.carrier) :
    tensorElement B R b r * tensorElement B R b' r' = tensorElement B R (b * b') (r * r') :=
  (map_mul shrinkUp _ _).symm.trans (congrArg shrinkUp (show minimalElementary b r *
    minimalElementary b' r' = minimalElementary (b * b') (r * r') from
    Subtype.ext (spatialElementary_mul b b' r r').symm))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem tensorElement_star (b : B.alg.carrier) (r : R.alg.carrier) :
    star (tensorElement B R b r) = tensorElement B R (star b) (star r) :=
  (map_star shrinkUp _).symm.trans (congrArg shrinkUp (show star (minimalElementary b r) =
    minimalElementary (star b) (star r) from Subtype.ext (spatialElementary_star b r).symm))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem norm_tensorElement_le (b : B.alg.carrier) (r : R.alg.carrier) :
    ‖tensorElement B R b r‖ ≤ ‖r‖ * ‖b‖ := by
  refine (NonUnitalStarAlgHom.norm_apply_le shrinkUp _).trans ?_
  rw [mul_comm]
  exact norm_spatialElementary_le b r

def tensorWith (r : R.alg.carrier) : B.alg.carrier →L[ℂ] (B.tensor R).alg.carrier :=
  LinearMap.mkContinuous
    { toFun := fun b => tensorElement B R b r
      map_add' := fun b b' => tensorElement_add_left B R b b' r
      map_smul' := fun c b => tensorElement_smul_left B R c b r }
    ‖r‖ fun b => norm_tensorElement_le B R b r

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem tensorWith_apply (r : R.alg.carrier) (b : B.alg.carrier) :
    tensorWith B R r b = tensorElement B R b r := rfl

variable (hR : ∀ (g : G) r, R.alg.action g r = r)

include hR in
omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
theorem action_tensorElement (g : G) (b : B.alg.carrier) (r : R.alg.carrier) :
    (B.tensor R).alg.action g (tensorElement B R b r) =
      tensorElement B R (B.alg.action g b) r := by
  change shrinkUp (minimalAction B.alg.action R.alg.action g (shrinkDown (shrinkUp
    (minimalElementary b r)))) = _
  rw [show shrinkDown (shrinkUp (minimalElementary b r) : (B.tensor R).alg.carrier) =
    minimalElementary b r from Equiv.apply_symm_apply _ _, minimalAction_elementary, hR]
  rfl

def productElement (p : HaarCrossedProduct B.alg.action μ) (r : R.alg.carrier) :
    HaarCrossedProduct (B.tensor R).alg.action μ :=
  HaarCrossedProduct.ofIntegrable (fun g => tensorWith B R r (p g))
    ((tensorWith B R r).integrable_comp (L1.integrable_coeFn (show Lp B.alg.carrier 1 μ from p)))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem productElement_ae (p : HaarCrossedProduct B.alg.action μ) (r : R.alg.carrier) :
    (productElement μ B R p r : G → (B.tensor R).alg.carrier) =ᵐ[μ]
      fun g => tensorElement B R (p g) r :=
  HaarCrossedProduct.coe_ofIntegrable _ _

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
theorem productElement_add (p : HaarCrossedProduct B.alg.action μ) (r r' : R.alg.carrier) :
    productElement μ B R p (r + r') = productElement μ B R p r + productElement μ B R p r' := by
  refine Lp.ext ?_
  filter_upwards [productElement_ae μ B R p (r + r'), productElement_ae μ B R p r,
    productElement_ae μ B R p r', Lp.coeFn_add (show Lp _ 1 μ from productElement μ B R p r)
      (show Lp _ 1 μ from productElement μ B R p r')] with g h₁ h₂ h₃ h₄
  refine h₁.trans (Eq.trans ?_ h₄.symm)
  rw [Pi.add_apply, h₂, h₃, tensorElement_add_right]

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
theorem productElement_smul (p : HaarCrossedProduct B.alg.action μ) (c : ℂ) (r : R.alg.carrier) :
    productElement μ B R p (c • r) = c • productElement μ B R p r := by
  refine Lp.ext ?_
  filter_upwards [productElement_ae μ B R p (c • r), productElement_ae μ B R p r,
    Lp.coeFn_smul c (show Lp _ 1 μ from productElement μ B R p r)] with g h₁ h₂ h₃
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  rw [Pi.smul_apply, h₂, tensorElement_smul_right]

include hR in
omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
theorem productElement_mul (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p)
    (r r' : R.alg.carrier) :
    productElement μ B R p r * productElement μ B R p r' = productElement μ B R p (r * r') := by
  refine HaarCrossedProduct.ext ?_
  have hpi : Integrable (fun g => p g) μ := L1.integrable_coeFn (show Lp B.alg.carrier 1 μ from p)
  have hpp : (p : G → B.alg.carrier) =ᵐ[μ] twistedConvolution B.alg.action μ p p := by
    have h := HaarCrossedProduct.coe_mul p p
    rwa [hp] at h
  filter_upwards [HaarCrossedProduct.coe_mul (productElement μ B R p r) (productElement μ B R p r'),
    productElement_ae μ B R p (r * r'), hpp,
    (integrable_convolutionKernel B.alg.action μ hpi hpi).prod_left_ae] with g h₁ h₂ h₃ hi
  rw [h₁, h₂, h₃]
  change ∫ h, convolutionKernel (B.tensor R).alg.action (productElement μ B R p r)
    (productElement μ B R p r') (h, g) ∂μ = tensorWith B R (r * r')
      (∫ h, convolutionKernel B.alg.action p p (h, g) ∂μ)
  rw [← (tensorWith B R (r * r')).integral_comp_comm hi]
  refine integral_congr_ae ?_
  filter_upwards [productElement_ae μ B R p r,
    ((quasiMeasurePreserving_mul_right μ g).comp (quasiMeasurePreserving_inv μ)).ae (productElement_ae μ B R p r')] with h k₁ k₂
  change productElement μ B R p r h * (B.tensor R).alg.action h
    (productElement μ B R p r' (h⁻¹ * g)) = tensorElement B R (p h * B.alg.action h (p (h⁻¹ * g))) (r * r')
  change productElement μ B R p r' (h⁻¹ * g) = tensorElement B R (p (h⁻¹ * g)) r' at k₂
  rw [k₁, k₂, action_tensorElement B R hR, tensorElement_mul]

include hR in
theorem productElement_star (p : HaarCrossedProduct B.alg.action μ) (hp : star p = p)
    (r : R.alg.carrier) : star (productElement μ B R p r) = productElement μ B R p (star r) := by
  refine HaarCrossedProduct.ext ?_
  have hpp : (p : G → B.alg.carrier) =ᵐ[μ] starRepresentative B.alg.action p := by
    have h := HaarCrossedProduct.coe_star B.alg.action μ p
    rwa [hp] at h
  filter_upwards [HaarCrossedProduct.coe_star (B.tensor R).alg.action μ (productElement μ B R p r),
    productElement_ae μ B R p (star r), hpp,
    (quasiMeasurePreserving_inv_haar μ).ae (productElement_ae μ B R p r)] with g h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  change (modularCharacter g : ℝ) • (B.tensor R).alg.action g
    (star (productElement μ B R p r g⁻¹)) =
      tensorElement B R ((modularCharacter g : ℝ) • B.alg.action g (star (p g⁻¹))) (star r)
  rw [h₄, tensorElement_star, action_tensorElement B R hR]
  have hs (t : ℝ) (x : B.alg.carrier) :
      tensorElement B R (t • x) (star r) = t • tensorElement B R x (star r) := by
    rw [← IsScalarTower.algebraMap_smul ℂ t x, tensorElement_smul_left,
      IsScalarTower.algebraMap_smul]
  exact (hs _ _).symm

def productHom (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p) (hps : star p = p) :
    R.alg.carrier →⋆ₙₐ[ℂ] reducedCarrier μ (B.tensor R) :=
  (universalRegularHaarComparison (B.tensor R).alg.action μ).comp
    { toFun := productElement μ B R p
      map_zero' := by
        have h := productElement_smul μ B R p 0 0
        rwa [zero_smul, zero_smul] at h
      map_add' := productElement_add μ B R p
      map_smul' := productElement_smul μ B R p
      map_mul' := fun r r' => (productElement_mul μ B R hR p hp r r').symm
      map_star' := fun r => (productElement_star μ B R hR p hps r).symm }

theorem productHom_apply (p : HaarCrossedProduct B.alg.action μ) (hp : p * p = p) (hps : star p = p)
    (r : R.alg.carrier) :
    productHom μ B R hR p hp hps r =
      universalRegularHaarComparison (B.tensor R).alg.action μ (productElement μ B R p r) := rfl

end Bost.Criterion.Gamma
