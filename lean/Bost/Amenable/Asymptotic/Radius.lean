module

public import Bost.Amenable.Asymptotic.Negligible
public import Bost.Amenable.Asymptotic.MatrixFamily
public import Bost.Amenable.Asymptotic.ScalarCycle
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => E.module.hilbert

local instance : CStarAlgebra (M).adjointable := HilbertModule.complexAdjointable (M)

local instance : ContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ (M).adjointable) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance : IsometricContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ (M).adjointable)
    IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

local instance : PartialOrder (openCube 1 →ᵇ (M).adjointable) := CStarAlgebra.spectralOrder _

local instance : StarOrderedRing (openCube 1 →ᵇ (M).adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance : CStarAlgebra (Calkin E) :=
  OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (negligibleClosedIdeal E)

local instance : ContinuousFunctionalCalculus ℝ (Calkin E) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

theorem negligible_matrixFamily {a b c d : openCube 1 →ᵇ (M).adjointable}
    (ha : Negligible E a) (hb : Negligible E b) (hc : Negligible E c) (hd : Negligible E d) :
    Negligible E.double (matrixFamily E a b c d) :=
  ⟨fun x => matrixOp_mem E (ha.compact x) (hb.compact x) (hc.compact x) (hd.compact x),
    tendsto_matrixOp E ha.vanish hb.vanish hc.vanish hd.vanish⟩

theorem matrixFamily_star (a b c d : openCube 1 →ᵇ (M).adjointable) :
    star (matrixFamily E a b c d) = matrixFamily E (star a) (star c) (star b) (star d) :=
  BoundedContinuousFunction.ext fun x => matrixOp_star E (a x) (b x) (c x) (d x)

theorem matrixFamily_mul (a b c d a' b' c' d' : openCube 1 →ᵇ (M).adjointable) :
    matrixFamily E a b c d * matrixFamily E a' b' c' d' =
      matrixFamily E (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') :=
  BoundedContinuousFunction.ext fun x =>
    matrixOp_mul E (a x) (b x) (c x) (d x) (a' x) (b' x) (c' x) (d' x)

theorem matrixFamily_sub (a b c d a' b' c' d' : openCube 1 →ᵇ (M).adjointable) :
    matrixFamily E a b c d - matrixFamily E a' b' c' d' =
      matrixFamily E (a - a') (b - b') (c - c') (d - d') :=
  BoundedContinuousFunction.ext fun x =>
    matrixOp_sub E (a x) (b x) (c x) (d x) (a' x) (b' x) (c' x) (d' x)

theorem matrixFamily_translate (k : G) (a b c d : openCube 1 →ᵇ (M).adjointable) :
    translateFamily E.double k (matrixFamily E a b c d) =
      matrixFamily E (translateFamily E k a) (translateFamily E k b) (translateFamily E k c)
        (translateFamily E k d) :=
  BoundedContinuousFunction.ext fun x => matrixOp_translate E k (a x) (b x) (c x) (d x)

def translateStar (k : G) :
    (openCube 1 →ᵇ (M).adjointable) →⋆ₐ[ℂ] (openCube 1 →ᵇ (M).adjointable) where
  toFun := translateFamily E k
  map_one' := map_one (translateHomFamily E k)
  map_mul' := map_mul (translateHomFamily E k)
  map_zero' := map_zero (translateHomFamily E k)
  map_add' := map_add (translateHomFamily E k)
  commutes' c := BoundedContinuousFunction.ext fun x => by
    change multiplierAction E.module k (algebraMap ℂ (M).adjointable c) =
      algebraMap ℂ (M).adjointable c
    rw [Algebra.algebraMap_eq_smul_one, (multiplierAction E.module).smul_toMonoidHom, map_one]
  map_star' := translateFamily_star E k

theorem continuous_translateStar (k : G) : Continuous (translateStar E k) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact norm_translateFamily_sub E k f g).continuous

structure RadiusBounds (r : openCube 1 →ᵇ (M).adjointable) : Prop where
  selfAdjoint : IsSelfAdjoint r
  spectrum : spectrum ℝ r ⊆ Icc 0 1

variable {E}

def radiusCalculus (r : openCube 1 →ᵇ (M).adjointable) (f : ℝ → ℝ) :
    openCube 1 →ᵇ (M).adjointable :=
  cfc f r

theorem calkinMap_radiusCalculus {r : openCube 1 →ᵇ (M).adjointable} (hr : RadiusBounds E r)
    {f : ℝ → ℝ} (hf : Continuous f) :
    calkinMap E (radiusCalculus r f) = cfc f (calkinMap E r) :=
  (calkinMap E).map_cfc f r (hf := hf.continuousOn)
    (hφ := (negligibleClosedIdeal E).quotientStarHom_continuous) (ha := hr.selfAdjoint)
    (hφa := hr.selfAdjoint.map (calkinMap E))

theorem translate_radiusCalculus {r : openCube 1 →ᵇ (M).adjointable} (hr : RadiusBounds E r)
    {f : ℝ → ℝ} (hf : Continuous f) (k : G) :
    translateFamily E k (radiusCalculus r f) = radiusCalculus (translateFamily E k r) f :=
  (translateStar E k).map_cfc f r (hf := hf.continuousOn) (hφ := continuous_translateStar E k)
    (ha := hr.selfAdjoint) (hφa := hr.selfAdjoint.map (translateStar E k))

theorem RadiusBounds.translate {r : openCube 1 →ᵇ (M).adjointable} (hr : RadiusBounds E r)
    (k : G) : RadiusBounds E (translateFamily E k r) :=
  ⟨hr.selfAdjoint.map (translateStar E k),
    (AlgHom.spectrum_apply_subset ((translateStar E k).toAlgHom.restrictScalars ℝ) r).trans
      hr.spectrum⟩

theorem continuous_radiusCalculus {X : Type*} [TopologicalSpace X]
    (r : X → openCube 1 →ᵇ (M).adjointable) (hc : Continuous r) (hr : ∀ x, RadiusBounds E (r x))
    {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun x => radiusCalculus (r x) f :=
  Continuous.cfc' isCompact_Icc f hc (fun x => (hr x).spectrum) hf.continuousOn
    fun x => (hr x).selfAdjoint

end Bost.Asymptotic
