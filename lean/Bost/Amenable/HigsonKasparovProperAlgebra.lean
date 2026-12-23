module

public import Bost.Amenable.HigsonKasparovSeparableAlgebra
public import Bost.Amenable.HigsonKasparovSecondCountable
public import Bost.Amenable.HigsonKasparovAffineCenterAction
public import Bost.Amenable.ProperSupportedObject
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public noncomputable section

open Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : AffineData H G)

def hilbertAlgebraG : Bost.Statement.GAlgebra ℂ G where
  carrier := HilbertAlgebra H
  action := hilbertAlgebraAction A

instance hilbertAlgebraG_star : (hilbertAlgebraG A).action.PreservesStar :=
  hilbertAlgebraAction_preservesStar A

omit [CompleteSpace H] [SeparableSpace H] in
theorem hilbertAlgebra_isCStar : Bost.Statement.IsCStar ℂ (HilbertAlgebra H) := by
  intro a
  let : PartialOrder (Unitization ℂ (HilbertAlgebra H)) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Unitization ℂ (HilbertAlgebra H)) := CStarAlgebra.spectralOrderedRing _
  exact CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right (star_mul_self_nonneg _))

omit [CompleteSpace H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem hilbertAlgebraG_admissible : (hilbertAlgebraG A).Admissible :=
  ⟨hilbertAlgebraAction_preservesStar A,hilbertAlgebra_isCStar (H:=H),hilbertAlgebra_separable H⟩

def hilbertAlgebraObject (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) : Bost.KK.Obj ℂ G where
  alg := hilbertAlgebraG A
  admissible := hilbertAlgebraG_admissible A
  continuous := hilbertAlgebraAction_stronglyContinuous A hlinear hcocycle

omit [SeparableSpace H] in
theorem hilbertAlgebra_center_action_continuous (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) :
    @ContinuousSMul G (Center H) (centerMulAction H A).toSMul inferInstance inferInstance :=
  by
    let _ : MulAction G (Center H) := centerMulAction H A
    exact ⟨continuous_centerAction A hlinear hcocycle⟩

def hilbertAlgebraProperSupported (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle)
    (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2,z.2))) :
    ProperSupportedObject G where
  obj := hilbertAlgebraObject A hlinear hcocycle
  space := Center H
  action := centerMulAction H A
  continuousAction := hilbertAlgebra_center_action_continuous A hlinear hcocycle
  properAction := by
    let _ : MulAction G (Center H) := centerMulAction H A
    exact ⟨hproper⟩
  centerHom := hilbertAlgebraCentralHom H
  central := hilbertAlgebraCentralHom_commute H
  nondegenerate := hilbertAlgebraCentralHom_nonDegenerate H
  equivariant g f f' hf' := by
    let _ : MulAction G (Center H) := centerMulAction H A
    have he : f' = centerPullAction A g f := ZeroAtInftyContinuousMap.ext fun x =>
      (hf' x).trans (centerPullAction_apply A g f x).symm
    rw [he]
    exact hilbertAlgebraCentralHom_equivariant A g f

end Bost.Amenable.HigsonKasparov
