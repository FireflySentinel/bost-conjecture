module

public import Bost.KK.Excision.Pulled

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped ZeroAtInfty CStarAlgebra Matrix.Norms.L2Operator

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford Family Suspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local instance localOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance localStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance localCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance localStarRing : StarRing (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

theorem defect_apply_eq (a : J.alg.carrier) (x : openCube 8)
    (v : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
      (EuclideanSpace ℂ (Fin 2 × Fin 8))).V) :
    (E.diagonalTotal x).val ((coeff E.dilation
        ((E.rep (p := p)).φ x (E.coneInclusion.toHom a))).val v) -
      (E.total x).val ((coeff E.dilation
        ((E.rep (p := p)).φ x (E.coneInclusion.toHom a))).val v) =
    (E.defectFamily a x).val v := by
  rw [E.phi_coneInclusion]
  rfl

theorem commute_apply_eq (a : J.alg.carrier) (x : openCube 8)
    (v : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
      (EuclideanSpace ℂ (Fin 2 × Fin 8))).V) :
    (E.diagonalTotal x).val ((coeff E.dilation
        ((E.rep (p := p)).φ x (E.coneInclusion.toHom a))).val v) =
      (coeff E.dilation ((E.rep (p := p)).φ x (E.coneInclusion.toHom a))).val
        ((E.diagonalTotal x).val v) := by
  rw [E.phi_coneInclusion]
  exact congrArg (fun T : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable => T.val v) (E.diagonal_commute x a)

end Bost.KK.Excision.SemiSplit
