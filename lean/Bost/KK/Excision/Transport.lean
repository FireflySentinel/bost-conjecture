module

public import Bost.KK.Excision.Intertwine
public import Bost.KK.Excision.Diagonalize

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped ZeroAtInfty CStarAlgebra Matrix.Norms.L2Operator

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford BottTensor Family

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local notation "H" => EuclideanSpace ℂ (Fin 2 × Fin 8)
local notation "M₀" => selfHilbertModule (𝕜 := ℂ) (B := J.alg.carrier)
local notation "L₁" => HilbertTensor.hilb (𝕜 := ℂ) M₀ H
local notation "L₂" => HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert H

local instance transportOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance transportStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance transportCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance : (selfEquivariantModule J.alg.action).StronglyContinuous :=
  ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := J.alg.action) x⟩
local instance transportStarRing₁ : StarRing (L₁).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _
local instance transportStarRing₂ : StarRing (L₂).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

def clifCycle : J.Cycle (J.suspN 8) :=
  invariantOp (BottCycle.bottCycle J) (bottOperatorAt J 1) (bottOperatorAt_admissible J 1)
    (bottOperatorAt_invariant J 1)

def transport : (clifCycle (J := J)).E.hilbert.V →L[ℂ] E.diagonalCycle.E.hilbert.V :=
  E.embeddingField

theorem diagonal_rep_apply (a : J.alg.carrier) (v : C₀(openCube 8, (L₂).V)) (x : openCube 8) :
    (show C₀(openCube 8, (L₂).V) from E.diagonalCycle.representation a v) x =
      (coeff E.dilation (E.idealRep a)).val (v x) := by
  change (coeff E.dilation ((E.rep (p := p)).φ x (E.coneInclusion.toHom a))).val (v x) = _
  rw [E.phi_coneInclusion]

theorem transport_operator (x : (clifCycle (J := J)).E.hilbert.V) :
    E.diagonalCycle.operator.val (E.transport x) =
      E.transport ((clifCycle (J := J)).operator.val x) :=
  ZeroAtInftyContinuousMap.ext fun t =>
    E.diagonalTotal_embedding t ((show C₀(openCube 8, (L₁).V) from x) t)

theorem transport_grading (x : (clifCycle (J := J)).E.hilbert.V) :
    E.diagonalCycle.grading.val (E.transport x) =
      E.transport ((clifCycle (J := J)).grading.val x) :=
  ZeroAtInftyContinuousMap.ext fun t =>
    (E.embedding_matrix (parity ℂ) ((show C₀(openCube 8, (L₁).V) from x) t)).symm

theorem transport_rep (a : J.alg.carrier) (x : (clifCycle (J := J)).E.hilbert.V) :
    E.diagonalCycle.representation a (E.transport x) =
      E.transport ((clifCycle (J := J)).representation a x) :=
  ZeroAtInftyContinuousMap.ext fun t =>
    (E.diagonal_rep_apply a (E.embeddingField x) t).trans
      (E.embedding_rep a ((show C₀(openCube 8, (L₁).V) from x) t)).symm

theorem transport_act (g : G) (x : (clifCycle (J := J)).E.hilbert.V) :
    E.diagonalCycle.E.act g (E.transport x) = E.transport ((clifCycle (J := J)).E.act g x) :=
  ZeroAtInftyContinuousMap.ext fun t =>
    (E.embedding_act g ((show C₀(openCube 8, (L₁).V) from x) t)).symm

theorem transport_inner (x y : (clifCycle (J := J)).E.hilbert.V) :
    E.diagonalCycle.E.hilbert.inner (E.transport x) (E.transport y) =
      (clifCycle (J := J)).E.hilbert.inner x y :=
  ZeroAtInftyContinuousMap.ext fun t =>
    E.embedding_inner ((show C₀(openCube 8, (L₁).V) from x) t)
      ((show C₀(openCube 8, (L₁).V) from y) t)

theorem transport_range (a : J.alg.carrier) (y : E.diagonalCycle.E.hilbert.V) :
    E.diagonalCycle.representation a y ∈ Set.range E.transport := by
  obtain ⟨z, hz⟩ := E.exists_embeddingField a y
  exact ⟨z, ZeroAtInftyContinuousMap.ext fun t => (hz t).trans (E.diagonal_rep_apply a y t).symm⟩

end Bost.KK.Excision.SemiSplit
