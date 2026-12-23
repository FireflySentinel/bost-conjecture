module

public import Bost.Amenable.HigsonKasparovExteriorSplit
public import Bost.Amenable.HigsonKasparovTransitionIso
public import Bost.Amenable.HigsonKasparovCenterTransition

@[expose] public noncomputable section

open scoped TensorProduct ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

theorem fockIndexJoin_zero_right (U : Finset (Fin m)) : fockIndexJoin m 0 (U,∅) = U := by
  ext i
  exact fockIndexJoin_mem_left U (∅ : Finset (Fin 0)) i

theorem fockJoin_tmul_vacuum_zero_right (x : Fock m) :
    fockJoin m 0 (x ⊗ₜ[ℂ] vacuum 0) = x := by
  let L := (fockJoin m 0).toLinearEquiv.toLinearMap.comp
    ((TensorProduct.mk ℂ (Fock m) (Fock 0)).flip (vacuum 0))
  have h : L = LinearMap.id := by
    apply (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).toBasis.ext
    intro U
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,L,LinearMap.comp_apply,
      LinearMap.flip_apply,TensorProduct.mk_apply,LinearMap.id_apply]
    change fockJoin m 0 (eK U ⊗ₜ[ℂ] eK (∅ : Finset (Fin 0))) = eK U
    rw [fockJoin_apply,fockIndexJoin_zero_right]
  exact congrArg (fun T : Fock m →ₗ[ℂ] Fock m => T x) h

theorem realSplit_zero_right (x : RealVec m) : realSplit (n:=0) x = (x,0) := by
  apply Prod.ext
  · rfl
  · ext i
    exact Fin.elim0 i

theorem leftCoordinateIncl_zero_right (x : RealVec m) : leftCoordinateIncl m 0 x = x := by
  change realJoin (m:=m) (n:=0) (x,0) = x
  nth_rw 1 [← realSplit_zero_right x]
  exact realJoin_realSplit (m:=m) (n:=0) x

theorem splitStageCoordinates_zero_right (x : StageSpace m) :
    splitStageCoordinates m 0 x = ((x.1,0,0),x.2) := by
  change ((x.1,((realSplit (n:=0) x.2.1).2,(realSplit (n:=0) x.2.2).2)),
    ((realSplit (n:=0) x.2.1).1,(realSplit (n:=0) x.2.2).1)) = _
  rw [realSplit_zero_right,realSplit_zero_right]

theorem stageTransition_zero_right (f : Stage m) : stageTransition m 0 f = f := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro u
  change splitSpinHom m 0 (transitionFunction f (splitStageCoordinates m 0 x)) u = _
  rw [splitStageCoordinates_zero_right]
  let U := fockJoin m 0
  let T := transitionFunction (n:=0) f ((x.1,0,0),x.2)
  change (U.conjStarAlgEquiv T) u = f x u
  calc
    _ = (U.conjStarAlgEquiv T) (U (u ⊗ₜ[ℂ] vacuum 0)) :=
      congrArg (fun v : Fock m => U.conjStarAlgEquiv T v) (fockJoin_tmul_vacuum_zero_right u).symm
    _ = U (T (u ⊗ₜ[ℂ] vacuum 0)) := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
    _ = U (f x u ⊗ₜ[ℂ] vacuum 0) := congrArg U (transition_axis_vacuum f u x.1 x.2)
    _ = _ := fockJoin_tmul_vacuum_zero_right (f x u)

end Bost.Amenable.HigsonKasparov
