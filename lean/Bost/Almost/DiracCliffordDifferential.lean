module

public import Bost.Almost.DiracCliffordSymbol
public import Bost.Lafforgue.Poincare.EquivariantWedge
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Lafforgue
open scoped InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "n" => Module.finrank ℝ V
local notation "b" => stdOrthonormalBasis ℝ V

omit [MeasurableSpace V] [BorelSpace V] in
theorem wedgeField_extC (β : V → V →L[ℝ] ℝ) (x : V) :
    C.wedgeField β x = extC ((ContinuousLinearMap.adjoint ((C.frame x).symm : V →L[ℝ] V))
      ((InnerProductSpace.toDual ℝ V).symm (β x))) := by
  let v := (ContinuousLinearMap.adjoint ((C.frame x).symm : V →L[ℝ] V))
    ((InnerProductSpace.toDual ℝ V).symm (β x))
  have hv : (β x).comp ((C.frame x).symm : V →L[ℝ] V) = innerSL ℝ v := by
    apply ContinuousLinearMap.ext
    intro y
    change β x ((C.frame x).symm y) = ⟪v,y⟫_ℝ
    rw [adjoint_inner_left]
    have h := (InnerProductSpace.toDual ℝ V).apply_symm_apply (β x)
    exact (congrArg (fun L : V →L[ℝ] ℝ => L ((C.frame x).symm y)) h).symm
  apply ContinuousLinearMap.ext
  intro a
  change C.wedgeRaw β (fun _ => a) x = extC v a
  apply PiLp.ext
  intro ⟨k,hk⟩
  rcases k with _ | k
  · change toFib V 0 ((0 : Alt V 0).compContinuousLinearMap _) = 0
    rw [show (0 : Alt V 0).compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V) = 0 by ext; simp, map_zero]
  · change toFib V (k+1) ((wedge1 (β x) (C.unfrm (fun _ => a) k x)).compContinuousLinearMap _) =
      toFib V (k+1) (extMul v ((toFib V k).symm (a ⟨k,by omega⟩)))
    rw [wedge1_comp,hv]
    have h := C.frmT_unfrm (fun _ => a)
    have he : toFib V k ((C.unfrm (fun _ => a) k x).compContinuousLinearMap ((C.frame x).symm : V →L[ℝ] V)) = a ⟨k,by omega⟩ :=
      congrArg (fun z : H => z ⟨k,by omega⟩) (congrFun h x)
    have he' := congrArg (toFib V k).symm he
    rw [(toFib V k).symm_apply_apply] at he'
    rw [he']
    rfl

end Bost.Lafforgue.Chart
