module

public import Bost.Lafforgue.Poincare.EquivariantFrameTransport
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise InnerProductSpace

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem Lam.bil_ext {a b : Lam V} (h : ∀ x, Lam.bil V a x = Lam.bil V b x) : a = b := by
  have h0 : Lam.cj V a = Lam.cj V b := ext_inner_right ℂ fun x => by
    rw [← Lam.bil_eq_inner,← Lam.bil_eq_inner,h]
  exact (Lam.cj_cj V a).symm.trans ((congrArg (Lam.cj V) h0).trans (Lam.cj_cj V b))

noncomputable def Lam.bilLinear (a : Lam V) : Lam V →L[ℂ] ℂ :=
  ({ toFun := Lam.bil V a, map_add' := Lam.bil_add_right V a, map_smul' := fun c b => Lam.bil_smul_right V c a b } :
    Lam V →ₗ[ℂ] ℂ).mkContinuous ‖a‖ (Lam.norm_bil_le V a)

theorem Lam.bilLinear_apply (a b : Lam V) : Lam.bilLinear a b = Lam.bil V a b := rfl

noncomputable def Lam.bilLinearCLM : Lam V →L[ℂ] (Lam V →L[ℂ] ℂ) := by
  letI : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  exact LinearMap.toContinuousLinearMap
    { toFun := Lam.bilLinear
      map_add' := fun a b => ContinuousLinearMap.ext fun x => Lam.bil_add_left V a b x
      map_smul' := fun c a => ContinuousLinearMap.ext fun x => Lam.bil_smul_left V c a x }

theorem Lam.bilLinearCLM_apply (a : Lam V) : Lam.bilLinearCLM a = Lam.bilLinear a := rfl

noncomputable def bilDualEquiv {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (L : E →ₗ[ℂ] Module.Dual ℂ E) (hL : Function.Injective L) : E ≃ₗ[ℂ] Module.Dual ℂ E :=
  L.linearEquivOfInjective hL (Subspace.dual_finrank_eq).symm

noncomputable def bilEquivTranspose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (L : E ≃ₗ[ℂ] Module.Dual ℂ E) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (L.symm.toLinearMap.comp (T.toLinearMap.dualMap.comp L.toLinearMap)).toContinuousLinearMap

theorem bilEquivTranspose_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (L : E ≃ₗ[ℂ] Module.Dual ℂ E) (T : E →L[ℂ] E) (x y : E) :
    L (bilEquivTranspose L T x) y = L x (T y) := by
  change L (L.symm (T.toLinearMap.dualMap (L x))) y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

noncomputable def Lam.bilDualLin : Lam V →ₗ[ℂ] Module.Dual ℂ (Lam V) :=
  { toFun := fun a => (Lam.bilLinear a).toLinearMap
    map_add' := fun a b => LinearMap.ext fun x => Lam.bil_add_left V a b x
    map_smul' := fun c a => LinearMap.ext fun x => Lam.bil_smul_left V c a x }

theorem Lam.bilDualLin_injective : Function.Injective (Lam.bilDualLin (V := V)) :=
  fun _ _ h => Lam.bil_ext (fun x => congrFun (congrArg (fun L : Module.Dual ℂ (Lam V) => (L : Lam V → ℂ)) h) x)

noncomputable def Lam.bilEquiv : Lam V ≃ₗ[ℂ] Module.Dual ℂ (Lam V) := by
  letI : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  exact bilDualEquiv Lam.bilDualLin Lam.bilDualLin_injective

theorem Lam.bilEquiv_apply (a b : Lam V) : Lam.bilEquiv a b = Lam.bil V a b := rfl

noncomputable def Lam.bilTranspose (L : Lam V →L[ℂ] Lam V) : Lam V →L[ℂ] Lam V := by
  letI : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  exact bilEquivTranspose Lam.bilEquiv L

theorem Lam.bilTranspose_apply (L : Lam V →L[ℂ] Lam V) (a b : Lam V) :
    Lam.bil V (Lam.bilTranspose L a) b = Lam.bil V a (L b) := by
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  unfold Lam.bilTranspose
  simpa only [Lam.bilEquiv_apply] using bilEquivTranspose_pair (Lam.bilEquiv (V := V)) L a b

theorem Lam.bilTranspose_id : Lam.bilTranspose (ContinuousLinearMap.id ℂ (Lam V)) = ContinuousLinearMap.id ℂ (Lam V) := by
  apply ContinuousLinearMap.ext
  intro a
  exact Lam.bil_ext fun b => Lam.bilTranspose_apply _ _ _

theorem Lam.bilTranspose_comp (A B : Lam V →L[ℂ] Lam V) :
    Lam.bilTranspose (A.comp B) = (Lam.bilTranspose B).comp (Lam.bilTranspose A) := by
  apply ContinuousLinearMap.ext
  intro a
  apply Lam.bil_ext
  intro b
  exact (Lam.bilTranspose_apply (A.comp B) a b).trans ((Lam.bilTranspose_apply A a (B b)).symm.trans (Lam.bilTranspose_apply B (Lam.bilTranspose A a) b).symm)

noncomputable def Lam.bilTransposeCLM : (Lam V →L[ℂ] Lam V) →L[ℂ] (Lam V →L[ℂ] Lam V) := by
  letI : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  exact LinearMap.toContinuousLinearMap
    { toFun := Lam.bilTranspose
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro a
        apply Lam.bil_ext
        intro b
        simp only [Lam.bilTranspose_apply,add_apply,Lam.bil_add_right,Lam.bil_add_left]
      map_smul' := by
        intro c A
        apply ContinuousLinearMap.ext
        intro a
        apply Lam.bil_ext
        intro b
        simp only [Lam.bilTranspose_apply,smul_apply,Lam.bil_smul_right,Lam.bil_smul_left,RingHom.id_apply] }

end Bost.Lafforgue
