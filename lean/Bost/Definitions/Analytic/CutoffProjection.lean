module

public import Definitions.Analytic.CrossedInvolution

@[expose] public section

noncomputable section

open scoped Classical ZeroAtInfty

open Filter ZeroAtInftyContinuousMap

namespace Bost.Analytic

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

variable {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

def translateZeroAtInfty (g : G) (f : C₀(X, A)) : C₀(X, A) :=
  f.comp (Homeomorph.smul g⁻¹).toCocompactMap

def translateZeroAtInftyEquiv (g : G) : C₀(X, A) ≃+* C₀(X, A) where
  toFun := translateZeroAtInfty g
  invFun := translateZeroAtInfty g⁻¹
  left_inv f := ZeroAtInftyContinuousMap.ext fun x => by
    change f (g⁻¹ • (g⁻¹)⁻¹ • x) = f x
    simp
  right_inv f := ZeroAtInftyContinuousMap.ext fun x => by
    change f ((g⁻¹)⁻¹ • g⁻¹ • x) = f x
    simp
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

def zeroAtInftyAction : IsometricAction 𝕜 G C₀(X, A) where
  toMonoidHom := {
    toFun := translateZeroAtInftyEquiv (X := X) (A := A)
    map_one' := RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
      change f ((1 : G)⁻¹ • x) = f x
      simp
    map_mul' g h := RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
      change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
      rw [mul_inv_rev, mul_smul] }
  norm_toMonoidHom g f := by
    change ‖translateZeroAtInfty g f‖ = ‖f‖
    have bound (u : G) (h : C₀(X, A)) : ‖translateZeroAtInfty u h‖ ≤ ‖h‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg h)).mpr fun x =>
        h.toBCF.norm_coe_le_norm (u⁻¹ • x)
    apply le_antisymm (bound g f)
    have hi : translateZeroAtInfty g⁻¹ (translateZeroAtInfty g f) = f :=
      (translateZeroAtInftyEquiv g).left_inv f
    simpa only [hi] using bound g⁻¹ (translateZeroAtInfty g f)
  smul_toMonoidHom g c f := by
    change translateZeroAtInfty g (c • f) = c • translateZeroAtInfty g f
    ext x
    rfl

end Bost.Analytic
