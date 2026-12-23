module

public import Bost.CrossedProduct.Basic

@[expose] public section

noncomputable section

namespace Bost.Analytic

open Bost.CrossedProduct ContinuousLinearMap

variable {𝕜 G A E : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

structure CovariantRepresentation (α : IsometricAction 𝕜 G A) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  representation : A →ₙₐ[𝕜] (E →L[𝕜] E)
  group : G →* (E →L[𝕜] E)
  representation_bound (a : A) : ‖representation a‖ ≤ ‖a‖
  group_bound (g : G) : ‖group g‖ ≤ 1
  covariant (g : G) (a : A) :
    group g * representation a = representation (α g a) * group g

namespace CovariantRepresentation

variable {α : IsometricAction 𝕜 G A} (P : CovariantRepresentation α E)

def homogeneous (g : G) (a : A) : E →L[𝕜] E := P.representation a * P.group g

theorem homogeneous_bound (g : G) (a : A) : ‖P.homogeneous g a‖ ≤ ‖a‖ := by
  calc
    ‖P.homogeneous g a‖ ≤ ‖P.representation a‖ * ‖P.group g‖ := norm_mul_le _ _
    _ ≤ ‖a‖ * 1 := mul_le_mul (P.representation_bound a) (P.group_bound g) (norm_nonneg _) (norm_nonneg _)
    _ = ‖a‖ := mul_one _

@[simp] theorem homogeneous_zero (g : G) : P.homogeneous g 0 = 0 := by simp [homogeneous]

theorem homogeneous_mul (g h : G) (a b : A) :
    P.homogeneous g a * P.homogeneous h b = P.homogeneous (g * h) (a * α g b) := by
  simp only [homogeneous, map_mul]
  calc
    _ = P.representation a * (P.group g * P.representation b) * P.group h := by simp only [mul_assoc]
    _ = _ := by rw [P.covariant]; simp only [mul_assoc]

variable [CompleteSpace E]

theorem summable_homogeneous (a : CrossedProduct α) : Summable (fun g => P.homogeneous g (a g)) :=
  Summable.of_norm_bounded a.summable_norm fun g => P.homogeneous_bound g _

def integratedLinear : CrossedProduct α →L[𝕜] (E →L[𝕜] E) :=
  ({ toFun := fun a => ∑' g, P.homogeneous g (a g)
     map_add' := fun a b => by
       simp only [CrossedProduct.add_apply, homogeneous, map_add, add_mul]
       exact (P.summable_homogeneous a).tsum_add (P.summable_homogeneous b)
     map_smul' := fun r a => by
       simp only [CrossedProduct.smul_apply, homogeneous, map_smul, smul_mul_assoc, RingHom.id_apply]
       exact (P.summable_homogeneous a).tsum_const_smul r } :
        CrossedProduct α →ₗ[𝕜] (E →L[𝕜] E)).mkContinuous 1 (fun a => by
    simp only [one_mul, norm_eq_tsum]
    exact tsum_of_norm_bounded a.summable_norm.hasSum (fun g => P.homogeneous_bound g _))

theorem integratedLinear_apply (a : CrossedProduct α) :
    P.integratedLinear a = ∑' g, P.homogeneous g (a g) := rfl

@[simp] theorem integratedLinear_single (g : G) (a : A) :
    P.integratedLinear (single (α := α) g a) = P.homogeneous g a := by
  rw [integratedLinear_apply, tsum_eq_single g (fun h hn => by simp [single_apply_of_ne hn])]
  simp

theorem integratedLinear_norm_le (a : CrossedProduct α) : ‖P.integratedLinear a‖ ≤ ‖a‖ := by
  rw [P.integratedLinear_apply, norm_eq_tsum]
  exact tsum_of_norm_bounded a.summable_norm.hasSum (fun g => P.homogeneous_bound g _)

theorem continuousLinear_eq_of_single {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    (L R : CrossedProduct α →L[𝕜] D)
    (h : ∀ g a, L (single (α := α) g a) = R (single g a)) (x : CrossedProduct α) :
    L x = R x := by
  have hL := x.hasSum_single.map L L.continuous
  have hR := x.hasSum_single.map R R.continuous
  have he : (fun g => R (single (α := α) g (x g))) = fun g => L (single (α := α) g (x g)) :=
    funext fun g => (h g (x g)).symm
  change HasSum (fun g => R (single (α := α) g (x g))) (R x) at hR
  rw [he] at hR
  exact hL.unique hR

variable [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem integratedLinear_single_mul (g : G) (a : A) (b : CrossedProduct α) :
    P.integratedLinear (single (α := α) g a * b) =
      P.integratedLinear (single (α := α) g a) * P.integratedLinear b := by
  let L := P.integratedLinear.comp (ContinuousLinearMap.mul 𝕜 (CrossedProduct α) (single g a))
  let R := (ContinuousLinearMap.mul 𝕜 (E →L[𝕜] E) (P.integratedLinear (single g a))).comp P.integratedLinear
  apply continuousLinear_eq_of_single L R _ b
  intro h x
  change P.integratedLinear (single (α := α) g a * single h x) =
    P.integratedLinear (single (α := α) g a) * P.integratedLinear (single h x)
  rw [single_mul_single, P.integratedLinear_single, P.integratedLinear_single, P.integratedLinear_single,
    P.homogeneous_mul]

def integrated : CrossedProduct α →ₙₐ[𝕜] (E →L[𝕜] E) where
  toFun := P.integratedLinear
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' a b := by
    let L := P.integratedLinear.comp ((ContinuousLinearMap.mul 𝕜 (CrossedProduct α)).flip b)
    let R := ((ContinuousLinearMap.mul 𝕜 (E →L[𝕜] E)).flip (P.integratedLinear b)).comp P.integratedLinear
    exact continuousLinear_eq_of_single L R (fun g x => P.integratedLinear_single_mul g x b) a

theorem continuous_integrated : Continuous P.integrated := P.integratedLinear.continuous

@[simp] theorem integrated_single (g : G) (a : A) :
    P.integrated (single (α := α) g a) = P.homogeneous g a := P.integratedLinear_single g a

end CovariantRepresentation

end Bost.Analytic
