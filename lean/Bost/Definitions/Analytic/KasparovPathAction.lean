module

public import Definitions.Analytic.CrossedInvolution
public import Definitions.Analytic.HilbertModuleComplete
public import Definitions.Analytic.KasparovCycle

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace Bost.Analytic

section CoefficientAction

variable {𝕜 J G B : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [TopologicalSpace J] [CompactSpace J] (β : IsometricAction 𝕜 G B)

def sectionActionOn (g : G) (f : C(J, B)) : C(J, B) :=
  ⟨fun t => β g (f t), (AddMonoidHomClass.isometry_of_norm (β g) (β.norm_toMonoidHom g)).continuous.comp f.continuous⟩

def sectionAction : IsometricAction 𝕜 G C(J, B) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := sectionActionOn β g
          invFun := sectionActionOn β g⁻¹
          left_inv f := ContinuousMap.ext fun t => by
            change β g⁻¹ (β g (f t)) = f t
            exact DFunLike.congr_fun (show β.toMonoidHom g⁻¹ * β.toMonoidHom g = 1 by
              rw [← map_mul, inv_mul_cancel, map_one]) (f t)
          right_inv f := ContinuousMap.ext fun t => by
            change β g (β g⁻¹ (f t)) = f t
            exact DFunLike.congr_fun (show β.toMonoidHom g * β.toMonoidHom g⁻¹ = 1 by
              rw [← map_mul, mul_inv_cancel, map_one]) (f t)
          map_mul' f h := ContinuousMap.ext fun t => map_mul (β g) (f t) (h t)
          map_add' f h := ContinuousMap.ext fun t => map_add (β g) (f t) (h t) }
      map_one' := RingEquiv.ext fun f => ContinuousMap.ext fun t => DFunLike.congr_fun (map_one β.toMonoidHom) (f t)
      map_mul' g h := RingEquiv.ext fun f => ContinuousMap.ext fun t => DFunLike.congr_fun (map_mul β.toMonoidHom g h) (f t) }
  norm_toMonoidHom g f := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t =>
        (β.norm_toMonoidHom g (f t)).trans_le (f.norm_coe_le_norm t)
    · exact (ContinuousMap.norm_le _ (norm_nonneg (sectionActionOn β g f))).mpr fun t =>
        (β.norm_toMonoidHom g (f t)).symm.trans_le ((sectionActionOn β g f).norm_coe_le_norm t)
  smul_toMonoidHom g r f := ContinuousMap.ext fun t => β.smul_toMonoidHom g r (f t)

end CoefficientAction

end Bost.Analytic
