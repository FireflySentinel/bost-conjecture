module

public import Bost.KK.Existence.RestrictionOperators
public import Bost.LocallyCompact.KasparovCycle

@[expose] public noncomputable section

namespace Bost.KK.Existence.RealRestriction

open Bost.Analytic ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B]

local instance restrictActionReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance restrictActionTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance restrictActionStar : StarModule ℝ B := RealCStar.starModule_real (𝕜 := 𝕜)


def action (β : IsometricAction 𝕜 G B) : IsometricAction ℝ G B where
  toMonoidHom := β.toMonoidHom
  norm_toMonoidHom g b := β.norm_apply g b
  smul_toMonoidHom g r b := β.map_smul g (r:𝕜) b

instance (β : IsometricAction 𝕜 G B) [β.PreservesStar] : (action β).PreservesStar :=
  ⟨fun g b => IsometricAction.PreservesStar.map_star (α := β) g b⟩

instance (β : IsometricAction 𝕜 G B) [TopologicalSpace G] [β.StronglyContinuous] : (action β).StronglyContinuous :=
  ⟨fun b => IsometricAction.StronglyContinuous.continuous_orbit (α := β) b⟩

variable {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

local instance restrictActionModule : NormedSpace ℝ E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance restrictActionModuleTower : IsScalarTower ℝ 𝕜 E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev equivariant : EquivariantHilbertModule (action β) where
  hilbert := module E.hilbert
  act g := { toLinearEquiv := (E.act g).toLinearEquiv.restrictScalars ℝ, norm_map' := (E.act g).norm_map }
  act_one := E.act_one
  act_mul := E.act_mul
  act_right := E.act_right
  act_inner := E.act_inner

instance [TopologicalSpace G] [E.StronglyContinuous] : (equivariant E).StronglyContinuous :=
  ⟨fun x => EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) x⟩

theorem restrict_translate (g : G) (T : E.hilbert.adjointable) :
    restrictAdjointable E.hilbert (E.translate g T)=(equivariant E).translate g (restrictAdjointable E.hilbert T) := by
  apply Subtype.ext
  ext x
  rfl

end Bost.KK.Existence.RealRestriction
