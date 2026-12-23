module

public import Bost.Criterion.Haar.Objects

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u v

variable (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G]

local instance scalarULiftStarRing : StarRing (ULift.{u} 𝕜) where
  star x := ⟨star x.down⟩
  star_involutive x := ULift.down_injective (star_star x.down)
  star_mul x y := ULift.down_injective (star_mul x.down y.down)
  star_add x y := ULift.down_injective (star_add x.down y.down)

local instance scalarULiftStar : StarModule 𝕜 (ULift.{u} 𝕜) where
  star_smul r x := ULift.down_injective (star_smul r x.down)

local instance scalarULiftCStar : CStarRing (ULift.{u} 𝕜) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.down

abbrev scalarAlg : GAlgebra.{u} 𝕜 G where
  carrier := ULift.{u} 𝕜
  action := IsometricAction.trivial

theorem scalarAlg_isCStar : IsCStar 𝕜 (ULift.{u} 𝕜) := by
  apply isCStar_iff_quasi.mpr
  intro a
  obtain ⟨b,h₁,h₂⟩ := (isCStar_iff_quasi.mp (Criterion.Haar.scalar_isCStar 𝕜)) a.down
  exact ⟨ULift.up b, ULift.down_injective h₁, ULift.down_injective h₂⟩

def scalarObj : Obj.{u} 𝕜 G where
  alg := scalarAlg 𝕜 G
  admissible := ⟨⟨fun _ _ => rfl⟩,scalarAlg_isCStar 𝕜,inferInstance⟩
  continuous := ⟨fun _ => continuous_const⟩

def scalarDown : (scalarObj.{u,v} 𝕜 G).alg.carrier →⋆ₙₐ[𝕜] 𝕜 where
  toFun := ULift.down
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

variable {𝕜 G}

abbrev trivialCoeffObj (B : Type u) [NonUnitalNormedRing B] [StarRing B]
    [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SeparableSpace B] : Obj.{u} 𝕜 G := by
  letI : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
  letI : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
  letI : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
  exact {
    alg := { carrier := B, action := IsometricAction.trivial }
    admissible := ⟨⟨fun _ _ => rfl⟩,Fact.out,inferInstance⟩
    continuous := ⟨fun _ => continuous_const⟩ }

end Bost.KK.ScalarIndex
