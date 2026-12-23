module

public import Bost.KK.Existence.RealOperators
public import Bost.KK.RealCStar.Basic

@[expose] public noncomputable section

namespace Bost.KK.Existence.RealRestriction

open Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B]

local instance restrictBReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance restrictBTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance restrictBStar : StarModule ℝ B := RealCStar.starModule_real (𝕜 := 𝕜)


abbrev module (M : HilbertModule 𝕜 B) : HilbertModule ℝ B := by
  letI : NormedSpace ℝ M.V := NormedSpace.restrictScalars ℝ 𝕜 _
  letI : IsScalarTower ℝ 𝕜 M.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact {
    V := M.V
    normedGroup := inferInstance
    normedSpace := inferInstance
    complete := inferInstance
    right := M.right.bilinearRestrictScalars ℝ
    right_mul := M.right_mul
    right_bound := M.right_bound
    inner := M.inner
    inner_add := M.inner_add
    inner_smul r x y := M.inner_smul (r : 𝕜) x y
    inner_right := M.inner_right
    inner_star := M.inner_star
    inner_positive := M.inner_positive
    inner_norm := M.inner_norm
    inner_bound := M.inner_bound }

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
  (c : KasparovCycle α β)

local instance restrictAReal : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
local instance restrictATower : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance restrictAScalarTower : IsScalarTower ℝ A A := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance restrictASmulComm : SMulCommClass ℝ A A := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance restrictVReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance restrictVTower : IsScalarTower ℝ 𝕜 c.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def representation : A →⋆ₙₐ[ℝ] (module c.E.hilbert).adjointable where
  toFun a := ⟨(c.representation a).restrictScalars ℝ,(c.representation (star a)).restrictScalars ℝ,c.representation_star a⟩
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => congrArg (fun T => T x) (map_zero c.representation))
  map_add' a b := Subtype.ext (ContinuousLinearMap.ext fun x => congrArg (fun T => T x) (map_add c.representation a b))
  map_mul' a b := Subtype.ext (ContinuousLinearMap.ext fun x => congrArg (fun T => T x) (map_mul c.representation a b))
  map_smul' r a := Subtype.ext (ContinuousLinearMap.ext fun x => congrArg (fun T => T x) (map_smul c.representation (r : 𝕜) a))
  map_star' a := by
    let T : (module c.E.hilbert).adjointable := ⟨(c.representation a).restrictScalars ℝ,
      (c.representation (star a)).restrictScalars ℝ,c.representation_star a⟩
    have h : (module c.E.hilbert).IsAdjoint T.val ((c.representation (star a)).restrictScalars ℝ) :=
      fun x y => c.representation_star a x y
    exact Subtype.ext (((module c.E.hilbert).isAdjoint_star T).unique h).symm

omit [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem representation_apply (a : A) (x : c.E.hilbert.V) : (representation c a).val x=c.representation a x := rfl

end Bost.KK.Existence.RealRestriction
