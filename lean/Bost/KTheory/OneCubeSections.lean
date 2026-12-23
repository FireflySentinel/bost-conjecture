module

public import Bost.KTheory.CubeCurrying
public import Bost.KTheory.SuspensionNaturality

@[expose] public noncomputable section

open scoped unitInterval ZeroAtInfty
open Bost.Analytic Bost.Statement Bost.LocallyCompact Bost.LocallyCompact.CellBoundary

namespace Bost.KTheory

open HaarCrossedProduct

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]


local notation "Z" => suspensionSectionType (𝕜 := ℂ) (A := A)

def oneCubeSections : Susp 1 A →ₙₐ[ℂ] Z :=
  (suspensionSectionMap cubeZeroEval cubeZeroEval_isometry.continuous).comp (cubeCurryingHom 0)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem oneCubeSections_apply (f : Susp 1 A) (t : I) :
    (oneCubeSections f).val t = evaluateInterior (𝕜 := ℂ) (isOpen_openCube 1) (fun _ => t) f := by
  change cubeZeroEval (𝕜 := ℂ) ((cubeCurrying (𝕜 := ℂ) 0 f).val t) = _
  rw [← cubeZeroEval_evaluate _ (fun (i : Fin 0) => i.elim0),cubeCurrying_evaluate]
  exact congrArg (fun x => evaluateInterior (𝕜 := ℂ) (isOpen_openCube 1) x f)
    (funext fun i => Fin.cases rfl (fun j => j.elim0) i)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem isometry_oneCubeSections : Isometry (oneCubeSections (A := A)) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  let z := cubeCurrying (𝕜 := ℂ) 0 f
  have h : ‖oneCubeSections f‖ = ‖z‖ := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun t =>
        (cubeZeroEval_norm (𝕜 := ℂ) (z.val t)).le.trans (z.val.norm_coe_le_norm t)
    · exact (ContinuousMap.norm_le _ (norm_nonneg (oneCubeSections f))).mpr fun t =>
        (cubeZeroEval_norm (𝕜 := ℂ) (z.val t)).symm.le.trans
          ((oneCubeSections f).val.norm_coe_le_norm t)
  exact h.trans (cubeCurryingHom_norm (𝕜 := ℂ) 0 f)

def cubeZeroConstAlg : A →ₙₐ[ℂ] Susp 0 A :=
  (cubeZeroEval (𝕜 := ℂ)).inverse (cubeZeroConst (A := A))
    (fun _ => (cubeZeroEval_isometry (𝕜 := ℂ)).injective rfl) (fun _ => rfl)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem isometry_cubeZeroConstAlg : Isometry (cubeZeroConstAlg (A := A)) := by
  intro a b
  rw [← (cubeZeroEval_isometry (𝕜 := ℂ) (A := A)).edist_eq]
  rfl

def oneCubeUncurrying : Z →ₙₐ[ℂ] Susp 1 A :=
  let g := suspensionSectionMap cubeZeroConstAlg isometry_cubeZeroConstAlg.continuous
  let u := (cubeCurryingHom (𝕜 := ℂ) (A := A) 0).inverse (cubeUncurrying (𝕜 := ℂ) 0)
    (cubeCurrying_leftInverse 0) (cubeCurrying_rightInverse 0)
  u.comp g

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem oneCubeSections_uncurrying (x : Z) : oneCubeSections (oneCubeUncurrying x) = x := by
  let g := suspensionSectionMap (D := A) (E := Susp 0 A)
    cubeZeroConstAlg isometry_cubeZeroConstAlg.continuous
  let y := g x
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change cubeZeroEval (𝕜 := ℂ) ((cubeCurrying (𝕜 := ℂ) 0 (cubeUncurrying (𝕜 := ℂ) 0 y)).val t) = x.val t
  rw [cubeCurrying_rightInverse]
  rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem oneCubeUncurrying_sections (x : Susp 1 A) : oneCubeUncurrying (oneCubeSections x) = x :=
  isometry_oneCubeSections.injective (oneCubeSections_uncurrying (oneCubeSections x))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem surjective_oneCubeSections : Function.Surjective (oneCubeSections (A := A)) :=
  fun z => ⟨oneCubeUncurrying z,oneCubeSections_uncurrying z⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem isometry_oneCubeUncurrying : Isometry (oneCubeUncurrying (A := A)) := by
  intro a b
  rw [← isometry_oneCubeSections.edist_eq,oneCubeSections_uncurrying,oneCubeSections_uncurrying]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem oneCubeSections_map_eq {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (f : A →ₙₐ[ℂ] B) (hf : Continuous f) (x : Susp 1 A) (y : Susp 1 B)
    (h : ∀ t, (oneCubeSections y).val t = f ((oneCubeSections x).val t)) :
    y = suspensionMap f hf 1 x := by
  apply (isometry_oneCubeSections (A := B)).injective
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  have hx := oneCubeSections_apply x t
  have hy := oneCubeSections_apply (suspensionMap f hf 1 x) t
  have hm := evaluateInterior_suspensionMap f hf 1 (fun _ => t) x
  exact (h t).trans ((congrArg f hx).trans (hm.symm.trans hy.symm))

end Bost.KTheory
