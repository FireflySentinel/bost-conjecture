module

public import Bost.KK.RealTensor.Cone

@[expose] public noncomputable section

open scoped TensorProduct unitInterval

namespace Bost.KK.RealTensor

open Analytic Statement Existence MeyerNest Criterion

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G)

def coneElement (z : Product (unitCone.{u}) A) : (coefficientCone A).alg.carrier :=
  (show MeyerNest.Cone.sub (KKCone.hom (coefficientComplexification A)) from
    ⟨(pointComponent A z, pathComponent A z),
      ⟨pathComponent_zero A z, pathComponent_one A z⟩⟩)

theorem coneElement_ext {p q : (coefficientCone A).alg.carrier}
    (h₁ : (show MeyerNest.Cone.sub (KKCone.hom (coefficientComplexification A)) from p).1.1 =
      (show MeyerNest.Cone.sub (KKCone.hom (coefficientComplexification A)) from q).1.1)
    (h₂ : ∀ t, (show MeyerNest.Cone.sub (KKCone.hom (coefficientComplexification A)) from p).1.2 t =
      (show MeyerNest.Cone.sub (KKCone.hom (coefficientComplexification A)) from q).1.2 t) :
    p = q :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

def coneHom : Product (unitCone.{u}) A →⋆ₙₐ[ℝ] (coefficientCone A).alg.carrier where
  toFun := coneElement A
  map_smul' r z := coneElement_ext A (map_smul (pointComponent A) r z)
    (fun t => map_smul (pathValue A t) r z)
  map_zero' := coneElement_ext A (map_zero (pointComponent A)) (fun t => map_zero (pathValue A t))
  map_add' x y := coneElement_ext A (map_add (pointComponent A) x y)
    (fun t => map_add (pathValue A t) x y)
  map_mul' x y := coneElement_ext A (map_mul (pointComponent A) x y)
    (fun t => map_mul (pathValue A t) x y)
  map_star' x := coneElement_ext A (map_star (pointComponent A) x)
    (fun t => map_star (pathValue A t) x)

def scalarPath (g : C(I, ℝ)) (h₀ : g 0 = 0) (h₁ : g 1 = 0)
    (w : (Realify.obj complexLine.{u}).alg.carrier) :
    Flat (Realify.obj complexLine.{u}).alg.carrier :=
  ⟨⟨fun t => g t • w, g.continuous.smul continuous_const⟩,
    ⟨by change g 0 • w = 0; rw [h₀, zero_smul], by change g 1 • w = 0; rw [h₁, zero_smul]⟩⟩

def flatUnit : Flat (Realify.obj complexLine.{u}).alg.carrier →⋆ₙₐ[ℝ]
    (unitCone.{u}).alg.carrier where
  toFun p := (show MeyerNest.Cone.sub (KKCone.hom unitComplexification.{u}) from
    ⟨(0, p.1), ⟨p.2.1, p.2.2.trans (map_zero (unitComplexification.{u}).toHom).symm⟩⟩)
  map_smul' r p := Subtype.ext (Prod.ext (smul_zero r).symm rfl)
  map_zero' := rfl
  map_add' p q := Subtype.ext (Prod.ext (add_zero (0 : (realUnit.{u}).alg.carrier)).symm rfl)
  map_mul' p q := Subtype.ext (Prod.ext (mul_zero (0 : (realUnit.{u}).alg.carrier)).symm rfl)
  map_star' p := Subtype.ext (Prod.ext (star_zero (realUnit.{u}).alg.carrier).symm rfl)

theorem flatUnit_injective : Function.Injective (flatUnit.{u}) := fun p q h =>
  Subtype.ext (congrArg (fun z : (unitCone.{u}).alg.carrier =>
    (show MeyerNest.Cone.sub (KKCone.hom unitComplexification.{u}) from z).1.2) h)

theorem flatUnit_ideal (q : (unitCone.{u}).alg.carrier)
    (p : Flat (Realify.obj complexLine.{u}).alg.carrier) :
    ∃ k, flatUnit.{u} k = q * flatUnit.{u} p := by
  let q' := (show MeyerNest.Cone.sub (KKCone.hom unitComplexification.{u}) from q).1
  refine ⟨⟨q'.2 * p.1, ⟨?_, ?_⟩⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
  · change q'.2 0 * p.1 0 = 0
    rw [p.2.1, mul_zero]
  · change q'.2 1 * p.1 1 = 0
    rw [p.2.2, mul_zero]
  · change (0 : (realUnit.{u}).alg.carrier) = q'.1 * 0
    rw [mul_zero]

theorem flatInclusion_ideal (q : C(I, (Realify.obj complexLine.{u}).alg.carrier))
    (p : Flat (Realify.obj complexLine.{u}).alg.carrier) :
    ∃ k, flatInclusion (Realify.obj complexLine.{u}).alg.carrier k =
      q * flatInclusion (Realify.obj complexLine.{u}).alg.carrier p := by
  refine ⟨⟨q * p.1, ⟨?_, ?_⟩⟩, rfl⟩
  · change q 0 * p.1 0 = 0
    rw [p.2.1, mul_zero]
  · change q 1 * p.1 1 = 0
    rw [p.2.2, mul_zero]

def flatLift : Product (unitCone.{u}) A →⋆ₙₐ[ℝ] Product (unitCone.{u}) A :=
  NonUnitalStarAlgHom.id ℝ _

def flatMap : Carrier (Flat (Realify.obj complexLine.{u}).alg.carrier) A.alg.carrier →⋆ₙₐ[ℝ]
    Product (unitCone.{u}) A :=
  map flatUnit.{u} (NonUnitalStarAlgHom.id ℝ A.alg.carrier)

theorem flatMap_isometry : Isometry (flatMap A) := by
  have : Fact (IsCStar ℝ (unitCone.{u}).alg.carrier) := ⟨(unitCone.{u}).admissible.2.1⟩
  refine AddMonoidHomClass.isometry_of_norm (flatMap A) fun w => ?_
  exact le_antisymm (RealCStar.norm_map_le (𝕜 := ℝ) (isCStar _ _) (flatMap A) w)
    (norm_le_norm_map_ideal flatUnit.{u} flatUnit_injective flatUnit_ideal w)

def flatValue (t : I) : Flat (Realify.obj complexLine.{u}).alg.carrier →⋆ₙₐ[ℝ]
    (Realify.obj complexLine.{u}).alg.carrier :=
  (evaluationHom t).comp (flatInclusion (Realify.obj complexLine.{u}).alg.carrier)

theorem pathValue_flatMap (t : I)
    (w : Carrier (Flat (Realify.obj complexLine.{u}).alg.carrier) A.alg.carrier) :
    pathValue A t (flatMap A w) =
      complexSplit A (map (flatValue.{u} t) (NonUnitalStarAlgHom.id ℝ A.alg.carrier) w) := by
  change complexSplit A (map (conePath.{u} t) _ (map flatUnit.{u} _ w)) = _
  refine congrArg (complexSplit A) ?_
  exact DFunLike.congr_fun (map_comp_map flatUnit.{u} (NonUnitalStarAlgHom.id ℝ A.alg.carrier)
    (conePath.{u} t) (NonUnitalStarAlgHom.id ℝ A.alg.carrier)) w

theorem norm_le_of_flat_paths
    (w : Carrier (Flat (Realify.obj complexLine.{u}).alg.carrier) A.alg.carrier) {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ t, ‖pathValue A t (flatMap A w)‖ ≤ M) : ‖w‖ ≤ M := by
  have : Fact (IsCStar ℝ C(I, (Realify.obj complexLine.{u}).alg.carrier)) :=
    ⟨RealCStar.isCStar_continuousMap I (Realify.obj complexLine.{u}).admissible.2.1⟩
  let J := map (flatInclusion (Realify.obj complexLine.{u}).alg.carrier)
    (NonUnitalStarAlgHom.id ℝ A.alg.carrier)
  have h₁ : ‖w‖ ≤ ‖J w‖ :=
    norm_le_norm_map_ideal (flatInclusion (Realify.obj complexLine.{u}).alg.carrier)
      (fun _ _ h => Subtype.ext h) flatInclusion_ideal w
  refine h₁.trans (norm_le_of_evaluations (J w) hM₀ fun t => ?_)
  have h₂ : map (evaluationHom t) (NonUnitalStarAlgHom.id ℝ A.alg.carrier) (J w) =
      map (flatValue.{u} t) (NonUnitalStarAlgHom.id ℝ A.alg.carrier) w :=
    DFunLike.congr_fun (map_comp_map (flatInclusion (Realify.obj complexLine.{u}).alg.carrier)
      (NonUnitalStarAlgHom.id ℝ A.alg.carrier) (evaluationHom t)
      (NonUnitalStarAlgHom.id ℝ A.alg.carrier)) w
  rw [h₂, ← complexSplit_norm A, ← pathValue_flatMap]
  exact hM t

end Bost.KK.RealTensor
