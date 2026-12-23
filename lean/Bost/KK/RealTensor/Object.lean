module

public import Bost.KK.RealTensor.Ideal
public import Bost.KK.HomomorphismHomotopy
public import Bost.KK.Descent.Factorization.SplitExactGeneral
public import Bost.KK.External.TensorContinuity
public import Bost.Criterion.Universal

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped TensorProduct unitInterval

namespace Bost.KK.RealTensor

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

instance factCStar (X : Obj.{u} ℝ G) : Fact (IsCStar ℝ X.alg.carrier) := ⟨X.admissible.2.1⟩

abbrev Product (D : Obj.{u} ℝ PUnit.{1}) (A : Obj.{u} ℝ G) : Type u :=
  Carrier D.alg.carrier A.alg.carrier

variable (D : Obj.{u} ℝ PUnit.{1}) (A : Obj.{u} ℝ G)

def actionStarHom (g : G) : A.alg.carrier →⋆ₙₐ[ℝ] A.alg.carrier where
  toFun := A.alg.action g
  map_smul' := A.alg.action.map_smul g
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := map_mul _
  map_star' := IsometricAction.PreservesStar.map_star g

def actionMap (g : G) : Product D A →⋆ₙₐ[ℝ] Product D A :=
  map (NonUnitalStarAlgHom.id ℝ D.alg.carrier) (actionStarHom A g)

theorem actionMap_tmul (g : G) (d : D.alg.carrier) (a : A.alg.carrier) :
    actionMap D A g (tmul d a) = tmul d (A.alg.action g a) :=
  map_tmul _ _ d a

theorem actionMap_one (x : Product D A) : actionMap D A 1 x = x :=
  DFunLike.congr_fun (hom_ext (f := actionMap D A 1) (g := NonUnitalStarAlgHom.id ℝ _)
    (continuous_map _ _) continuous_id fun d a => by
      rw [actionMap_tmul, A.alg.action.one_apply]
      rfl) x

theorem actionMap_mul (g h : G) (x : Product D A) :
    actionMap D A (g * h) x = actionMap D A g (actionMap D A h x) :=
  DFunLike.congr_fun (hom_ext (f := actionMap D A (g * h))
    (g := (actionMap D A g).comp (actionMap D A h)) (continuous_map _ _)
    ((continuous_map _ _).comp (continuous_map _ _)) fun d a => by
      rw [NonUnitalStarAlgHom.comp_apply, actionMap_tmul, actionMap_tmul, actionMap_tmul,
        A.alg.action.mul_apply]) x

def actionEquiv (g : G) : Product D A ≃+* Product D A where
  toFun := actionMap D A g
  invFun := actionMap D A g⁻¹
  left_inv x := by rw [← actionMap_mul, inv_mul_cancel, actionMap_one]
  right_inv x := by rw [← actionMap_mul, mul_inv_cancel, actionMap_one]
  map_mul' := map_mul _
  map_add' := map_add _

theorem norm_actionMap_le (g : G) (x : Product D A) : ‖actionMap D A g x‖ ≤ ‖x‖ :=
  RealCStar.norm_map_le (𝕜 := ℝ) (isCStar _ _) (actionMap D A g) x

def action : IsometricAction ℝ G (Product D A) where
  toMonoidHom :=
    { toFun := actionEquiv D A
      map_one' := RingEquiv.ext (actionMap_one D A)
      map_mul' g h := RingEquiv.ext (actionMap_mul D A g h) }
  norm_toMonoidHom g x := by
    refine le_antisymm (norm_actionMap_le D A g x) ?_
    have h := norm_actionMap_le D A g⁻¹ (actionMap D A g x)
    rwa [← actionMap_mul, inv_mul_cancel, actionMap_one] at h
  smul_toMonoidHom g := map_smul (actionMap D A g)

theorem continuous_action (x : Product D A) : Continuous fun g : G => actionMap D A g x := by
  have hd : Dense (Set.range (tens D.alg.carrier A.alg.carrier)) := denseRange_tens
  refine External.continuous_of_dense_isometric (fun g => actionMap D A g)
    (fun g => AddMonoidHomClass.isometry_of_norm (actionMap D A g)
      ((action D A).norm_toMonoidHom g)) hd ?_ x
  rintro _ ⟨t, rfl⟩
  induction t with
  | add x y hx hy => exact (hx.add hy).congr fun g => by simp only [Pi.add_apply, map_add]
  | tmul d a =>
    have hc : Continuous fun g : G => tmul d (A.alg.action g a) :=
      (continuous_tmul D.alg.carrier A.alg.carrier).comp
        (continuous_const.prodMk (IsometricAction.StronglyContinuous.continuous_orbit a))
    exact hc.congr fun g => (actionMap_tmul D A g d a).symm

def object : Obj.{u} ℝ G where
  alg :=
    { carrier := Product D A
      action := action D A }
  admissible := ⟨⟨fun g x => map_star (actionMap D A g) x⟩, isCStar _ _,
    inferInstanceAs (SeparableSpace (Carrier D.alg.carrier A.alg.carrier))⟩
  continuous := ⟨continuous_action D A⟩

variable {D}
variable {D' : Obj.{u} ℝ PUnit.{1}}

def coefficientHom (f : EquivHom D D') : EquivHom (object D A) (object D' A) where
  toHom := map f.toHom (NonUnitalStarAlgHom.id ℝ A.alg.carrier)
  equivariant g x :=
    DFunLike.congr_fun (hom_ext (D := D.alg.carrier) (A := A.alg.carrier)
      (f := (map f.toHom (NonUnitalStarAlgHom.id ℝ A.alg.carrier)).comp (actionMap D A g))
      (g := (actionMap D' A g).comp (map f.toHom (NonUnitalStarAlgHom.id ℝ A.alg.carrier)))
      ((continuous_map _ _).comp (continuous_map _ _))
      ((continuous_map _ _).comp (continuous_map _ _)) fun d a => by
        rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.comp_apply, actionMap_tmul,
          map_tmul, map_tmul, actionMap_tmul]
        rfl) x

theorem coefficientHom_tmul (f : EquivHom D D') (d : D.alg.carrier) (a : A.alg.carrier) :
    (coefficientHom A f).toHom (tmul d a) = tmul (f.toHom d) a :=
  map_tmul _ _ d a

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def functor : StarObj.{u} ℝ PUnit.{1} ⥤ Obj.{u} ℝ G where
  obj D := object D A
  map {D D'} f := ofHom (coefficientHom (D := D) (D' := D') A f)
  map_id D := by
    have h : coefficientHom (D := D) (D' := D) A (EquivHom.id _) = EquivHom.id (object D A) :=
      EquivHom.ext fun x => DFunLike.congr_fun map_id_id x
    exact (congrArg ofHom h).trans (ofHom_id _)
  map_comp {D D' D''} f f' := by
    have h : coefficientHom (D := D) (D' := D'') A (EquivHom.comp f f') =
        (coefficientHom (D := D) (D' := D') A f).comp
          (coefficientHom (D := D') (D' := D'') A f') :=
      EquivHom.ext fun x => (DFunLike.congr_fun
        (map_comp_map (D := (D : Obj.{u} ℝ PUnit.{1}).alg.carrier)
          (A := A.alg.carrier) (EquivHom.toHom f) (NonUnitalStarAlgHom.id ℝ _)
          (EquivHom.toHom f') (NonUnitalStarAlgHom.id ℝ _)) x).symm
    exact (congrArg ofHom h).trans (ofHom_comp _ _)

theorem functor_homotopyInvariant : Criterion.HomotopyInvariant (functor A) := by
  intro X Y H hH hE
  let X' : Obj.{u} ℝ PUnit.{1} := X
  let Y' : Obj.{u} ℝ PUnit.{1} := Y
  let f (t : I) : EquivHom X' Y' := ⟨H t, hE t⟩
  have hcont (x : X'.alg.carrier ⊗[ℝ] A.alg.carrier) :
      Continuous fun t => (coefficientHom A (f t)).toHom (tens _ _ x) := by
    induction x with
    | add x y hx hy =>
      refine (hx.add hy).congr fun t => ?_
      rw [Pi.add_apply, map_add]
      exact (map_add (coefficientHom A (f t)).toHom _ _).symm
    | tmul d a =>
      have h : Continuous fun t => tmul (H t d) a :=
        (continuous_tmul Y'.alg.carrier A.alg.carrier).comp
          ((hH.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
      exact h.congr fun t => (coefficientHom_tmul A (f t) d a).symm
  have hc (x : Product X' A) : Continuous fun t => (coefficientHom A (f t)).toHom x := by
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hu'⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1
      (denseRange_tens (D := X'.alg.carrier) (A := A.alg.carrier) x) ε hε
    refine ⟨fun t => (coefficientHom A (f t)).toHom (tens _ _ y), hcont y,
      fun t => hu' (lt_of_le_of_lt ?_ hy)⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_eq_of_le (congrArg norm (map_sub (coefficientHom A (f t)).toHom x _).symm) ?_
    exact RealCStar.norm_map_le (𝕜 := ℝ) (isCStar _ _) (coefficientHom A (f t)).toHom _
  let Φ (x : Product X' A) : C(I, Product Y' A) :=
    ⟨fun t => (coefficientHom A (f t)).toHom x, hc x⟩
  let Ψ : EquivHom (object X' A) (object Y' A).path :=
    { toHom :=
        { toFun := Φ
          map_smul' := fun r x => ContinuousMap.ext fun t =>
            map_smul (coefficientHom A (f t)).toHom r x
          map_zero' := ContinuousMap.ext fun t => map_zero (coefficientHom A (f t)).toHom
          map_add' := fun x y => ContinuousMap.ext fun t =>
            map_add (coefficientHom A (f t)).toHom x y
          map_mul' := fun x y => ContinuousMap.ext fun t =>
            map_mul (coefficientHom A (f t)).toHom x y
          map_star' := fun x => ContinuousMap.ext fun t =>
            map_star (coefficientHom A (f t)).toHom x }
      equivariant := fun g x => ContinuousMap.ext fun t =>
        (coefficientHom A (f t)).equivariant g x }
  exact ofHom_eq_of_homotopic Ψ (fun _ => rfl) (fun _ => rfl)

theorem functor_splitExact : Criterion.SplitExact (functor A) := by
  intro J E Q i p s hi hex hs
  let J' : Obj.{u} ℝ PUnit.{1} := J
  let E' : Obj.{u} ℝ PUnit.{1} := E
  let Q' : Obj.{u} ℝ PUnit.{1} := Q
  let i' : EquivHom J' E' := i
  let p' : EquivHom E' Q' := p
  let s' : EquivHom Q' E' := s
  have hI (e : E'.alg.carrier) (j : J'.alg.carrier) : ∃ k, i'.toHom k = e * i'.toHom j := by
    refine (hex _).1 ?_
    change p'.toHom (e * i'.toHom j) = 0
    rw [map_mul, show p'.toHom (i'.toHom j) = 0 from (hex _).2 ⟨j, rfl⟩, mul_zero]
  let I₁ : Product J' A →⋆ₙₐ[ℝ] Product E' A := (coefficientHom A i').toHom
  let P₁ : Product E' A →⋆ₙₐ[ℝ] Product Q' A := (coefficientHom A p').toHom
  let S₁ : Product Q' A →⋆ₙₐ[ℝ] Product E' A := (coefficientHom A s').toHom
  have hI₁ (j : J'.alg.carrier) (a : A.alg.carrier) : I₁ (tmul j a) = tmul (i'.toHom j) a :=
    coefficientHom_tmul A i' j a
  have hP₁ (e : E'.alg.carrier) (a : A.alg.carrier) : P₁ (tmul e a) = tmul (p'.toHom e) a :=
    coefficientHom_tmul A p' e a
  have hS₁ (q : Q'.alg.carrier) (a : A.alg.carrier) : S₁ (tmul q a) = tmul (s'.toHom q) a :=
    coefficientHom_tmul A s' q a
  have hiso (x : Product J' A) : ‖I₁ x‖ = ‖x‖ :=
    le_antisymm (RealCStar.norm_map_le (𝕜 := ℝ) (isCStar _ _) I₁ x)
      (norm_le_norm_map_ideal i'.toHom hi hI x)
  have hisom : Isometry I₁ := AddMonoidHomClass.isometry_of_norm I₁ hiso
  have hPc : Continuous P₁ := continuous_map _ _
  have hSc : Continuous S₁ := continuous_map _ _
  have hIc : Continuous I₁ := continuous_map _ _
  have hsec (y : Product Q' A) : P₁ (S₁ y) = y :=
    DFunLike.congr_fun (hom_ext (D := Q'.alg.carrier) (A := A.alg.carrier)
      (f := P₁.comp S₁) (g := NonUnitalStarAlgHom.id ℝ _) (hPc.comp hSc) continuous_id
      fun d a => by
        change P₁ (S₁ (tmul d a)) = tmul d a
        rw [hS₁, hP₁, show p'.toHom (s'.toHom d) = d from hs d]) y
  have hker (x : Product E' A) : P₁ x = 0 ↔ ∃ a, I₁ a = x := by
    constructor
    · intro hx
      have hr : IsClosed (Set.range I₁) := hisom.isClosedEmbedding.isClosed_range
      have h (z : Product E' A) : z - S₁ (P₁ z) ∈ Set.range I₁ := by
        have hc : Continuous fun z => z - S₁ (P₁ z) := continuous_id.sub (hSc.comp hPc)
        refine (denseRange_tens (D := E'.alg.carrier) (A := A.alg.carrier)).induction_on z
          (hr.preimage hc) fun t => ?_
        induction t with
        | add x y hx hy =>
          obtain ⟨a, ha⟩ := hx
          obtain ⟨b, hb⟩ := hy
          refine ⟨a + b, ?_⟩
          rw [map_add, ha, hb, map_add, map_add, map_add]
          abel
        | tmul e a =>
          obtain ⟨j, hj⟩ := (hex (e - s'.toHom (p'.toHom e))).1 (by
            change p'.toHom (e - s'.toHom (p'.toHom e)) = 0
            rw [map_sub, show p'.toHom (s'.toHom (p'.toHom e)) = p'.toHom e from hs _, sub_self])
          refine ⟨tmul j a, ?_⟩
          rw [tens_tmul, hP₁, hS₁, hI₁, show i'.toHom j = e - s'.toHom (p'.toHom e) from hj]
          change tens E'.alg.carrier A.alg.carrier ((e - s'.toHom (p'.toHom e)) ⊗ₜ a) =
            tens _ _ (e ⊗ₜ a) - tens _ _ (s'.toHom (p'.toHom e) ⊗ₜ a)
          rw [TensorProduct.sub_tmul, map_sub]
      obtain ⟨a, ha⟩ := h x
      exact ⟨a, by rw [ha, hx, map_zero, sub_zero]⟩
    · rintro ⟨a, rfl⟩
      exact DFunLike.congr_fun (hom_ext (D := J'.alg.carrier) (A := A.alg.carrier)
        (f := P₁.comp I₁) (g := 0) (hPc.comp hIc) continuous_const fun j b => by
          change P₁ (I₁ (tmul j b)) = 0
          rw [hI₁, hP₁, show p'.toHom (i'.toHom j) = 0 from (hex _).2 ⟨j, rfl⟩]
          change tens Q'.alg.carrier A.alg.carrier (0 ⊗ₜ b) = 0
          rw [TensorProduct.zero_tmul, map_zero]) a
  exact Factorization.splitExact (coefficientHom A i') (coefficientHom A p') (coefficientHom A s')
    hisom.injective hker hsec

end Bost.KK.RealTensor
