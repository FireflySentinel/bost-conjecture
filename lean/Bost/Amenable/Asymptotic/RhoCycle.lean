module

public import Bost.Amenable.Asymptotic.RhoModule
public import Bost.Amenable.Asymptotic.Cycle
public import Bost.KK.External.TensorObject

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Scalar

variable {B : Obj.{u} ℂ G} (E : HilbertObj B)

def scalarRepresentation :
    (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable where
  toFun a := (Obj.unitDown (G := G) a : ℂ) • (1 : E.module.hilbert.adjointable)
  map_smul' r a := by
    change (r * Obj.unitDown (G := G) a) • (1 : E.module.hilbert.adjointable) = _
    rw [mul_smul]
    rfl
  map_zero' := by
    rw [map_zero, zero_smul]
  map_add' a b := by
    rw [map_add, add_smul]
  map_mul' a b := by
    rw [map_mul, smul_mul_smul_comm, one_mul]
  map_star' a := by
    rw [map_star, star_smul, star_one]

theorem scalarRepresentation_apply (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
    (T : E.module.hilbert.adjointable) :
    scalarRepresentation E a * T = (Obj.unitDown (G := G) a : ℂ) • T := by
  change ((Obj.unitDown (G := G) a : ℂ) • 1) * T = _
  rw [smul_mul_assoc, one_mul]

theorem scalarRepresentation_commute (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
    (T : E.module.hilbert.adjointable) :
    scalarRepresentation E a * T - T * scalarRepresentation E a = 0 := by
  rw [scalarRepresentation_apply]
  change _ - T * ((Obj.unitDown (G := G) a : ℂ) • 1) = 0
  rw [mul_smul_comm, mul_one, sub_self]

theorem scalarRepresentation_equivariant (g : G)
    (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    E.module.translate g (scalarRepresentation E a) =
      scalarRepresentation E ((Obj.unit (G := G) : Obj.{u} ℂ G).alg.action g a) := by
  change multiplierAction E.module g ((Obj.unitDown (G := G) a : ℂ) • 1) = _
  rw [(multiplierAction E.module).smul_toMonoidHom, map_one]
  rfl

end Scalar

section StarHomIdentities

variable {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]
  (φ : R →⋆ₐ[ℂ] S) (v w : R)

theorem starHom_isometryDefect : star (φ v) * φ v - 1 = φ (star v * v - 1) := by
  rw [map_sub, map_mul, map_star, map_one]

theorem starHom_coisometryDefect : φ v * star (φ v) - 1 = φ (v * star v - 1) := by
  rw [map_sub, map_mul, map_star, map_one]

theorem starHom_adjointDefect : star (φ v) - φ v = φ (star v - v) := by
  rw [map_sub, map_star]

theorem starHom_squareDefect : φ v * φ v - φ v = φ (v * v - v) := by
  rw [map_sub, map_mul]

theorem starHom_difference {x : S} (h : x = φ w) : x - φ v = φ (w - v) :=
  (congrArg (fun y => y - φ v) h).trans (map_sub φ w v).symm

end StarHomIdentities

section Generic

variable {A B : Obj.{u} ℂ G} {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] (T : HilbertObj B)
  (ρ : A.alg.carrier →⋆ₙₐ[ℂ] T.module.hilbert.adjointable)
  (hρ : ∀ (g : G) (a : A.alg.carrier), T.module.translate g (ρ a) = ρ (A.alg.action g a))
  (φ : R →⋆ₐ[ℂ] T.module.hilbert.adjointable) (V : R) (τ : G → R)
  (hτ : ∀ g, T.module.translate g (φ V) = φ (τ g)) (hcont : Continuous fun g => φ (τ g))
  (hcomm : ∀ a, ρ a * φ V - φ V * ρ a = 0)
  (htr : ∀ g a, (ρ a * φ (τ g - V)).val ∈ T.module.hilbert.compactOperators)

def EvenCycle.ofStarHom
    (h₁ : ∀ a, (ρ a * φ (star V * V - 1)).val ∈ T.module.hilbert.compactOperators)
    (h₂ : ∀ a, (ρ a * φ (V * star V - 1)).val ∈ T.module.hilbert.compactOperators) :
    EvenCycle A B where
  target := T
  representation := ρ
  representation_equivariant := hρ
  operator := φ V
  compact_isometry a :=
    (congrArg (fun S => (ρ a * S).val ∈ T.module.hilbert.compactOperators)
      (starHom_isometryDefect φ V)).mpr (h₁ a)
  compact_coisometry a :=
    (congrArg (fun S => (ρ a * S).val ∈ T.module.hilbert.compactOperators)
      (starHom_coisometryDefect φ V)).mpr (h₂ a)
  compact_translate g a :=
    (congrArg (fun S => (ρ a * S).val ∈ T.module.hilbert.compactOperators)
      (starHom_difference φ V (τ g) (hτ g))).mpr (htr g a)
  compact_commutator a :=
    (congrArg (fun S => S.val ∈ T.module.hilbert.compactOperators) (hcomm a)).mpr
      (Submodule.zero_mem _)
  continuous_translate a :=
    ((continuous_const (y := ρ a)).mul (hcont.sub (continuous_const (y := φ V)))).congr fun g =>
      congrArg (fun S => ρ a * (S - φ V)) (hτ g).symm

def OddCycle.ofStarHom
    (h₁ : ∀ a, (ρ a * φ (star V - V)).val ∈ T.module.hilbert.compactOperators)
    (h₂ : ∀ a, (ρ a * φ (V * V - V)).val ∈ T.module.hilbert.compactOperators) :
    OddCycle A B where
  target := T
  representation := ρ
  representation_equivariant := hρ
  operator := φ V
  compact_adjoint a :=
    (congrArg (fun S => (ρ a * S).val ∈ T.module.hilbert.compactOperators)
      (starHom_adjointDefect φ V)).mpr (h₁ a)
  compact_square a :=
    (congrArg (fun S => (ρ a * S).val ∈ T.module.hilbert.compactOperators)
      (starHom_squareDefect φ V)).mpr (h₂ a)
  compact_translate g a :=
    (congrArg (fun S => (ρ a * S).val ∈ T.module.hilbert.compactOperators)
      (starHom_difference φ V (τ g) (hτ g))).mpr (htr g a)
  compact_commutator a :=
    (congrArg (fun S => S.val ∈ T.module.hilbert.compactOperators) (hcomm a)).mpr
      (Submodule.zero_mem _)
  continuous_translate a :=
    ((continuous_const (y := ρ a)).mul (hcont.sub (continuous_const (y := φ V)))).congr fun g =>
      congrArg (fun S => ρ a * (S - φ V)) (hτ g).symm

end Generic

section Cycles

variable {B : Obj.{u} ℂ G} (E : HilbertObj B) (V : openCube 1 →ᵇ E.module.hilbert.adjointable)

local notation "M" => E.module.hilbert

theorem fieldHom_scalar_mem (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
    (d : openCube 1 →ᵇ (M).adjointable) (hc : ∀ x, (d x).val ∈ (M).compactOperators)
    (h0 : Tendsto d (cocompact (openCube 1)) (𝓝 0)) :
    (scalarRepresentation E.suspension a * fieldHom E d).val ∈
      E.suspension.module.hilbert.compactOperators := by
  rw [scalarRepresentation_apply]
  exact E.suspension.module.hilbert.compactOperators.smul_mem _ (fieldHom_mem E d hc h0)

structure UnitaryFamily : Prop where
  isometry_mem (x : openCube 1) : (star (V x) * V x - 1).val ∈ (M).compactOperators
  isometry_zero : Tendsto (fun x => star (V x) * V x - 1) (cocompact (openCube 1)) (𝓝 0)
  coisometry_mem (x : openCube 1) : (V x * star (V x) - 1).val ∈ (M).compactOperators
  coisometry_zero : Tendsto (fun x => V x * star (V x) - 1) (cocompact (openCube 1)) (𝓝 0)
  translate_mem (g : G) (x : openCube 1) : (E.module.translate g (V x) - V x).val ∈ (M).compactOperators
  translate_zero (g : G) :
    Tendsto (fun x => E.module.translate g (V x) - V x) (cocompact (openCube 1)) (𝓝 0)
  translate_continuous : Continuous fun g : G => translateFamily E g V

structure ProjectionFamily : Prop where
  adjoint_mem (x : openCube 1) : (star (V x) - V x).val ∈ (M).compactOperators
  adjoint_zero : Tendsto (fun x => star (V x) - V x) (cocompact (openCube 1)) (𝓝 0)
  square_mem (x : openCube 1) : (V x * V x - V x).val ∈ (M).compactOperators
  square_zero : Tendsto (fun x => V x * V x - V x) (cocompact (openCube 1)) (𝓝 0)
  translate_mem (g : G) (x : openCube 1) : (E.module.translate g (V x) - V x).val ∈ (M).compactOperators
  translate_zero (g : G) :
    Tendsto (fun x => E.module.translate g (V x) - V x) (cocompact (openCube 1)) (𝓝 0)
  translate_continuous : Continuous fun g : G => translateFamily E g V

def UnitaryFamily.cycle (h : UnitaryFamily E V) : EvenCycle (Obj.unit (G := G)) B.susp :=
  EvenCycle.ofStarHom E.suspension (scalarRepresentation E.suspension)
    (scalarRepresentation_equivariant E.suspension) (fieldHom E) V (fun g => translateFamily E g V)
    (fun g => translate_fieldHom E g V) ((continuous_fieldHom E).comp h.translate_continuous)
    (fun a => scalarRepresentation_commute E.suspension a (fieldHom E V))
    (fun g a => fieldHom_scalar_mem E a (translateFamily E g V - V) (h.translate_mem g)
      (h.translate_zero g))
    (fun a => fieldHom_scalar_mem E a _ h.isometry_mem h.isometry_zero)
    (fun a => fieldHom_scalar_mem E a _ h.coisometry_mem h.coisometry_zero)

def ProjectionFamily.cycle (h : ProjectionFamily E V) : OddCycle (Obj.unit (G := G)) B.susp :=
  OddCycle.ofStarHom E.suspension (scalarRepresentation E.suspension)
    (scalarRepresentation_equivariant E.suspension) (fieldHom E) V (fun g => translateFamily E g V)
    (fun g => translate_fieldHom E g V) ((continuous_fieldHom E).comp h.translate_continuous)
    (fun a => scalarRepresentation_commute E.suspension a (fieldHom E V))
    (fun g a => fieldHom_scalar_mem E a (translateFamily E g V - V) (h.translate_mem g)
      (h.translate_zero g))
    (fun a => fieldHom_scalar_mem E a _ h.adjoint_mem h.adjoint_zero)
    (fun a => fieldHom_scalar_mem E a _ h.square_mem h.square_zero)

end Cycles

end Bost.Asymptotic
