module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Bost.Analytic

universe u v w

structure HilbertModule (𝕜 : Type u) (B : Type v) [RCLike 𝕜]
    [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] where
  V : Type w
  [normedGroup : NormedAddCommGroup V]
  [normedSpace : NormedSpace 𝕜 V]
  [complete : CompleteSpace V]
  right : B →L[𝕜] (V →L[𝕜] V)
  right_mul (b c : B) (x : V) : right (b * c) x = right c (right b x)
  right_bound (b : B) (x : V) : ‖right b x‖ ≤ ‖b‖ * ‖x‖
  inner : V → V → B
  inner_add (x y z : V) : inner x (y + z) = inner x y + inner x z
  inner_smul (r : 𝕜) (x y : V) : inner x (r • y) = r • inner x y
  inner_right (x y : V) (b : B) : inner x (right b y) = inner x y * b
  inner_star (x y : V) : star (inner x y) = inner y x
  inner_positive (x : V) : ∃ b : B, inner x x = star b * b
  inner_norm (x : V) : ‖inner x x‖ = ‖x‖ ^ 2
  inner_bound (x y : V) : ‖inner x y‖ ≤ ‖x‖ * ‖y‖

attribute [instance] HilbertModule.normedGroup HilbertModule.normedSpace HilbertModule.complete

namespace HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] (M : HilbertModule 𝕜 B)

def innerLinear (x : M.V) : M.V →ₗ[𝕜] B where
  toFun := M.inner x
  map_add' := M.inner_add x
  map_smul' r y := M.inner_smul r x y

def IsAdjoint (T S : M.V →L[𝕜] M.V) : Prop := ∀ x y, M.inner (T x) y = M.inner x (S y)

def adjointable [StarModule 𝕜 B] : Subalgebra 𝕜 (M.V →L[𝕜] M.V) where
  carrier := {T | ∃ S, M.IsAdjoint T S}
  mul_mem' := by
    rintro T T' ⟨S, h⟩ ⟨S', k⟩
    exact ⟨S' * S, fun x y => (h (T' x) y).trans (k x (S y))⟩
  add_mem' := by
    rintro T T' ⟨S, h⟩ ⟨S', k⟩
    refine ⟨S + S', fun x y => ?_⟩
    change M.inner (T x + T' x) y = M.inner x (S y + S' y)
    rw [← M.inner_star, M.inner_add, star_add, M.inner_star, M.inner_star, h, k, M.inner_add]
  zero_mem' := ⟨0, fun x y => by
    change M.inner 0 y = M.inner x 0
    rw [← M.inner_star]
    change star (M.innerLinear y 0) = M.innerLinear x 0
    rw [map_zero, map_zero, star_zero]⟩
  one_mem' := ⟨1, fun _ _ => rfl⟩
  algebraMap_mem' r := ⟨algebraMap 𝕜 (M.V →L[𝕜] M.V) (star r), fun x y => by
    change M.inner (r • x) y = M.inner x (star r • y)
    rw [← M.inner_star, M.inner_smul, star_smul, M.inner_star, M.inner_smul]⟩

variable [StarModule 𝕜 B]

instance adjointableRing : Ring M.adjointable := (M.adjointable).toRing

instance adjointableNormedRing : NormedRing M.adjointable := (M.adjointable).normedRing

instance adjointableNormedAddCommGroup : NormedAddCommGroup M.adjointable :=
  (M.adjointable.toSubmodule).normedAddCommGroup

instance adjointableAlgebra : Algebra 𝕜 M.adjointable := (M.adjointable).algebra

instance adjointableModule : Module 𝕜 M.adjointable := Algebra.toModule

instance adjointableNormedAlgebra : NormedAlgebra 𝕜 M.adjointable :=
  (M.adjointable).toNormedAlgebra

instance adjointableNormedSpace : NormedSpace 𝕜 M.adjointable :=
  Submodule.normedSpace M.adjointable.toSubmodule

def adjointVal (T : M.adjointable) : M.V →L[𝕜] M.V := T.property.choose

def adjointUnique (T : M.adjointable) :
    {S : M.V →L[𝕜] M.V // M.IsAdjoint S T.val ∧ ∀ R, M.IsAdjoint T.val R → S = R} := by
  have adj : M.IsAdjoint T.val (M.adjointVal T) := T.property.choose_spec
  refine ⟨M.adjointVal T, ?_, ?_⟩
  · intro x y
    simpa only [M.inner_star] using congrArg star (adj y x).symm
  · intro R h
    ext y
    have hzero : M.inner (M.adjointVal T y - R y) (M.adjointVal T y - R y) = 0 := by
      change M.innerLinear (M.adjointVal T y - R y) (M.adjointVal T y - R y) = 0
      rw [map_sub, sub_eq_zero]
      exact (adj _ y).symm.trans (h _ y)
    have hs : ‖M.adjointVal T y - R y‖ ^ 2 = 0 := by rw [← M.inner_norm, hzero, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))

instance : StarRing M.adjointable where
  star T := ⟨M.adjointVal T, T.val, by exact (M.adjointUnique T).property.1⟩
  star_involutive T := Subtype.ext (by
    exact (M.adjointUnique ⟨M.adjointVal T, T.val, (M.adjointUnique T).property.1⟩).property.2
      T.val (M.adjointUnique T).property.1)
  star_mul T S := Subtype.ext (by
    exact (M.adjointUnique (T * S)).property.2 (M.adjointVal S * M.adjointVal T) fun x y =>
      (T.property.choose_spec (S.val x) y).trans (S.property.choose_spec x (M.adjointVal T y)))
  star_add T S := Subtype.ext (by
    refine (M.adjointUnique (T + S)).property.2 (M.adjointVal T + M.adjointVal S) fun x y => ?_
    have adjT : M.IsAdjoint T.val (M.adjointVal T) := T.property.choose_spec
    have adjS : M.IsAdjoint S.val (M.adjointVal S) := S.property.choose_spec
    change M.inner (T.val x + S.val x) y = M.inner x (M.adjointVal T y + M.adjointVal S y)
    rw [← M.inner_star, M.inner_add, star_add, M.inner_star, M.inner_star, adjT, adjS, M.inner_add])

end HilbertModule

end Bost.Analytic
