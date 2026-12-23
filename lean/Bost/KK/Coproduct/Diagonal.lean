module

public import Bost.KK.Coproduct.Inclusion

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic RealCStar Statement Fiber

universe u v w w'


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] {ι : Type} (E : ι → HilbertModule.{0,u,w} 𝕜 B)

variable [Fact (IsCStar 𝕜 B)]

local notation "P" => pre E (Fact.out : IsCStar 𝕜 B)
local notation "H" => moduleSum E

variable (T : ∀ i, (E i).V →L[𝕜] (E i).V) (K : ℝ) (hK : 0 ≤ K)
  (h : ∀ x, ‖pair E (diagonalLinear E T x) (diagonalLinear E T x)‖ ≤ K^2 * ‖pair E x x‖)

def extend : (H).V →L[𝕜] (H).V :=
  (P).extend P (diagonalLinear E T) K hK h

theorem extend_inj (i : ι) (x : (E i).V) :
    extend E T K hK h (inj E i x) = inj E i (T i x) := by
  rw [extend, inj_apply, inj_apply, (P).extend_embed]
  apply congrArg (P).embed
  apply DFinsupp.ext
  intro j
  rw [diagonal_apply]
  by_cases e : j = i
  · subst j
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne e, DFinsupp.single_eq_of_ne e, map_zero]

theorem ext_inner {f g : (H).V →L[𝕜] (H).V}
    (h : ∀ i j x y, (H).inner (f (inj E i x)) (inj E j y) =
      (H).inner (inj E i x) (g (inj E j y))) : (H).IsAdjoint f g := by
  intro x y
  have hc := (P).continuous_inner
  refine induction E (Q := fun v => (H).inner (f v) y = (H).inner v (g y))
    (isClosed_eq (hc.comp (f.continuous.prodMk continuous_const))
      (hc.comp (continuous_id.prodMk continuous_const))) (by simp)
    (fun u v hu hv => by rw [map_add, HilbertModule.inner_add_left,
      HilbertModule.inner_add_left, hu, hv]) ?_ x
  intro i a
  refine induction E (Q := fun v => (H).inner (f (inj E i a)) v = (H).inner (inj E i a) (g v))
    (isClosed_eq (hc.comp (continuous_const.prodMk continuous_id))
      (hc.comp (continuous_const.prodMk g.continuous))) (by simp)
    (fun u v hu hv => by rw [map_add, HilbertModule.inner_add, HilbertModule.inner_add,
      hu, hv]) (fun j b => h i j a b) y

section Operators

variable (L : ∀ i, (E i).adjointable) (hL : ∀ i, ‖L i‖ ≤ K)

def operator : (H).V →L[𝕜] (H).V :=
  extend E (fun i => (L i).val) K hK
    (diagonal_bound E _ K fun i => adjointable_bound (E i) _ K (hL i))

theorem operator_inj (i : ι) (x : (E i).V) :
    operator E K hK L hL (inj E i x) = inj E i ((L i).val x) :=
  extend_inj E _ _ _ _ i x

theorem operator_norm : ‖operator E K hK L hL‖ ≤ K :=
  (P).norm_extend_le P _ _ hK _

theorem operator_adjoint :
    (H).IsAdjoint (operator E K hK L hL)
      (operator E K hK (fun i => star (L i)) (fun i => by rw [norm_star]; exact hL i)) := by
  apply ext_inner E
  intro i j x y
  rw [operator_inj, operator_inj]
  by_cases e : i = j
  · subst j
    rw [inj_inner, inj_inner]
    exact (E i).isAdjoint_star (L i) x y
  · rw [inj_inner_ne E e, inj_inner_ne E e]

def diagonal : (H).adjointable :=
  ⟨operator E K hK L hL, _, operator_adjoint E K hK L hL⟩

theorem diagonal_inj (i : ι) (x : (E i).V) :
    (diagonal E K hK L hL).val (inj E i x) = inj E i ((L i).val x) :=
  operator_inj E K hK L hL i x

end Operators

end Bost.KK.Coproduct
