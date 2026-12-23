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

theorem inner_inj_embed (i : ι) (x : (E i).V) (y : FiniteVectors E) :
    (H).inner (inj E i x) ((P).embed y) = (E i).inner x (y i) := by
  rw [← HilbertModule.inner_star, inj_apply, (P).inner_embed]
  change star (pair E y (DFinsupp.single i x)) = _
  rw [pair, DFinsupp.lsum_single]
  exact (E i).inner_star (y i) x

theorem component_bound (i : ι) (y : FiniteVectors E) :
    ‖y i‖ ≤ 1 * ‖(P).embed y‖ := by
  have h := (H).inner_bound (inj E i (y i)) ((P).embed y)
  rw [inner_inj_embed, (E i).inner_norm, inj_norm, pow_two] at h
  rw [one_mul]
  rcases (norm_nonneg (y i)).eq_or_lt with he | he
  · rw [← he]; exact norm_nonneg _
  exact le_of_mul_le_mul_left h he

def proj (i : ι) : (H).V →L[𝕜] (E i).V :=
  (DFinsupp.lapply (M := fun j => (E j).V) (R := 𝕜) i).extendOfNorm (P).embed

theorem proj_embed (i : ι) (y : FiniteVectors E) : proj E i ((P).embed y) = y i :=
  LinearMap.extendOfNorm_eq (f := DFinsupp.lapply (M := fun j => (E j).V) (R := 𝕜) i)
    (P).denseRange_embed ⟨1, component_bound E i⟩ y

theorem proj_inj (i : ι) (x : (E i).V) : proj E i (inj E i x) = x := by
  rw [inj_apply, proj_embed, DFinsupp.single_eq_same]

theorem proj_inj_ne {i j : ι} (h : i ≠ j) (y : (E j).V) : proj E i (inj E j y) = 0 := by
  rw [inj_apply, proj_embed, DFinsupp.single_eq_of_ne h]

theorem inner_inj (i : ι) (x : (E i).V) (y : (H).V) :
    (H).inner (inj E i x) y = (E i).inner x (proj E i y) := by
  refine induction E (Q := fun z => (H).inner (inj E i x) z = (E i).inner x (proj E i z))
    (isClosed_eq ((P).continuous_inner.comp (continuous_const.prodMk continuous_id))
      ((((E i).innerLinear x).mkContinuous ‖x‖ ((E i).inner_bound x)).continuous.comp
        (proj E i).continuous)) (by simp) ?_ ?_ y
  · intro a b ha hb
    rw [map_add, HilbertModule.inner_add, HilbertModule.inner_add, ha, hb]
  · intro j z
    by_cases h : i = j
    · subst j
      rw [inj_inner, proj_inj]
    · rw [inj_inner_ne E h, proj_inj_ne E h, HilbertModule.inner_zero_right]

end Bost.KK.Coproduct
