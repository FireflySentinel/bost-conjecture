module

public import Bost.KK.Coproduct.Bound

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

theorem norm_embed_single (i : ι) (x : (E i).V) :
    ‖(P).embed (DFinsupp.single i x)‖ = ‖x‖ := by
  have h := (P).norm_embed_sq (DFinsupp.single i x)
  change ‖_‖ ^ 2 = ‖pair E (DFinsupp.single i x) (DFinsupp.single i x)‖ at h
  rw [pair, DFinsupp.lsum_single, DFinsupp.single_eq_same] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.trans ((E i).inner_norm x))

def inj (i : ι) : (E i).V →L[𝕜] (H).V :=
  ((P).embed.comp (DFinsupp.lsingle (M := fun j => (E j).V) (R := 𝕜) i : (E i).V →ₗ[𝕜] FiniteVectors E)).mkContinuous 1
    fun x => by rw [one_mul]; exact (norm_embed_single E i x).le

theorem inj_apply (i : ι) (x : (E i).V) : inj E i x = (P).embed (DFinsupp.single i x) := rfl

theorem inj_norm (i : ι) (x : (E i).V) : ‖inj E i x‖ = ‖x‖ := norm_embed_single E i x

theorem inj_inner (i : ι) (x y : (E i).V) :
    (H).inner (inj E i x) (inj E i y) = (E i).inner x y := by
  rw [inj_apply, inj_apply, (P).inner_embed]
  change pair E _ _ = _
  rw [pair, DFinsupp.lsum_single, DFinsupp.single_eq_same]
  rfl

theorem inj_inner_ne {i j : ι} (h : i ≠ j) (x : (E i).V) (y : (E j).V) :
    (H).inner (inj E i x) (inj E j y) = 0 := by
  rw [inj_apply, inj_apply, (P).inner_embed]
  change pair E _ _ = _
  rw [pair, DFinsupp.lsum_single, DFinsupp.single_eq_of_ne h.symm]
  exact (E j).inner_zero_left y

theorem right_inj (i : ι) (x : (E i).V) (b : B) :
    (H).right b (inj E i x) = inj E i ((E i).right b x) := by
  rw [inj_apply, inj_apply, (P).right_embed]
  apply congrArg (P).embed
  change right E b _ = _
  apply DFinsupp.ext
  intro j
  rw [right_apply]
  by_cases e : j = i
  · subst j
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne e, DFinsupp.single_eq_of_ne e, map_zero]

theorem induction {Q : (H).V → Prop} (hc : IsClosed {z | Q z}) (hz : Q 0)
    (ha : ∀ x y, Q x → Q y → Q (x+y)) (hi : ∀ i x, Q (inj E i x)) : ∀ x, Q x := by
  apply isClosed_property (P).denseRange_embed hc
  intro x
  change FiniteVectors E at x
  refine DFinsupp.induction (p := fun v => Q ((P).embed v)) x ?_ ?_
  · rw [map_zero]
    exact hz
  · intro i a y _ _ hy
    rw [map_add]
    exact ha _ _ (hi i a) hy

theorem ext {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {f g : (H).V →L[𝕜] W} (h : ∀ i x, f (inj E i x) = g (inj E i x)) : f = g := by
  apply ContinuousLinearMap.ext
  exact induction E (Q := fun x => f x = g x) (isClosed_eq f.continuous g.continuous)
    (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy]) h

end Bost.KK.Coproduct
