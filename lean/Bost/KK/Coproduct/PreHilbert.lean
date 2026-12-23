module

public import Bost.KK.Fiber.PreHilbert
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic RealCStar Statement Bost.KK.Fiber

universe u v w w'


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] {ι : Type} (E : ι → HilbertModule.{0,u,w} 𝕜 B)

abbrev FiniteVectors := Π₀ i, (E i).V

def pair (x : FiniteVectors E) : FiniteVectors E →ₗ[𝕜] B :=
  DFinsupp.lsum 𝕜 fun i => (E i).innerLinear (x i)

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem pair_sum (x y : FiniteVectors E) (s : Finset ι) (hs : y.support ⊆ s) :
    pair E x y = ∑ i ∈ s, (E i).inner (x i) (y i) := by
  rw [pair, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
  change ∑ i ∈ y.support, (E i).inner (x i) (y i) = _
  refine Finset.sum_subset hs ?_
  intro i _ hi
  rw [DFinsupp.notMem_support_iff.mp hi, HilbertModule.inner_zero_right]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem pair_star (x y : FiniteVectors E) : star (pair E x y) = pair E y x := by
  rw [pair_sum E x y (x.support ∪ y.support) Finset.subset_union_right,
    pair_sum E y x (x.support ∪ y.support) Finset.subset_union_left, star_sum]
  exact Finset.sum_congr rfl fun i _ => (E i).inner_star _ _

theorem sum_pos (h : IsCStar 𝕜 B) (s : Finset ι) (f : ι → B) (hf : ∀ i, IsPos (f i)) :
    IsPos (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact IsPos.add h (hf i) ih

theorem pair_pos (h : IsCStar 𝕜 B) (x : FiniteVectors E) : IsPos (pair E x x) := by
  rw [pair_sum E x x x.support (Finset.Subset.refl _)]
  exact sum_pos h _ _ fun i => (E i).inner_positive _

def right : B →ₗ[𝕜] FiniteVectors E →ₗ[𝕜] FiniteVectors E where
  toFun b := DFinsupp.mapRange.linearMap fun i => ((E i).right b).toLinearMap
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro i
    change (E i).right (a+b) (x i) = (E i).right a (x i) + (E i).right b (x i)
    rw [map_add, add_apply]
  map_smul' r b := by
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro i
    change (E i).right (r • b) (x i) = r • (E i).right b (x i)
    rw [map_smul, smul_apply]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem right_apply (b : B) (x : FiniteVectors E) (i : ι) :
    right E b x i = (E i).right b (x i) := rfl

abbrev pre (h : IsCStar 𝕜 B) : PreHilbert.{w} 𝕜 B where
  X := FiniteVectors E
  pair := pair E
  pair_star := pair_star E
  pair_nonneg := pair_pos E h
  right := right E
  right_mul a b x := by
    ext i
    exact (E i).right_mul a b (x i)
  pair_right x y b := by
    let s := y.support ∪ (right E b y).support
    rw [pair_sum E x (right E b y) s Finset.subset_union_right,
      pair_sum E x y s Finset.subset_union_left, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (E i).inner_right _ _ _

end Bost.KK.Coproduct
