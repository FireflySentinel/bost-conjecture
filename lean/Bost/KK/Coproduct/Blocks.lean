module

public import Bost.KK.Coproduct.Projection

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

open ContinuousLinearMap

def block (i : ι) : ((E i).V →L[𝕜] (E i).V) →L[𝕜] ((H).V →L[𝕜] (H).V) :=
  (compL 𝕜 (H).V (E i).V (H).V (inj E i)).comp
    ((compL 𝕜 (H).V (E i).V (E i).V).flip (proj E i))

theorem block_apply (i : ι) (T : (E i).V →L[𝕜] (E i).V) (x : (H).V) :
    block E i T x = inj E i (T (proj E i x)) := rfl

theorem block_compact (i : ι) (T : (E i).V →L[𝕜] (E i).V) (hT : T ∈ (E i).compactOperators) :
    block E i T ∈ (H).compactOperators := by
  refine (E i).mapsTo_compact H (block E i) ?_ hT
  intro x y
  have hb : block E i ((E i).rankOne x y) = (H).rankOne (inj E i x) (inj E i y) := by
    apply ContinuousLinearMap.ext
    intro z
    rw [block_apply, HilbertModule.rankOne_apply, HilbertModule.rankOne_apply, inner_inj, right_inj]
  rw [hb]
  exact (H).rankOne_mem_compact _ _

theorem finite_blocks (T : (H).V →L[𝕜] (H).V) (L : ∀ i, (E i).V →L[𝕜] (E i).V)
    (h : ∀ i x, T (inj E i x) = inj E i (L i x))
    (s : Finset ι) (hs : ∀ i, i ∉ s → L i = 0) : T = ∑ i ∈ s, block E i (L i) := by
  apply ext E
  intro i x
  rw [h, sum_apply]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi, block_apply, proj_inj]
    intro j _ hj
    rw [block_apply, proj_inj_ne E hj, map_zero, map_zero]
  · rw [hs i hi, zero_apply, map_zero]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    rw [block_apply, proj_inj_ne E (show j ≠ i from fun e => hi (e ▸ hj)), map_zero, map_zero]

theorem finite_compact (T : (H).V →L[𝕜] (H).V) (L : ∀ i, (E i).V →L[𝕜] (E i).V)
    (h : ∀ i x, T (inj E i x) = inj E i (L i x))
    (s : Finset ι) (hs : ∀ i, i ∉ s → L i = 0) (hc : ∀ i, L i ∈ (E i).compactOperators) :
    T ∈ (H).compactOperators := by
  rw [finite_blocks E T L h s hs]
  exact (H).compactOperators.sum_mem fun i _ => block_compact E i _ (hc i)

end Bost.KK.Coproduct
