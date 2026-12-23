module

public import Bost.KK.Coproduct.Inclusion
public import Bost.Analytic.KasparovCycle

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic RealCStar Statement _root_.Bost.KK.Fiber

universe u v w w'


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] {ι : Type} (E : ι → HilbertModule.{0,u,w} 𝕜 B)

variable [Fact (IsCStar 𝕜 B)]

local notation "P" => pre E (Fact.out : IsCStar 𝕜 B)
local notation "H" => moduleSum E

theorem countablyGenerated [Countable ι] (h : ∀ i, (E i).CountablyGenerated) :
    (H).CountablyGenerated := by
  choose x hx using h
  let gen : ι × ℕ → (H).V := fun p => inj E p.1 (x p.1 p.2)
  obtain ⟨v, hv⟩ := Set.countable_iff_exists_subset_range.mp (Set.countable_range gen)
  let S := Submodule.span 𝕜 {z : (H).V | ∃ n b, (H).right b (v n) = z}
  refine ⟨v, ?_⟩
  change Dense (S : Set (H).V)
  change ∀ y, y ∈ S.topologicalClosure
  refine induction E (Q := fun z => z ∈ S.topologicalClosure) S.isClosed_topologicalClosure
    S.topologicalClosure.zero_mem (fun _ _ => S.topologicalClosure.add_mem) ?_
  intro i y
  have hl : Submodule.span 𝕜 {z : (E i).V | ∃ n b, (E i).right b (x i n) = z} ≤
      S.comap (inj E i).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, b, rfl⟩
    change inj E i ((E i).right b (x i n)) ∈ S
    obtain ⟨k, hk⟩ := hv (Set.mem_range_self (f := gen) (i,n))
    apply Submodule.subset_span
    refine ⟨k, b, ?_⟩
    rw [hk]
    exact right_inj E i (x i n) b
  exact (isClosed_property (hx i).denseRange_val
    (S.isClosed_topologicalClosure.preimage (inj E i).continuous)
    (fun z => S.le_topologicalClosure (hl z.property)) y)

end Bost.KK.Coproduct
