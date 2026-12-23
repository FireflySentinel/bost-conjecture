module

public import Bost.LocallyCompact.KasparovSeparableCycle

@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Analytic

open Statement LocallyCompact


variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*}
  [Group G] [TopologicalSpace G] [SecondCountableTopology G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

local instance subCStarGenerating {R : Type*} [NonUnitalNormedRing R] [NormedSpace 𝕜 R] [StarRing R]
    [CStarRing R] (D : NonUnitalStarSubalgebra 𝕜 R) : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val


namespace ContinuousKasparovCycle

variable (c : ContinuousKasparovCycle α β)

structure GeneratingSet where
  W : Set c.E.hilbert.V
  countable : W.Countable
  dense : Dense (Submodule.span 𝕜 (range fun p : W × B => c.E.hilbert.right p.2 p.1.val) :
    Set c.E.hilbert.V)
  generates : ∀ D : NonUnitalStarSubalgebra 𝕜 B, IsClosed (D : Set B) →
    (∀ g : G, MapsTo (β g) (D : Set B) (D : Set B)) →
    (∀ x ∈ W, ∀ y ∈ W, c.E.hilbert.inner x y ∈ D) →
    ∃ d : c.toKasparovCycle.RestrictionData D,
      d.V = c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D W) ∧
        d.hilbert.CountablyGenerated

variable [SeparableSpace A]
  [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
  [StarModule ℝ B] [Fact (IsCStar 𝕜 B)]

def generators : GeneratingSet c := by
  apply Classical.choice
  obtain ⟨v,W,hW,hv,hd,hr⟩ := c.exists_generating_set
  refine ⟨W,hW,hd.mono (Submodule.span_mono ?_),?_⟩
  · rintro _ ⟨n,b,rfl⟩
    exact ⟨(⟨_,hv (mem_range_self n)⟩,b),rfl⟩
  · intro D hD hi hin
    obtain ⟨d,hd',_⟩ := hr D hD hi hin
    exact ⟨d,hd',restriction_countable (c := c) Fact.out D hD d hW hd'⟩

end ContinuousKasparovCycle

namespace ContinuousKasparovCycle.GeneratingSet

variable {c : ContinuousKasparovCycle α β} (F : GeneratingSet c)

def values : Set B :=
  (fun p : c.E.hilbert.V × c.E.hilbert.V => c.E.hilbert.inner p.1 p.2) '' (F.W ×ˢ F.W)

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] in
theorem countable_values : F.values.Countable := (F.countable.prod F.countable).image _

structure Restriction (D : NonUnitalStarSubalgebra 𝕜 B) where
  data : c.toKasparovCycle.RestrictionData D
  span_eq : data.V = c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D F.W)
  countable : data.hilbert.CountablyGenerated

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] in
theorem exists_restriction (D : NonUnitalStarSubalgebra 𝕜 B) (hD : IsClosed (D : Set B))
    (hi : ∀ g : G, MapsTo (β g) (D : Set B) (D : Set B)) (hs : F.values ⊆ (D : Set B)) :
    Nonempty (F.Restriction D) := by
  obtain ⟨r,hV,hc⟩ := F.generates D hD hi (fun x hx y hy => hs ⟨(x,y),⟨hx,hy⟩,rfl⟩)
  exact ⟨r,hV,hc⟩

variable {F} {D : NonUnitalStarSubalgebra 𝕜 B} {δ : IsometricAction 𝕜 G D} [δ.StronglyContinuous]
    (hδ : ∀ g b, (δ g b).val = β g b.val)

def Restriction.cycle (r : F.Restriction D) : ContinuousKasparovCycle α δ :=
  c.restrictCycle r.data hδ r.countable

omit [SecondCountableTopology G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] in
theorem Restriction.eq (r s : F.Restriction D) : r = s := by
  rcases r with ⟨⟨V,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,hV,_⟩
  rcases s with ⟨⟨U,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,hU,_⟩
  have h : V = U := hV.trans hU.symm
  subst U
  rfl

end ContinuousKasparovCycle.GeneratingSet

end Bost.Analytic
