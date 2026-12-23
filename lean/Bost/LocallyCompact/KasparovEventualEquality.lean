module

public import Bost.LocallyCompact.KasparovSeparableHomotopy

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

local instance subCStarAgree {R : Type*} [NonUnitalNormedRing R] [NormedSpace 𝕜 R] [StarRing R]
    [CStarRing R] (D : NonUnitalStarSubalgebra 𝕜 R) : CStarRing D where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val


namespace ContinuousKasparovCycle

variable {c d : ContinuousKasparovCycle α β} [SeparableSpace A]
  [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
  [StarModule ℝ B] [Fact (IsCStar 𝕜 B)]

def Agree (c d : ContinuousKasparovCycle α β) : Prop :=
  ∃ S : Set B, IsSeparable S ∧
    ∀ D : NonUnitalStarSubalgebra 𝕜 B, S ⊆ (D : Set B) → IsClosed (D : Set B) →
    ∀ (δ : IsometricAction 𝕜 G D) [δ.StronglyContinuous]
      (hδ : ∀ g b, (δ g b).val = β g b.val)
      (r : c.generators.Restriction D) (s : d.generators.Restriction D),
      (Quotient.mk (continuousKasparovHomotopySetoid α δ) (r.cycle hδ)) =
        Quotient.mk _ (s.cycle hδ)

omit [CStarRing A] in
theorem agree_of_homotopy (P : ContinuousKasparovHomotopy c d) : Agree c d := by
  have : Fact (IsCStar 𝕜 C(I,B)) := ⟨KK.RealCStar.isCStar_continuousMap I Fact.out⟩
  let L := P.pathCycle.generators
  obtain ⟨S,hS,hL⟩ := P.exists_restrictionData_with_endpointSpans c.generators d.generators L
  refine ⟨S,hS,?_⟩
  intro D hs hc δ _ hδ r s
  have hi : ∀ g : G, MapsTo (β g) (D : Set B) (D : Set B) := by
    intro g b hb
    have h := (δ g ⟨b,hb⟩).property
    rwa [hδ] at h
  have := c.continuous_codomain
  obtain ⟨hv,he⟩ := hL D hs r s
  obtain ⟨p⟩ := L.exists_restriction (coefficientPaths (J := I) D)
    (isClosed_coefficientPaths D hc) (coefficientPaths_invariant β hi) hv
  obtain ⟨h₀,h₁⟩ := he p
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨?_⟩)
  exact ⟨SeparableHomotopy.path hδ p.data p.countable,
    SeparableHomotopy.eval hδ p.data p.countable P.start r.data r.countable h₀,
    SeparableHomotopy.eval hδ p.data p.countable P.finish s.data s.countable h₁⟩

omit [CStarRing A] in
theorem Agree.refl (c : ContinuousKasparovCycle α β) : Agree c c := by
  refine ⟨∅,countable_empty.isSeparable,?_⟩
  intro D _ _ δ _ hδ r s
  rw [r.eq s]

omit [CStarRing A] in
theorem Agree.symm (h : Agree c d) : Agree d c := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun D hi hc δ _ hδ r s => (hs D hi hc δ hδ s r).symm⟩

omit [CStarRing A] in
theorem Agree.trans {e : ContinuousKasparovCycle α β} (h : Agree c d) (h' : Agree d e) :
    Agree c e := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := h'
  refine ⟨(S ∪ T) ∪ d.generators.values, (hS.union hT).union d.generators.countable_values.isSeparable,?_⟩
  intro D hi hc δ _ hδ r s
  have hact : ∀ g : G, MapsTo (β g) (D : Set B) (D : Set B) := by
    intro g b hb
    have hh := (δ g ⟨b,hb⟩).property
    rwa [hδ] at hh
  obtain ⟨z⟩ := d.generators.exists_restriction D hc hact (subset_union_right.trans hi)
  exact (hs D (subset_union_left.trans (subset_union_left.trans hi)) hc δ hδ r z).trans
    (ht D (subset_union_right.trans (subset_union_left.trans hi)) hc δ hδ z s)

omit [CStarRing A] in
theorem agree_of_eq
    (h : Quotient.mk (continuousKasparovHomotopySetoid α β) c = Quotient.mk _ d) : Agree c d := by
  have h' : Relation.EqvGen (fun a b : ContinuousKasparovCycle α β =>
      Nonempty (ContinuousKasparovHomotopy a b)) c d := Quotient.exact h
  clear h
  induction h' with
  | refl x => exact Agree.refl x
  | rel x y p => exact agree_of_homotopy p.some
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₀ ih₁ => exact ih₀.trans ih₁

end ContinuousKasparovCycle

end Bost.Analytic
