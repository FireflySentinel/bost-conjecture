module

public import Bost.KK.Associativity.Module
public import Bost.KK.Associativity.Positivity

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.KK.Associativity

open Analytic Statement Uniqueness

universe w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B C D : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D] [SeparableSpace D]
  [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [Fact (IsCStar 𝕜 D)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]

omit [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar]
  [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem exists_assoc {c : Uniqueness.Cyc.{w} α β}
    {d : Uniqueness.Cyc.{w} β γ} {b : Uniqueness.Cyc.{w} γ δ} {w : Uniqueness.Cyc.{w} β δ}
    {f : Uniqueness.Cyc.{w} α δ} {v : Uniqueness.Cyc.{w} α γ}
    (hv : IsKP c d v) (hw : IsKP d b w) (hf : IsKP c w f) :
    ∃ f' : Uniqueness.Cyc.{w} α δ, IsKP v b f' ∧ Uniqueness.cl f = Uniqueness.cl f' := by
  obtain ⟨hc, hd, hvs, Tv, hTv⟩ := (isKasparovProduct_iff _ _ _).mp hv
  obtain ⟨-, hb, hws, Tw, hTw⟩ := (isKasparovProduct_iff _ _ _).mp hw
  obtain ⟨-, -, hfs, Tf, hTf⟩ := (isKasparovProduct_iff _ _ _).mp hf
  obtain ⟨T, hT₀, hT⟩ := exists_assocCreation hTw hTf hTv
  obtain ⟨F', hF', hF's, hpos, hprod⟩ :=
    exists_skandalisOperator hc hd hb hvs hws hfs hTv hTw hTf hT₀ hT
  exact ⟨withOperator f F' hF', (isKasparovProduct_iff _ _ _).mpr ⟨hvs, hb, hF's, T, hprod⟩,
    cl_eq_of_positiveAnticommutator f hfs F' hF' hF's hpos⟩

end Bost.KK.Associativity
