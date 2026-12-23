module

public import Bost.Graph.Reduction
public import Bost.LocallyCompact.HaarOpenSubgroupK

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open MeasureTheory MeasureTheory.Measure Topology Set

namespace Bost.Graph

universe u w


section Nested

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def nestedSubgroup (S : OpenSubgroup G) (H : OpenSubgroup S) : OpenSubgroup G where
  toSubgroup := H.toSubgroup.map S.toSubgroup.subtype
  isOpen' := by
    change IsOpen ((H.toSubgroup.map S.toSubgroup.subtype : Subgroup G) : Set G)
    rw [Subgroup.coe_map]
    exact S.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ H.isOpen

omit [IsTopologicalGroup G] in
theorem mem_nestedSubgroup_iff (S : OpenSubgroup G) (H : OpenSubgroup S) (s : S) :
    (s : G) ∈ nestedSubgroup S H ↔ s ∈ H := by
  constructor
  · rintro ⟨x, hx, he⟩
    rwa [← Subtype.ext he]
  · exact fun h => ⟨s, h, rfl⟩

omit [IsTopologicalGroup G] in
theorem nestedSubgroup_le (S : OpenSubgroup G) (H : OpenSubgroup S) {g : G}
    (hg : g ∈ nestedSubgroup S H) : g ∈ S := by
  obtain ⟨x, _, rfl⟩ := hg
  exact x.property

def nestedHom (S : OpenSubgroup G) (H : OpenSubgroup S) : H →* nestedSubgroup S H where
  toFun h := ⟨((h : S) : G), ⟨h, h.property, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsTopologicalGroup G] in
theorem continuous_nestedHom (S : OpenSubgroup G) (H : OpenSubgroup S) :
    Continuous (nestedHom S H) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalGroup G] in
theorem surjective_nestedHom (S : OpenSubgroup G) (H : OpenSubgroup S) :
    Function.Surjective (nestedHom S H) := by
  rintro ⟨g, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem compactSpace_nestedSubgroup (S : OpenSubgroup G) (H : OpenSubgroup S)
    (h : CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H)) :
    CompactSpace (nestedSubgroup S H ⧸ Subgroup.connectedComponentOfOne (nestedSubgroup S H)) :=
  Analytic.compactSpace_componentQuotient_of_surjective H (nestedHom S H) (continuous_nestedHom S H)
    (surjective_nestedHom S H)

end Nested

private theorem trivialK_iff_of_isometry {D E : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [NonUnitalNormedRing E] [NormedSpace ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] (f : D →ₙₐ[ℂ] E) (hi : Isometry f)
    (hs : Function.Surjective f) (j : ℤ) : TrivialK D j ↔ TrivialK E j := by
  have hb := Analytic.nonUnitalKComparisonMap_bijective f hi.isEmbedding hs hi.continuous j
  constructor
  · intro h
    let _ := h.subsingletonK
    exact hb.2.subsingleton
  · intro h
    let _ := h.subsingletonK
    exact hb.1.subsingleton

section Algebra

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A]
  (α : IsometricAction ℂ G A) [α.StronglyContinuous]

instance openSubgroupLocallyCompactSpace (S : OpenSubgroup G) : LocallyCompactSpace S :=
  S.isOpen.locallyCompactSpace

instance subgroupMeasure_isHaarMeasure (S : OpenSubgroup G) :
    (Statement.subgroupMeasure μ S).IsHaarMeasure :=
  inferInstanceAs (LocallyCompact.openSubgroupMeasure μ S).IsHaarMeasure

instance subgroupAction_preservesStar (S : OpenSubgroup G) [α.PreservesStar] :
    (Statement.subgroupAction α S).PreservesStar where
  map_star g a := IsometricAction.PreservesStar.map_star (α := α) g a

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
theorem ae_subgroup {S : OpenSubgroup G} {p : G → Prop} (h : ∀ᵐ g ∂μ, p g) :
    ∀ᵐ (s : S) ∂LocallyCompact.openSubgroupMeasure μ S, p s := by
  have h' : ∀ᵐ g ∂μ.restrict (S : Set G), p g := ae_restrict_of_ae h
  exact (ae_restrict_iff_subtype (μ := μ) (s := (S : Set G)) S.isOpen.measurableSet (p := p)).mp h'

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
theorem ae_of_subgroup {S : OpenSubgroup G} {p : S → Prop}
    (h : ∀ᵐ s ∂LocallyCompact.openSubgroupMeasure μ S, p s) :
    ∀ᵐ g ∂μ, ∀ hg : g ∈ S, p ⟨g, hg⟩ := by
  have h' : ∀ᵐ g ∂μ.restrict (S : Set G), ∀ hg : g ∈ S, p ⟨g, hg⟩ :=
    (ae_restrict_iff_subtype S.isOpen.measurableSet).mpr (h.mono fun s hs _ => hs)
  filter_upwards [(ae_restrict_iff' S.isOpen.measurableSet).mp h'] with g hg hgS
  exact hg hgS hgS

variable (S : OpenSubgroup G) (H : OpenSubgroup S)

def nestedEmbedding :
    LocallyCompact.subgroupCrossedProduct H (LocallyCompact.openSubgroupAction S α)
        (μ := LocallyCompact.openSubgroupMeasure μ S) →ₙₐ[ℂ] LocallyCompact.HaarCrossedProduct α μ :=
  (LocallyCompact.openSubgroupEmbedding S α (μ := μ)).comp
    (LocallyCompact.openSubgroupEmbedding H (LocallyCompact.openSubgroupAction S α)
      (μ := LocallyCompact.openSubgroupMeasure μ S))

omit [T2Space G] in
theorem nestedEmbedding_isometry : Isometry (nestedEmbedding μ α S H) :=
  (LocallyCompact.openSubgroupEmbedding_isometry S α (μ := μ)).comp
    (LocallyCompact.openSubgroupEmbedding_isometry H (LocallyCompact.openSubgroupAction S α)
      (μ := LocallyCompact.openSubgroupMeasure μ S))

omit [T2Space G] in
theorem range_nestedEmbedding :
    (nestedEmbedding μ α S H).range =
      (LocallyCompact.openSubgroupEmbedding (nestedSubgroup S H) α (μ := μ)).range := by
  ext a
  rw [NonUnitalAlgHom.mem_range, NonUnitalAlgHom.mem_range]
  change a ∈ range (nestedEmbedding μ α S H) ↔
    a ∈ range (LocallyCompact.openSubgroupEmbedding (nestedSubgroup S H) α (μ := μ))
  rw [LocallyCompact.mem_range_openSubgroupEmbedding_iff]
  constructor
  · rintro ⟨c, rfl⟩
    let b := LocallyCompact.openSubgroupEmbedding H (LocallyCompact.openSubgroupAction S α)
      (μ := LocallyCompact.openSubgroupMeasure μ S) c
    have hb : ∀ᵐ s ∂LocallyCompact.openSubgroupMeasure μ S, s ∉ (H : Set S) → b s = 0 :=
      (LocallyCompact.mem_range_openSubgroupEmbedding_iff H _ b).mp ⟨c, rfl⟩
    filter_upwards [LocallyCompact.openSubgroupEmbedding_coe S α (μ := μ) b, ae_of_subgroup μ hb]
      with g hg hgb hgn
    change LocallyCompact.openSubgroupEmbedding S α (μ := μ) b g = 0
    rw [hg]
    by_cases hgS : g ∈ S
    · rw [show g = ((⟨g, hgS⟩ : S) : G) from rfl, LocallyCompact.extendSubgroupFun_coe]
      exact hgb hgS fun hH => hgn ((mem_nestedSubgroup_iff S H ⟨g, hgS⟩).mpr hH)
    · exact LocallyCompact.extendSubgroupFun_off S _ hgS
  · intro ha
    have haS : a ∈ range (LocallyCompact.openSubgroupEmbedding S α (μ := μ)) := by
      apply (LocallyCompact.mem_range_openSubgroupEmbedding_iff S α a).mpr
      filter_upwards [ha] with g hg hgS
      exact hg fun hn => hgS (nestedSubgroup_le S H hn)
    obtain ⟨b, rfl⟩ := haS
    have hbH : b ∈ range (LocallyCompact.openSubgroupEmbedding H (LocallyCompact.openSubgroupAction S α)
        (μ := LocallyCompact.openSubgroupMeasure μ S)) := by
      apply (LocallyCompact.mem_range_openSubgroupEmbedding_iff H _ b).mpr
      have h₁ := ae_subgroup μ (S := S)
        (p := fun g => LocallyCompact.openSubgroupEmbedding S α (μ := μ) b g =
          LocallyCompact.extendSubgroupFun S b g)
        (LocallyCompact.openSubgroupEmbedding_coe S α (μ := μ) b)
      have h₂ := ae_subgroup μ (S := S)
        (p := fun g => g ∉ nestedSubgroup S H → LocallyCompact.openSubgroupEmbedding S α (μ := μ) b g = 0) ha
      filter_upwards [h₁, h₂] with s hs hsa hsH
      have he : LocallyCompact.extendSubgroupFun S b s = b s := LocallyCompact.extendSubgroupFun_coe S b s
      rw [← he, ← hs]
      exact hsa fun hn => hsH ((mem_nestedSubgroup_iff S H s).mp hn)
    obtain ⟨c, rfl⟩ := hbH
    exact ⟨c, rfl⟩

def nestedTransfer :
    LocallyCompact.subgroupCrossedProduct H (LocallyCompact.openSubgroupAction S α)
        (μ := LocallyCompact.openSubgroupMeasure μ S) →ₙₐ[ℂ]
      LocallyCompact.subgroupCrossedProduct (nestedSubgroup S H) α (μ := μ) :=
  Analytic.factorThroughRange (nestedEmbedding μ α S H)
    (LocallyCompact.openSubgroupEmbedding (nestedSubgroup S H) α (μ := μ))
    (LocallyCompact.openSubgroupEmbedding_isometry _ α).injective (range_nestedEmbedding μ α S H).le

omit [T2Space G] in
theorem openSubgroupEmbedding_nestedTransfer (x) :
    LocallyCompact.openSubgroupEmbedding (nestedSubgroup S H) α (μ := μ) (nestedTransfer μ α S H x) =
      nestedEmbedding μ α S H x :=
  DFunLike.congr_fun (Analytic.comp_factorThroughRange (nestedEmbedding μ α S H)
    (LocallyCompact.openSubgroupEmbedding (nestedSubgroup S H) α (μ := μ))
    (LocallyCompact.openSubgroupEmbedding_isometry _ α).injective (range_nestedEmbedding μ α S H).le) x

omit [T2Space G] in
theorem nestedTransfer_isometry : Isometry (nestedTransfer μ α S H) :=
  Isometry.of_dist_eq fun x y => by
    rw [← (LocallyCompact.openSubgroupEmbedding_isometry (nestedSubgroup S H) α (μ := μ)).dist_eq,
      openSubgroupEmbedding_nestedTransfer, openSubgroupEmbedding_nestedTransfer]
    exact (nestedEmbedding_isometry μ α S H).dist_eq x y

omit [T2Space G] in
theorem nestedTransfer_surjective : Function.Surjective (nestedTransfer μ α S H) := by
  intro y
  obtain ⟨x, hx⟩ := (NonUnitalAlgHom.mem_range _).mp ((range_nestedEmbedding μ α S H).ge
    ((LocallyCompact.openSubgroupEmbedding (nestedSubgroup S H) α (μ := μ)).mem_range_self y))
  exact ⟨x, (LocallyCompact.openSubgroupEmbedding_isometry (nestedSubgroup S H) α (μ := μ)).injective
    ((openSubgroupEmbedding_nestedTransfer μ α S H x).trans hx)⟩

def nestedTransferStatement :
    LocallyCompact.HaarCrossedProduct (Statement.subgroupAction (Statement.subgroupAction α S) H)
        (Statement.subgroupMeasure (Statement.subgroupMeasure μ S) H) →ₙₐ[ℂ]
      LocallyCompact.HaarCrossedProduct (Statement.subgroupAction α (nestedSubgroup S H))
        (Statement.subgroupMeasure μ (nestedSubgroup S H)) :=
  nestedTransfer μ α S H

omit [T2Space G] in
theorem nestedTransferStatement_isometry : Isometry (nestedTransferStatement μ α S H) :=
  nestedTransfer_isometry μ α S H

omit [T2Space G] in
theorem nestedTransferStatement_surjective : Function.Surjective (nestedTransferStatement μ α S H) :=
  nestedTransfer_surjective μ α S H

variable (U : OpenSubgroup (Analytic.ComponentQuotient G))
  (C : TopologicalSpace.Compacts (Analytic.ComponentQuotient G))

def stageIdentity :
    LocallyCompact.HaarCrossedProduct (Statement.subgroupAction α (LocallyCompact.liftGeneratedStage U C))
        (Statement.subgroupMeasure μ (LocallyCompact.liftGeneratedStage U C)) →ₙₐ[ℂ]
      LocallyCompact.liftGeneratedAlgebra α μ U C :=
  NonUnitalAlgHom.id ℂ _

omit [T2Space G] in
theorem stageIdentity_isometry : Isometry (stageIdentity μ α U C) :=
  Isometry.of_dist_eq fun _ _ => rfl

omit [T2Space G] in
theorem stageIdentity_surjective : Function.Surjective (stageIdentity μ α U C) :=
  fun y => ⟨y, rfl⟩

omit [T2Space G] in
private theorem stage_trivialK (j : ℤ)
    (h : TrivialK (LocallyCompact.HaarCrossedProduct
      (Statement.subgroupAction α (LocallyCompact.liftGeneratedStage U C))
      (Statement.subgroupMeasure μ (LocallyCompact.liftGeneratedStage U C))) j) :
    TrivialK (LocallyCompact.liftGeneratedAlgebra α μ U C) j := by
  let f := stageIdentity μ α U C
  have hi : Isometry f := stageIdentity_isometry μ α U C
  have hs : Function.Surjective f := stageIdentity_surjective μ α U C
  exact (trivialK_iff_of_isometry f hi hs j).mp h

omit [T2Space G] in
private theorem nested_trivialK (j : ℤ)
    (h : TrivialK (LocallyCompact.HaarCrossedProduct (Statement.subgroupAction α (nestedSubgroup S H))
      (Statement.subgroupMeasure μ (nestedSubgroup S H))) j) :
    TrivialK (LocallyCompact.HaarCrossedProduct (Statement.subgroupAction (Statement.subgroupAction α S) H)
      (Statement.subgroupMeasure (Statement.subgroupMeasure μ S) H)) j := by
  let f := nestedTransferStatement μ α S H
  have hi : Isometry f := nestedTransferStatement_isometry μ α S H
  have hs : Function.Surjective f := nestedTransferStatement_surjective μ α S H
  exact (trivialK_iff_of_isometry f hi hs j).mpr h

theorem nested_vanishing (hV : AlmostConnectedVanishing μ α) :
    AlmostConnectedVanishing (Statement.subgroupMeasure μ S) (Statement.subgroupAction α S) := by
  intro H hH j
  exact nested_trivialK μ α S H j
    (hV (nestedSubgroup S H) (compactSpace_nestedSubgroup S H hH) j)

end Algebra

private theorem compactlyGeneratedSubgroupK (h : CompactlyGeneratedOpen.{u, w})
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A]
    [TopologicalSpace.SeparableSpace A] (α : IsometricAction ℂ G A)
    [α.PreservesStar] [α.StronglyContinuous] (S : OpenSubgroup G)
    (hS : ComponentCompactlyGenerated S) (hV : AlmostConnectedVanishing μ α) (j : ℤ) :
    TrivialK (LocallyCompact.HaarCrossedProduct (Statement.subgroupAction α S)
      (Statement.subgroupMeasure μ S)) j :=
  h (G := S) (Statement.subgroupMeasure μ S) (Statement.subgroupAction α S)
    hS (nested_vanishing μ α S hV) j

private theorem stage_of_compactlyGenerated (h : CompactlyGeneratedOpen.{u, w})
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]
    (α : IsometricAction ℂ G A) [α.PreservesStar] [α.StronglyContinuous]
    (hV : AlmostConnectedVanishing μ α)
    (U : OpenSubgroup (Analytic.ComponentQuotient G)) (hU : IsCompact (U : Set (Analytic.ComponentQuotient G)))
    (C : TopologicalSpace.Compacts (Analytic.ComponentQuotient G)) (j : ℤ) :
    TrivialK (LocallyCompact.liftGeneratedAlgebra α μ U C) j :=
  stage_trivialK μ α U C j
    (compactlyGeneratedSubgroupK h μ α (LocallyCompact.liftGeneratedStage U C)
      (Analytic.CosetGraph.liftGeneratedOpenSubgroup_compactlyGenerated G U hU C) hV j)

private theorem exhaustion_trivialK {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type w} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    (U : OpenSubgroup (Analytic.ComponentQuotient G)) (j : ℤ)
    (h : ∀ C, TrivialK (LocallyCompact.liftGeneratedAlgebra α μ U C) j) :
    TrivialK (LocallyCompact.HaarCrossedProduct α μ) j := by
  unfold TrivialK at h ⊢
  exact LocallyCompact.nonUnitalK_subsingleton_of_liftGeneratedStages α μ U j h

theorem open_of_compactlyGenerated (h : CompactlyGeneratedOpen.{u, w}) :
    Statement.OpenTheorem.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ _ α _ _ hV j
  obtain ⟨U, hU⟩ := Analytic.exists_compactOpenSubgroup (Analytic.ComponentQuotient G)
  have hv : AlmostConnectedVanishing μ α := by
    intro H hH k
    unfold TrivialK
    have hz := hV H hH k
    unfold Analytic.NonUnitalK Analytic.RelativeK at hz ⊢
    exact hz
  have hK (C : TopologicalSpace.Compacts (Analytic.ComponentQuotient G)) :
      TrivialK (LocallyCompact.liftGeneratedAlgebra α μ U C) j :=
    stage_of_compactlyGenerated h μ α hv U hU C j
  exact (exhaustion_trivialK μ α U j hK).subsingletonK

end Bost.Graph
