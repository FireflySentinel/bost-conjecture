module

public import Bost.Analytic.CosetGraph
public import Mathlib.Topology.Sets.Compacts

@[expose] public section

open Set Topology
open scoped Pointwise

namespace Bost.Analytic.CosetGraph

variable {Q : Type*} [TopologicalSpace Q] [Group Q] [IsTopologicalGroup Q]

def vertexStabilizer (U : OpenSubgroup Q) (x : Vertex U) : OpenSubgroup Q :=
  ⟨MulAction.stabilizer Q x, stabilizer_isOpen Q x⟩

theorem vertexStabilizer_isCompact (U : OpenSubgroup Q) (hU : IsCompact (U : Set Q)) (x : Vertex U) :
    IsCompact (vertexStabilizer U x : Set Q) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  have he : (vertexStabilizer U (QuotientGroup.mk a) : Set Q) = (fun u => a * u * a⁻¹) '' (U : Set Q) := by
    ext g
    change (QuotientGroup.mk (s := U.toSubgroup) (g * a) = QuotientGroup.mk a) ↔ _
    rw [eq_comm, QuotientGroup.eq]
    constructor
    · exact fun h => ⟨a⁻¹ * (g * a), h, by simp [mul_assoc]⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [mul_assoc] using hu
  rw [he]
  exact hU.image ((continuous_const.mul continuous_id).mul continuous_const)

def tupleStabilizer (U : OpenSubgroup Q) {ι : Type*} [Finite ι] (x : ι → Vertex U) : OpenSubgroup Q where
  toSubgroup := MulAction.stabilizer Q x
  isOpen' := by
    have he : (MulAction.stabilizer Q x : Set Q) = ⋂ i, (vertexStabilizer U (x i) : Set Q) := by
      ext g
      exact ⟨fun h => mem_iInter.mpr fun i => congrFun h i,
        fun h => funext fun i => mem_iInter.mp h i⟩
    change IsOpen (MulAction.stabilizer Q x : Set Q)
    rw [he]
    exact isOpen_iInter_of_finite fun i => (vertexStabilizer U (x i)).isOpen

theorem tupleStabilizer_isCompact (U : OpenSubgroup Q) (hU : IsCompact (U : Set Q))
    {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → Vertex U) : IsCompact (tupleStabilizer U x : Set Q) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (vertexStabilizer_isCompact U hU (x i)).of_isClosed_subset (tupleStabilizer U x).isClosed
    fun _ h => congrFun h i

def setwiseStabilizer (U : OpenSubgroup Q) (S : Finset (Vertex U)) : OpenSubgroup Q := by
  let x (i : S) : Vertex U := i.val
  refine ⟨MulAction.stabilizer Q (S : Set (Vertex U)),
    Subgroup.isOpen_mono (H₁ := (tupleStabilizer U x).toSubgroup) ?_ (tupleStabilizer U x).isOpen⟩
  intro g hg
  have hfix (i : Vertex U) (hi : i ∈ S) : g • i = i := congrFun hg ⟨i, hi⟩
  change g • (S : Set (Vertex U)) = S
  refine Set.Subset.antisymm ?_ (fun i hi => ⟨i, hi, hfix i hi⟩)
  rintro y ⟨i, hi, he⟩
  change g • i = y at he
  change y ∈ S
  rw [← he, hfix i hi]
  exact hi

theorem setwiseStabilizer_isCompact (U : OpenSubgroup Q) (hU : IsCompact (U : Set Q))
    (S : Finset (Vertex U)) (hS : S.Nonempty) : IsCompact (setwiseStabilizer U S : Set Q) := by
  obtain ⟨x, hx⟩ := hS
  choose a ha using fun y : S => QuotientGroup.mk_surjective y.val
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  let K (y : S) := (fun u : Q => a y * u * b⁻¹) '' (U : Set Q)
  have hK : IsCompact (⋃ y, K y) := isCompact_iUnion fun y =>
    hU.image ((continuous_const.mul continuous_id).mul continuous_const)
  refine hK.of_isClosed_subset (setwiseStabilizer U S).isClosed fun g hg => ?_
  have he : g • (S : Set (Vertex U)) = S := hg
  have hy : (QuotientGroup.mk (s := U.toSubgroup) (g * b)) ∈ S := by
    change g • (QuotientGroup.mk b : Vertex U) ∈ (S : Set (Vertex U))
    rw [← he]
    exact ⟨_, hx, rfl⟩
  let y : S := ⟨QuotientGroup.mk (g * b), hy⟩
  have hy' : (QuotientGroup.mk (a y) : Vertex U) = QuotientGroup.mk (g * b) := ha y
  exact mem_iUnion.mpr ⟨y, (a y)⁻¹ * (g * b), QuotientGroup.eq.mp hy', by simp [mul_assoc]⟩

def generatedOpenSubgroup (U : OpenSubgroup Q) (C : Set Q) : OpenSubgroup Q :=
  ⟨Subgroup.closure ((U : Set Q) ∪ C), Subgroup.isOpen_mono
    (fun _ hg => Subgroup.subset_closure (Or.inl hg)) U.isOpen⟩

theorem generatedOpenSubgroup_mono (U : OpenSubgroup Q) {C D : Set Q} (h : C ⊆ D) :
    (generatedOpenSubgroup U C).toSubgroup ≤ (generatedOpenSubgroup U D).toSubgroup :=
  Subgroup.closure_mono (union_subset_union_right _ h)

theorem directed_generatedOpenSubgroup (U : OpenSubgroup Q) :
    Directed (· ≤ ·) (fun C : TopologicalSpace.Compacts Q => (generatedOpenSubgroup U C).toSubgroup) := by
  intro C D
  exact ⟨C ⊔ D, generatedOpenSubgroup_mono U le_sup_left, generatedOpenSubgroup_mono U le_sup_right⟩

theorem iUnion_generatedOpenSubgroup (U : OpenSubgroup Q) :
    (⋃ C : TopologicalSpace.Compacts Q, (generatedOpenSubgroup U C : Set Q)) = univ := by
  refine eq_univ_of_forall fun g => mem_iUnion.mpr ⟨⟨{g}, isCompact_singleton⟩, ?_⟩
  exact Subgroup.subset_closure (Or.inr rfl)

theorem generatedOpenSubgroup_compactlyGenerated (U : OpenSubgroup Q) (hU : IsCompact (U : Set Q))
    (C : TopologicalSpace.Compacts Q) :
    ∃ T : Set (generatedOpenSubgroup U C), IsCompact T ∧ Subgroup.closure T = ⊤ := by
  let V := generatedOpenSubgroup U C
  let T : Set V := ((↑) : V → Q) ⁻¹' ((U : Set Q) ∪ C)
  have he : ((↑) : V → Q) '' T = (U : Set Q) ∪ C := by
    ext g
    exact ⟨fun ⟨v, hv, heq⟩ => heq ▸ hv, fun hg => ⟨⟨g, Subgroup.subset_closure hg⟩, hg, rfl⟩⟩
  refine ⟨T, IsEmbedding.subtypeVal.isCompact_iff.mpr (he.symm ▸ hU.union C.isCompact), ?_⟩
  have hm : Subgroup.closure (↑U ∪ ↑C) ≤ Subgroup.map V.toSubgroup.subtype (Subgroup.closure T) := by
    apply (Subgroup.closure_le _).mpr
    rintro g hg
    obtain ⟨v, hv, rfl⟩ := he.symm ▸ hg
    exact ⟨v, Subgroup.subset_closure hv, rfl⟩
  refine top_unique fun v _ => ?_
  obtain ⟨w, hw, heq⟩ := hm v.property
  exact (Subtype.ext heq : w = v) ▸ hw

variable (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

theorem directed_liftGeneratedOpenSubgroup (U : OpenSubgroup (ComponentQuotient G)) :
    Directed (· ≤ ·) (fun C : TopologicalSpace.Compacts (ComponentQuotient G) =>
      (liftOpenSubgroup G (generatedOpenSubgroup U C)).toSubgroup) := by
  intro C D
  refine ⟨C ⊔ D, ?_, ?_⟩
  · exact fun _ hg => generatedOpenSubgroup_mono U le_sup_left hg
  · exact fun _ hg => generatedOpenSubgroup_mono U le_sup_right hg

theorem compact_subset_liftGeneratedOpenSubgroup (U : OpenSubgroup (ComponentQuotient G))
    {K : Set G} (hK : IsCompact K) :
    ∃ C : TopologicalSpace.Compacts (ComponentQuotient G),
      K ⊆ (liftOpenSubgroup G (generatedOpenSubgroup U C) : Set G) := by
  refine ⟨⟨(componentProjection G) '' K, hK.image (continuous_componentProjection G)⟩, ?_⟩
  intro g hg
  exact Subgroup.subset_closure (Or.inr (mem_image_of_mem _ hg))

theorem liftGeneratedOpenSubgroup_compactlyGenerated (U : OpenSubgroup (ComponentQuotient G))
    (hU : IsCompact (U : Set (ComponentQuotient G))) (C : TopologicalSpace.Compacts (ComponentQuotient G)) :
    ∃ T : Set (ComponentQuotient (liftOpenSubgroup G (generatedOpenSubgroup U C))),
      IsCompact T ∧ Subgroup.closure T = ⊤ := by
  let V := generatedOpenSubgroup U C
  obtain ⟨T, hT, hgen⟩ := generatedOpenSubgroup_compactlyGenerated U hU C
  let e := openComponentQuotientHomeomorph G V
  refine ⟨e.symm '' T, hT.image e.symm.continuous, ?_⟩
  have he : ∀ a b, e (a * b) = e a * e b := by
    intro a b
    obtain ⟨g, rfl⟩ := surjective_componentProjection (liftOpenSubgroup G V) a
    obtain ⟨h, rfl⟩ := surjective_componentProjection (liftOpenSubgroup G V) b
    rw [← map_mul]
    exact map_mul (openSubgroupProjection G V) g h
  let m : ComponentQuotient (liftOpenSubgroup G V) ≃* V := { e.toEquiv with map_mul' := he }
  change Subgroup.closure (m.symm '' T) = ⊤
  calc
    Subgroup.closure (m.symm '' T) = (Subgroup.closure T).map m.symm.toMonoidHom :=
      (MonoidHom.map_closure m.symm.toMonoidHom T).symm
    _ = ⊤ := by rw [hgen]; exact Subgroup.map_top_of_surjective m.symm.toMonoidHom m.symm.surjective

theorem tupleStabilizer_lift_almostConnected (U : OpenSubgroup (ComponentQuotient G))
    (hU : IsCompact (U : Set (ComponentQuotient G))) {ι : Type*} [Finite ι] [Nonempty ι]
    (x : ι → Vertex U) : CompactSpace (ComponentQuotient (liftOpenSubgroup G (tupleStabilizer U x))) :=
  compactSpace_componentQuotient_lift G _ (tupleStabilizer_isCompact U hU x)

theorem setwiseStabilizer_lift_almostConnected (U : OpenSubgroup (ComponentQuotient G))
    (hU : IsCompact (U : Set (ComponentQuotient G))) (S : Finset (Vertex U)) (hS : S.Nonempty) :
    CompactSpace (ComponentQuotient (liftOpenSubgroup G (setwiseStabilizer U S))) :=
  compactSpace_componentQuotient_lift G _ (setwiseStabilizer_isCompact U hU S hS)

end Bost.Analytic.CosetGraph
