module

public import Bost.Criterion.Simplicial.Pieces

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem properSMul_of_map {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [T2Space X] [TopologicalSpace Y] [MulAction G Y] [ProperSMul G Y] [T2Space Y] (f : X → Y)
    (hf : Continuous f) (he : ∀ (g : G) x, f (g • x) = g • f x) : ProperSMul G X := by
  apply properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr
  refine ⟨inferInstance,fun 𝒰 x y h => ?_⟩
  have k : Tendsto (fun p : G × Y => (p.1 • p.2,p.2))
      (𝒰.map fun p : G × X => (p.1,f p.2)) (𝓝 (f x,f y)) := by
    refine tendsto_map'_iff.mpr ?_
    have l := ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd) :
      Continuous fun q : X × X => (f q.1,f q.2)).tendsto (x,y)
    refine (l.comp h).congr fun p => ?_
    exact Prod.ext (he _ _) rfl
  obtain ⟨g,hg⟩ := ((properSMul_iff_continuousSMul_ultrafilter_tendsto_t2 (G := G) (X := Y)).mp
    inferInstance).2 _ _ _ k
  have hg' : Tendsto Prod.fst (Filter.map (fun p : G × X => (p.1,f p.2)) 𝒰) (𝓝 g) := hg
  rw [tendsto_map'_iff] at hg'
  exact ⟨g,hg'⟩

instance piece_proper (X : Total (G := G) E (S := S)) (Φ : CellType G V) :
    ProperSMul G (piece E X Φ) :=
  properSMul_of_map (fun y => y.val.val.1)
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) fun _ _ => rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem support_closed (Φ : Set (Finset V))
    (hd : ∀ s ∈ Φ, ∀ t ⊆ s, t.Nonempty → t ∈ Φ) : IsClosed {x : E.Space | support E x ∈ Φ} := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx => ?_)
  refine ⟨⋂ v ∈ support E x, {y : E.Space | 0 < y.val v},?_,
    isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (E.continuous_coordinate v),?_⟩
  · intro y hy hf
    refine hx (hd _ hf _ (fun v hv => ?_) (support_nonempty E x))
    exact (mem_support E y v).mpr (ne_of_gt (mem_iInter₂.mp hy v hv))
  · exact mem_iInter₂.mpr fun v hv =>
      lt_of_le_of_ne (x.prop.1 v) (Ne.symm ((mem_support E x v).mp hv))

structure Stratum (G : Type v) (V : Type) [Group G] [MulAction G V] where
  big : CellType G V
  small : CellType G V
  top : CellType G V
  small_sub : small.set ⊆ big.set
  top_sub : top.set ⊆ big.set
  compl : ∀ s ∈ big.set, s ∈ top.set ↔ s ∉ small.set
  down : ∀ s ∈ small.set, ∀ t ⊆ s, t.Nonempty → t ∈ small.set

def Stratum.ofComplex (K : Complex G V) (n : ℕ) : Stratum G V where
  big := faceType (K.skeleton (n+1))
  small := faceType (K.skeleton n)
  top := coreType (G := G) (K.topCells n)
  small_sub _ hs := ⟨hs.1,hs.2.trans n.le_succ⟩
  top_sub s hs := by
    rw [coreType_topCells] at hs
    exact ⟨hs.1,hs.2.le⟩
  compl s hs := by
    rw [coreType_topCells]
    have h : s.card ≤ n + 1 := hs.2
    constructor
    · intro ht hf
      have k : s.card ≤ n := hf.2
      have l := ht.2
      omega
    · intro hf
      exact ⟨hs.1,le_antisymm h (Nat.lt_of_not_le fun k => hf ⟨hs.1,k⟩)⟩
  down s hs t ht hn := (K.skeleton n).down s hs t ht hn

section Skeleton

variable (W : Stratum G V)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem quotient_closed (X : Total E (S := S)) :
    IsClosedEmbedding (cellMap E X (W.small_sub)) := by
  refine ⟨cellMap_embedding E X _,?_⟩
  rw [cellMap_range]
  have h := (support_closed E W.small.set W.down).preimage
    (show Continuous fun z : piece E X (W.big) => z.val.val.2 from
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  exact h

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem cells_range (X : Total E (S := S)) :
    range (cellMap E X (W.top_sub)) = (range (cellMap E X (W.small_sub)))ᶜ := by
  rw [cellMap_range,cellMap_range]
  ext z
  exact W.compl _ z.prop

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem cells_open (X : Total E (S := S)) :
    IsOpenEmbedding (cellMap E X (W.top_sub)) := by
  refine ⟨cellMap_embedding E X _,?_⟩
  rw [cells_range]
  exact (quotient_closed E W X).isClosed_range.isOpen_compl

def cellsInclusion (X : Total E (S := S)) :
    EquivHom (obj E X (W.top)) (obj E X (W.big)) :=
  openExtend (cellMap E X (W.top_sub)) (fun _ _ => rfl) (cells_open E W X)

def skeletonRestriction (X : Total E (S := S)) :
    EquivHom (obj E X (W.big)) (obj E X (W.small)) :=
  closedRestrict (cellMap E X (W.small_sub)) (fun _ _ => rfl) (quotient_closed E W X)

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem restriction_inclusion (X : Total E (S := S))
    (a : (obj E X (W.top)).alg.carrier) :
    (skeletonRestriction E W X).toHom ((cellsInclusion E W X).toHom a) = 0 := by
  refine value_injective (ZeroAtInftyContinuousMap.ext fun y => ?_)
  refine openExtend_value_notMem (G := G) (cellMap E X (W.top_sub)) (fun _ _ => rfl) (cells_open E W X) a _
    fun h => ?_
  rw [cells_range] at h
  exact h (mem_range_self y)

def coneEquivalence (X : Total E (S := S)) :
    EquivHom (obj E X (W.top))
      (KKCone.obj (skeletonRestriction E W X)) :=
  coneInclusion (cellsInclusion E W X) (skeletonRestriction E W X)
    (restriction_inclusion E W X)

theorem coneEquivalence_iso (hex : PairExcision.{u,v} G) (X : Total E (S := S)) :
    IsIso (ofHom (coneEquivalence E W X)) := by
  exact hex (piece E X (W.big)) (piece E X (W.top))
    (piece E X (W.small)) (cellMap E X (W.top_sub)) (fun _ _ => rfl)
    (cells_open E W X) (cellMap E X (W.small_sub)) (fun _ _ => rfl)
    (quotient_closed E W X) (by rw [cells_range,compl_compl]) (restriction_inclusion E W X)

def coneIso (hex : PairExcision.{u,v} G) (X : Total E (S := S)) :
    (stab.obj (obj E X (W.top)) : Stabilized (G := G)) ≅
      stab.obj (KKCone.obj (skeletonRestriction E W X)) :=
  stab.mapIso (@asIso _ _ _ _ (ofHom (coneEquivalence E W X))
    (coneEquivalence_iso E W hex X))

def thirdMap (hex : PairExcision.{u,v} G) (X : Total E (S := S)) :
    (system E (S := S) (W.small)).obj X ⟶
      ((system E (S := S) (W.top)).obj X)⟦(1 : ℤ)⟧ :=
  coneBoundary (skeletonRestriction E W X) ≫ (coneIso E W hex X).inv⟦(1 : ℤ)⟧'

def skeletonTriangles (hex : PairExcision.{u,v} G) : TriangleSystem (system E (S := S) (W.top))
    (system E (S := S) (W.big))
    (system E (S := S) (W.small)) where
  first := extension E (W.top_sub) (cells_open E W)
  second := restriction E (W.small_sub) (quotient_closed E W)
  third := thirdMap E W hex
  naturality X X' k := by
    have h : ∀ x, (restrictMap E (W.small) k).toHom
        ((skeletonRestriction E W X').toHom x) =
        (skeletonRestriction E W X).toHom
          ((restrictMap E (W.big) k).toHom x) :=
      fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)
    let γ := coneMap (skeletonRestriction E W X) (skeletonRestriction E W X')
      (restrictMap E _ k) (restrictMap E _ k) h
    have hγ : (coneEquivalence E W X').comp γ =
        (restrictMap E (W.top) k).comp (coneEquivalence E W X) := by
      refine EquivHom.ext fun a => Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun _ => ?_))
      · exact congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom)
          (restrict_openExtend E k (W.top_sub) (cells_open E W X) (cells_open E W X'))) a
      · exact map_zero (restrictMap E (W.small) k).toHom
    have hc : (coneIso E W hex X').hom ≫ stab.map (ofHom γ) =
        stab.map (ofHom (restrictMap E (W.top) k)) ≫
          (coneIso E W hex X).hom := by
      change stab.map (ofHom (coneEquivalence E W X')) ≫ stab.map (ofHom γ) =
        stab.map _ ≫ stab.map (ofHom (coneEquivalence E W X))
      rw [← Functor.map_comp,← Functor.map_comp,← ofHom_comp,← ofHom_comp,hγ]
    have hi : stab.map (ofHom γ) ≫ (coneIso E W hex X).inv =
        (coneIso E W hex X').inv ≫
          stab.map (ofHom (restrictMap E (W.top) k)) := by
      rw [Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp]
      exact hc
    change stab.map (ofHom (restrictMap E (W.small) k)) ≫
        coneBoundary (skeletonRestriction E W X) ≫ (coneIso E W hex X).inv⟦(1 : ℤ)⟧' =
      (coneBoundary (skeletonRestriction E W X') ≫ (coneIso E W hex X').inv⟦(1 : ℤ)⟧') ≫
        (stab.map (ofHom (restrictMap E (W.top) k)))⟦(1 : ℤ)⟧'
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (coneBoundary_natural (skeletonRestriction E W X)
        (skeletonRestriction E W X') (restrictMap E _ k) (restrictMap E _ k) h)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (coneBoundary (skeletonRestriction E W X') ≫ ·) ?_
    exact ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _).symm.trans
      ((congrArg (shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map hi).trans
        ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _))
  distinguished X := by
    refine isomorphic_distinguished _ (cone_distinguished (skeletonRestriction E W X)) _ ?_
    refine Triangle.isoMk _ _ (coneIso E W hex X) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · change stab.map (ofHom (cellsInclusion E W X)) ≫ 𝟙 _ =
        stab.map (ofHom (coneEquivalence E W X)) ≫
          stab.map (ofHom (KKCone.proj (skeletonRestriction E W X)))
      rw [Category.comp_id,← Functor.map_comp,← ofHom_comp]
      rfl
    · change stab.map (ofHom (skeletonRestriction E W X)) ≫ 𝟙 _ =
        𝟙 _ ≫ stab.map (ofHom (skeletonRestriction E W X))
      rw [Category.comp_id,Category.id_comp]
    · change thirdMap E W hex X ≫ (coneIso E W hex X).hom⟦(1 : ℤ)⟧' =
        𝟙 _ ≫ coneBoundary (skeletonRestriction E W X)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine (congrArg (coneBoundary (skeletonRestriction E W X) ≫ ·)
        (((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_comp _ _).symm.trans
          ((congrArg (shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map
            (coneIso E W hex X).inv_hom_id).trans
              ((shiftFunctor (Stabilized (G := G)) (1 : ℤ)).map_id _)))).trans
        (Category.comp_id _)

end Skeleton

end Bost.Simplicial
