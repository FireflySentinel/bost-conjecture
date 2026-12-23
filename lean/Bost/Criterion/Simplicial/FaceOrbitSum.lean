module

public import Bost.Criterion.Simplicial.Subgroup
public import Bost.Criterion.Simplicial.OrthogonalSum
public import Bost.Criterion.Simplicial.Cells
public import Bost.KK.Orbit.ClosedMackey
public import Bost.KK.Coproduct.Universal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped Classical ZeroAtInfty DirectSum Pointwise

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]
  {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V] (s : Finset V)

local instance faceOrbitSumVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

abbrev orbitIndex := DoubleCosetIndex H (faceStabilizer G s)

def orbitFace (i : orbitIndex H s) : Finset V :=
  s.image ((doubleCosetRep H (faceStabilizer G s) i)⁻¹ • ·)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hH
  [TopologicalSpace G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem subgroup_image (h : H) (t : Finset V) : t.image (h • ·) = t.image ((h : G) • ·) := rfl

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem card_orbitFace (i : orbitIndex H s) : (orbitFace H s i).card = s.card :=
  card_image_smul _ s

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitFace_subset (i : orbitIndex H s) :
    faceOrbit H (orbitFace H s i) ⊆ faceOrbit G s := by
  rintro _ ⟨h,rfl⟩
  refine ⟨(h : G) * (doubleCosetRep H (faceStabilizer G s) i)⁻¹,?_⟩
  change s.image (_ • ·) = (orbitFace H s i).image ((h : G) • ·)
  exact (image_smul_smul _ _ s).symm

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem exists_orbitFace {u : Finset V} (hu : u ∈ faceOrbit G s) :
    ∃ i : orbitIndex H s, u ∈ faceOrbit H (orbitFace H s i) := by
  obtain ⟨g,rfl⟩ := hu
  obtain ⟨i,c,h,e⟩ := exists_doubleCoset_factorization H (faceStabilizer G s) g⁻¹
  refine ⟨i,h⁻¹,?_⟩
  change (orbitFace H s i).image ((h⁻¹ : H).val • ·) = s.image (g • ·)
  have hg : g = (h : G)⁻¹ * (doubleCosetRep H (faceStabilizer G s) i)⁻¹ * (c : G)⁻¹ := by
    rw [← inv_inv g,e]
    group
  have hc : s.image (((c : G)⁻¹) • ·) = s :=
    (Finset.image_congr fun w hw => (inv_mem c.prop : (c : G)⁻¹ ∈ faceStabilizer G s) w hw).trans
      Finset.image_id'
  change (s.image ((doubleCosetRep H (faceStabilizer G s) i)⁻¹ • ·)).image (((h : G)⁻¹) • ·) =
    s.image (g • ·)
  rw [image_smul_smul,hg]
  conv_rhs => rw [← image_smul_smul,hc]

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitFace_unique (hs : s ∈ E.faces) {u : Finset V} {i j : orbitIndex H s}
    (hi : u ∈ faceOrbit H (orbitFace H s i)) (hj : u ∈ faceOrbit H (orbitFace H s j)) : i = j := by
  obtain ⟨h,rfl⟩ := hi
  obtain ⟨k,e⟩ := hj
  let a := doubleCosetRep H (faceStabilizer G s) i
  let b := doubleCosetRep H (faceStabilizer G s) j
  have e' : s.image (((h : G) * a⁻¹) • ·) = s.image (((k : G) * b⁻¹) • ·) := by
    have l := e.symm
    change (s.image (a⁻¹ • ·)).image ((h : G) • ·) = (s.image (b⁻¹ • ·)).image ((k : G) • ·) at l
    rwa [image_smul_smul,image_smul_smul] at l
  have m := (E.image_eq_iff hs _ _).mp e'
  have hb : b = (((h : G) * a⁻¹)⁻¹ * ((k : G) * b⁻¹))⁻¹ * a * ((h : G)⁻¹ * (k : G)) := by
    group
  have c : doubleCosetClass H (faceStabilizer G s) (QuotientGroup.mk b) =
      doubleCosetClass H (faceStabilizer G s) (QuotientGroup.mk a) := by
    refine Quotient.sound ⟨⟨_,inv_mem m⟩,?_⟩
    change QuotientGroup.mk ((((h : G) * a⁻¹)⁻¹ * ((k : G) * b⁻¹))⁻¹ * a) = QuotientGroup.mk b
    refine QuotientGroup.eq.mpr ?_
    have l : ((((h : G) * a⁻¹)⁻¹ * ((k : G) * b⁻¹))⁻¹ * a)⁻¹ * b = (h : G)⁻¹ * (k : G) := by
      group
    rw [l]
    exact H.mul_mem (H.inv_mem h.prop) k.prop
  have q (l : orbitIndex H s) : doubleCosetClass H (faceStabilizer G s)
      (QuotientGroup.mk (doubleCosetRep H (faceStabilizer G s) l)) =
      doubleCosetEquiv H (faceStabilizer G s) l := by
    rw [mk_doubleCosetRep]
    exact Quotient.out_eq _
  exact (doubleCosetEquiv H (faceStabilizer G s)).injective ((q i).symm.trans (c.symm.trans (q j)))

def wholeType : CellType H V := coreType (G := H) (faceOrbit G s)

def orbitType (i : orbitIndex H s) : CellType H V :=
  coreType (G := H) (faceOrbit H (orbitFace H s i))

def otherType (i : orbitIndex H s) : CellType H V :=
  coreType (G := H) (faceOrbit G s \ faceOrbit H (orbitFace H s i))

omit [Countable V] hH [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul G V] in
theorem invariant_whole : InvariantCells H (faceOrbit G s) :=
  fun h u hu => invariant_faceOrbit s (h : G) u hu

omit [Countable V] hH [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace V] [DiscreteTopology V]
  [ContinuousSMul G V] in
theorem card_faceOrbit (hs : s.Nonempty) : ∀ u ∈ faceOrbit G s, u.card = (s.card - 1) + 1 := by
  rintro _ ⟨g,rfl⟩
  have := hs.card_pos
  exact (card_image_smul g s).trans (by omega)

variable (hs : s ∈ E.faces)

include hs

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] hH [TopologicalSpace V] [DiscreteTopology V] [ContinuousSMul G V]
  [Countable V] in
theorem wholeType_set : (wholeType H s).set = faceOrbit G s :=
  coreType_set (invariant_whole H s) (s.card - 1) (card_faceOrbit s (E.nonempty_face s hs))

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitType_set (i : orbitIndex H s) :
    (orbitType H s i).set = faceOrbit H (orbitFace H s i) :=
  coreType_set (invariant_faceOrbit _) (s.card - 1) fun u hu =>
    card_faceOrbit s (E.nonempty_face s hs) u (orbitFace_subset H s i hu)

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem otherType_set (i : orbitIndex H s) :
    (otherType H s i).set = faceOrbit G s \ faceOrbit H (orbitFace H s i) := by
  refine coreType_set (fun h u hu => ⟨invariant_whole H s h u hu.1,fun k => hu.2 ?_⟩)
    (s.card - 1) fun u hu => card_faceOrbit s (E.nonempty_face s hs) u hu.1
  have l := invariant_faceOrbit (G := H) (orbitFace H s i) h⁻¹ _ k
  rwa [image_inv_smul_smul] at l

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitType_sub (i : orbitIndex H s) : (orbitType H s i).set ⊆ (wholeType H s).set := by
  rw [orbitType_set H E s hs,wholeType_set H E s hs]
  exact orbitFace_subset H s i

omit [Countable V] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitType_card (i : orbitIndex H s) :
    ∀ u ∈ (orbitType H s i).set, u.card = (s.card - 1) + 1 := fun u hu => by
  rw [orbitType_set H E s hs] at hu
  exact card_faceOrbit s (E.nonempty_face s hs) u (orbitFace_subset H s i hu)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] hH [TopologicalSpace V] [DiscreteTopology V] [ContinuousSMul G V]
  [Countable V] in
theorem wholeType_card : ∀ u ∈ (wholeType H s).set, u.card = (s.card - 1) + 1 := fun u hu => by
  rw [wholeType_set H E s hs] at hu
  exact card_faceOrbit s (E.nonempty_face s hs) u hu

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

omit [Countable V] [ContinuousSMul G S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitType_open (i : orbitIndex H s) (X : Total (G := H) (E.restrict H) (S := S)) :
    IsOpenEmbedding (cellMap (E.restrict H) X (orbitType_sub H E s hs i)) :=
  open_part (E.restrict H) (s.card - 1) _ (orbitType_card H E s hs i) (wholeType_card H E s hs) X

omit [Countable V] [ContinuousSMul G S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [LocallyCompactSpace G] [T2Space G] hH in
theorem orbitType_closed (i : orbitIndex H s) (X : Total (G := H) (E.restrict H) (S := S)) :
    IsClosedEmbedding (cellMap (E.restrict H) X (orbitType_sub H E s hs i)) := by
  have h' : (otherType H s i).set ⊆ (wholeType H s).set := by
    rw [otherType_set H E s hs,wholeType_set H E s hs]
    exact sdiff_subset
  refine closed_part (E.restrict H) _ h' ?_ ?_ X
    (open_part (E.restrict H) (s.card - 1) h' (fun u hu => ?_) (wholeType_card H E s hs) X)
  · rw [orbitType_set H E s hs,otherType_set H E s hs]
    exact disjoint_sdiff_right
  · rw [orbitType_set H E s hs,otherType_set H E s hs,wholeType_set H E s hs]
    exact fun u hu => (em _).imp id fun k => ⟨hu,k⟩
  · rw [otherType_set H E s hs] at hu
    exact card_faceOrbit s (E.nonempty_face s hs) u hu.1

variable [ProperSMul G S] (B : Obj.{u} ℂ H)

local instance faceOrbitSumSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance faceOrbitSumLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance faceOrbitSumSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

def orbitInclusion (i : orbitIndex H s) (j : ℤ) :
    (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j) →+
      (system (E.restrict H) (S := S) (wholeType H s)).Colim (coefficient B j) :=
  (restriction (E.restrict H) (orbitType_sub H E s hs i)
    (orbitType_closed H E s hs i)).colim (coefficient B j)

def orbitProjection (i : orbitIndex H s) (j : ℤ) :
    (system (E.restrict H) (S := S) (wholeType H s)).Colim (coefficient B j) →+
      (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j) :=
  (extension (E.restrict H) (orbitType_sub H E s hs i)
    (orbitType_open H E s hs i)).colim (coefficient B j)

def pieceRestriction (i : orbitIndex H s) (X : Total (G := H) (E.restrict H) (S := S)) :
    EquivHom (obj (E.restrict H) X (wholeType H s)) (obj (E.restrict H) X (orbitType H s i)) :=
  closedRestrict (G := H) (cellMap (E.restrict H) X (orbitType_sub H E s hs i)) (fun _ _ => rfl)
    (orbitType_closed H E s hs i X)

def pieceExtension (i : orbitIndex H s) (X : Total (G := H) (E.restrict H) (S := S)) :
    EquivHom (obj (E.restrict H) X (orbitType H s i)) (obj (E.restrict H) X (wholeType H s)) :=
  openExtend (G := H) (cellMap (E.restrict H) X (orbitType_sub H E s hs i)) (fun _ _ => rfl)
    (orbitType_open H E s hs i X)

omit [ProperSMul G S] [T2Space G] in
theorem extension_restriction (i : orbitIndex H s)
    (X : Total (G := H) (E.restrict H) (S := S)) :
    (pieceExtension H E s hs i X).comp (pieceRestriction H E s hs i X) = EquivHom.id _ :=
  EquivHom.ext fun a => value_injective (ZeroAtInftyContinuousMap.ext fun y =>
    openExtend_value (G := H) (cellMap (E.restrict H) X (orbitType_sub H E s hs i))
      (fun _ _ => rfl) (orbitType_open H E s hs i X) a y)

omit [ProperSMul G S] [T2Space G] in
theorem extension_restriction_ne {i k : orbitIndex H s} (h : i ≠ k)
    (X : Total (G := H) (E.restrict H) (S := S)) :
    (pieceExtension H E s hs i X).comp (pieceRestriction H E s hs k X) = EquivHom.zero _ _ := by
  refine EquivHom.ext fun a => value_injective (ZeroAtInftyContinuousMap.ext fun y => ?_)
  refine openExtend_value_notMem (G := H) (cellMap (E.restrict H) X (orbitType_sub H E s hs i))
    (fun _ _ => rfl) (orbitType_open H E s hs i X) a _ fun hm => h ?_
  rw [cellMap_range] at hm
  have hy : support (E.restrict H) y.val.val.2 ∈ (orbitType H s k).set := y.prop
  rw [orbitType_set H E s hs] at hy
  change support (E.restrict H) y.val.val.2 ∈ (orbitType H s i).set at hm
  rw [orbitType_set H E s hs] at hm
  exact orbitFace_unique H E s hs hm hy

def metOrbits (X : Total (G := H) (E.restrict H) (S := S)) : Set (orbitIndex H s) :=
  {i | Nonempty (piece (E.restrict H) X (orbitType H s i))}

omit [LocallyCompactSpace G] [T2Space G] hH [Countable V] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ProperSMul G S] in
theorem finite_metOrbits [CompactSpace H] (X : Total (G := H) (E.restrict H) (S := S)) :
    (metOrbits H E s X).Finite := by
  have hX : IsCompact (X.carrier : Set (S × (E.restrict H).Space)) := by
    obtain ⟨K,hK,h⟩ := X.exists_isCompact
    have k : IsCompact ((univ : Set H) • K) := isCompact_univ.smul_set hK
    exact k.of_isClosed_subset X.isClosed h
  obtain ⟨W,hW⟩ := (E.restrict H).exists_vertices (hX.image (continuous_snd : Continuous
    fun w : S × (E.restrict H).Space => w.2))
  have hf : ({u : Finset V | u ⊆ W}).Finite :=
    W.powerset.finite_toSet.subset fun u hu => Finset.mem_powerset.mpr hu
  have hc (i : metOrbits H E s X) : ∃ u : Finset V, u ⊆ W ∧ u ∈ faceOrbit H (orbitFace H s i) := by
    obtain ⟨y⟩ := i.prop
    have hy : support (E.restrict H) y.val.val.2 ∈ (orbitType H s i.val).set := y.prop
    rw [orbitType_set H E s hs] at hy
    refine ⟨_,fun v hv => ?_,hy⟩
    exact hW y.val.val.2 ⟨y.val.val,y.val.prop,rfl⟩ v ((mem_support (E.restrict H) _ v).mp hv)
  choose f hfW hfo using hc
  have : Finite {u : Finset V | u ⊆ W} := hf.to_subtype
  have : Finite (metOrbits H E s X) :=
    Finite.of_injective (fun i => (⟨f i,hfW i⟩ : {u : Finset V | u ⊆ W})) fun i k h => by
      have e : f i = f k := congrArg Subtype.val h
      exact Subtype.ext (orbitFace_unique H E s hs (hfo i) (e ▸ hfo k))
  exact Set.toFinite _

def pieceProjector (i : orbitIndex H s) (X : Total (G := H) (E.restrict H) (S := S)) :
    EquivHom (obj (E.restrict H) X (wholeType H s)) (obj (E.restrict H) X (wholeType H s)) :=
  (pieceRestriction H E s hs i X).comp (pieceExtension H E s hs i X)

omit [T2Space G] [ProperSMul G S] in
theorem pieceProjector_value (i : orbitIndex H s) (X : Total (G := H) (E.restrict H) (S := S))
    (a : (obj (E.restrict H) X (wholeType H s)).alg.carrier)
    (y : piece (E.restrict H) X (wholeType H s)) :
    value (G := H) ((pieceProjector H E s hs i X).toHom a) y =
      if support (E.restrict H) y.val.val.2 ∈ faceOrbit H (orbitFace H s i) then
        value (G := H) a y else 0 := by
  have hr : y ∈ range (cellMap (E.restrict H) X (orbitType_sub H E s hs i)) ↔
      support (E.restrict H) y.val.val.2 ∈ faceOrbit H (orbitFace H s i) := by
    rw [cellMap_range]
    change support (E.restrict H) y.val.val.2 ∈ (orbitType H s i).set ↔ _
    rw [orbitType_set H E s hs]
  split
  · next h =>
    obtain ⟨z,hz⟩ := hr.mpr h
    rw [← hz]
    exact openExtend_value (G := H) (cellMap (E.restrict H) X (orbitType_sub H E s hs i))
      (fun _ _ => rfl) (orbitType_open H E s hs i X) _ z
  · next h =>
    exact openExtend_value_notMem (G := H) (cellMap (E.restrict H) X (orbitType_sub H E s hs i))
      (fun _ _ => rfl) (orbitType_open H E s hs i X) _ _ fun k => h (hr.mp k)

omit [ProperSMul G S] in
theorem sum_pieceProjector [CompactSpace H] (X : Total (G := H) (E.restrict H) (S := S)) :
    ∑ i ∈ (finite_metOrbits H E s hs X).toFinset, ofHom (pieceProjector H E s hs i X) =
      𝟙 (obj (E.restrict H) X (wholeType H s)) := by
  obtain ⟨g,hg,ho⟩ := exists_sum_of_orthogonal (finite_metOrbits H E s hs X).toFinset
    (fun i => pieceProjector H E s hs i X) fun i k h a b => by
      refine value_injective (ZeroAtInftyContinuousMap.ext fun y => ?_)
      change value (G := H) ((pieceProjector H E s hs i X).toHom a) y *
        value (G := H) ((pieceProjector H E s hs k X).toHom b) y = 0
      rw [pieceProjector_value,pieceProjector_value]
      split
      · next hi =>
        split
        · next hk => exact (h (orbitFace_unique H E s hs hi hk)).elim
        · rw [mul_zero]
      · rw [zero_mul]
  have l : g = EquivHom.id _ := by
    refine EquivHom.ext fun a => value_injective (ZeroAtInftyContinuousMap.ext fun y => ?_)
    have hy : support (E.restrict H) y.val.val.2 ∈ faceOrbit G s := by
      have k : support (E.restrict H) y.val.val.2 ∈ (wholeType H s).set := y.prop
      rwa [wholeType_set H E s hs] at k
    obtain ⟨i,hi⟩ := exists_orbitFace H s hy
    have hm : i ∈ (finite_metOrbits H E s hs X).toFinset := by
      refine (Set.Finite.mem_toFinset _).mpr ⟨⟨y.val,?_⟩⟩
      change support (E.restrict H) y.val.val.2 ∈ (orbitType H s i).set
      rwa [orbitType_set H E s hs]
    let ev : (obj (E.restrict H) X (wholeType H s)).alg.carrier →+ ℂ :=
      AddMonoidHom.mk' (fun c => value (G := H) c y) fun _ _ => rfl
    change ev (g.toHom a) = ev a
    rw [hg,map_sum,Finset.sum_eq_single_of_mem i hm]
    · change value (G := H) ((pieceProjector H E s hs i X).toHom a) y = _
      rw [pieceProjector_value,ite_eq_left hi]
      rfl
    · intro k _ hk
      change value (G := H) ((pieceProjector H E s hs k X).toHom a) y = 0
      rw [pieceProjector_value,ite_eq_right fun m => hk (orbitFace_unique H E s hs m hi)]
  rw [← ho,l,ofHom_id]

omit [ProperSMul G S] in
theorem orbitProjection_inclusion (i : orbitIndex H s) (j : ℤ)
    (x : (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j)) :
    orbitProjection H E s hs B i j (orbitInclusion H E s hs B i j x) = x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih X a =>
    rw [orbitInclusion,orbitProjection,InverseSystem.Hom.colim_of,InverseSystem.Hom.colim_of]
    refine congrArg _ ?_
    change stab.map (ofHom (pieceExtension H E s hs i X)) ≫
      stab.map (ofHom (pieceRestriction H E s hs i X)) ≫ a = a
    have c : ofHom (pieceExtension H E s hs i X) ≫ ofHom (pieceRestriction H E s hs i X) =
        𝟙 _ :=
      (ofHom_comp _ _).symm.trans
        ((congrArg ofHom (extension_restriction H E s hs i X)).trans (ofHom_id _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) ((stab.map_comp _ _).symm.trans
      ((congrArg stab.map c).trans (stab.map_id _)))).trans (Category.id_comp a))

omit [ProperSMul G S] in
theorem orbitProjection_inclusion_ne {i k : orbitIndex H s} (h : i ≠ k) (j : ℤ)
    (x : (system (E.restrict H) (S := S) (orbitType H s k)).Colim (coefficient B j)) :
    orbitProjection H E s hs B i j (orbitInclusion H E s hs B k j x) = 0 := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih X a =>
    rw [orbitInclusion,orbitProjection,InverseSystem.Hom.colim_of,InverseSystem.Hom.colim_of]
    refine (congrArg _ ?_).trans (map_zero _)
    change stab.map (ofHom (pieceExtension H E s hs i X)) ≫
      stab.map (ofHom (pieceRestriction H E s hs k X)) ≫ a = 0
    have c : ofHom (pieceExtension H E s hs i X) ≫ ofHom (pieceRestriction H E s hs k X) = 0 :=
      (ofHom_comp _ _).symm.trans
        ((congrArg ofHom (extension_restriction_ne H E s hs h X)).trans (ofHom_zero _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) ((stab.map_comp _ _).symm.trans
      ((congrArg stab.map c).trans (stab.map_zero _ _)))).trans zero_comp)

def faceOrbitSum (j : ℤ) :
    (⨁ i : orbitIndex H s,
        (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j)) →+
      (system (E.restrict H) (S := S) (wholeType H s)).Colim (coefficient B j) :=
  DirectSum.toAddMonoid fun i => orbitInclusion H E s hs B i j

omit [ProperSMul G S] in
theorem orbitProjection_sum (j : ℤ)
    (z : ⨁ i : orbitIndex H s,
      (system (E.restrict H) (S := S) (orbitType H s i)).Colim (coefficient B j))
    (i : orbitIndex H s) :
    orbitProjection H E s hs B i j (faceOrbitSum H E s hs B j z) = z i := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero]; rfl
  | of k x =>
    have l : faceOrbitSum H E s hs B j (DirectSum.of (fun m =>
        (system (E.restrict H) (S := S) (orbitType H s m)).Colim (coefficient B j)) k x) =
        orbitInclusion H E s hs B k j x := DirectSum.toAddMonoid_of _ _ _
    rw [l]
    by_cases h : k = i
    · subst k
      rw [orbitProjection_inclusion,DirectSum.of_eq_same]
    · rw [orbitProjection_inclusion_ne H E s hs B (Ne.symm h),DirectSum.of_eq_of_ne]
      exact Ne.symm h
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb]
    rfl

omit [ProperSMul G S] in
theorem faceOrbitSum_bijective [CompactSpace H] (j : ℤ) :
    Function.Bijective (faceOrbitSum H E (S := S) s hs B j) := by
  constructor
  · intro a b h
    refine DFinsupp.ext fun i => ?_
    exact (orbitProjection_sum H E s hs B j a i).symm.trans
      ((congrArg _ h).trans (orbitProjection_sum H E s hs B j b i))
  · intro z
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih X a =>
      let z := AddCommGroup.DirectLimit.of
        (fun l => ((system (E.restrict H) (S := S) (wholeType H s)).obj l ⟶ coefficient B j))
        ((system (E.restrict H) (S := S) (wholeType H s)).precompose (coefficient B j)) X a
      refine ⟨∑ i ∈ (finite_metOrbits H E s hs X).toFinset,
        DirectSum.of (fun m =>
          (system (E.restrict H) (S := S) (orbitType H s m)).Colim (coefficient B j)) i
          (orbitProjection H E s hs B i j z),?_⟩
      have l (i : orbitIndex H s) : faceOrbitSum H E s hs B j (DirectSum.of (fun m =>
          (system (E.restrict H) (S := S) (orbitType H s m)).Colim (coefficient B j)) i
            (orbitProjection H E s hs B i j z)) =
          AddCommGroup.DirectLimit.of
            (fun l => ((system (E.restrict H) (S := S) (wholeType H s)).obj l ⟶ coefficient B j))
            ((system (E.restrict H) (S := S) (wholeType H s)).precompose (coefficient B j)) X
            (stab.map (ofHom (pieceProjector H E s hs i X)) ≫ a) := by
        refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
        dsimp only [z]
        rw [orbitProjection,orbitInclusion,InverseSystem.Hom.colim_of,
          InverseSystem.Hom.colim_of]
        refine congrArg _ ?_
        change stab.map (ofHom (pieceRestriction H E s hs i X)) ≫
          stab.map (ofHom (pieceExtension H E s hs i X)) ≫ a = _
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) ((stab.map_comp _ _).symm.trans
          (congrArg stab.map (ofHom_comp _ _).symm)))
      have t : ∑ i ∈ (finite_metOrbits H E s hs X).toFinset,
          stab.map (ofHom (pieceProjector H E s hs i X)) ≫ a = a :=
        (Preadditive.sum_comp _ _ _).symm.trans ((congrArg (· ≫ a) ((stab.map_sum _ _).symm.trans
          ((congrArg stab.map (sum_pieceProjector H E s hs X)).trans (stab.map_id _)))).trans
            (Category.id_comp a))
      exact (map_sum _ _ _).trans ((Finset.sum_congr rfl fun i _ => l i).trans
        ((map_sum _ _ _).symm.trans (congrArg _ t)))

end Bost.Simplicial
