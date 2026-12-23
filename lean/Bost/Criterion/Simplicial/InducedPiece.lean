module

public import Bost.Criterion.Simplicial.Subgroup
public import Bost.MeyerNest.ClosedInductionHom

@[expose] public noncomputable section

open CategoryTheory Set Topology Filter
open scoped Classical ZeroAtInfty BoundedContinuousFunction Pointwise

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] [hc : CompactSpace H]

local instance inducedPieceLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedPieceSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

local instance inducedPieceVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedPieceSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

def stageSet (X : Total (G := H) (E.restrict H) (S := S)) : Set (S × E.Space) := X.carrier

abbrev flat (y : S × (E.restrict H).Space) : S × E.Space := y

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Countable V] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] hH in
theorem compact_stage (X : Total (G := H) (E.restrict H) (S := S)) :
    IsCompact (stageSet E H X) := by
  obtain ⟨K,hK,h⟩ := X.exists_isCompact
  have k : IsCompact ((univ : Set H) • K) := isCompact_univ.smul_set hK
  exact k.of_isClosed_subset X.isClosed h

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Countable V]
  [LocallyCompactSpace S] [SecondCountableTopology S] hH in
theorem exists_saturation (X : Total (G := H) (E.restrict H) (S := S)) :
    ∃ Z : Total (G := G) E (S := S), ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z := by
  have : ProperSMul G (S × E.Space) := properSMul_prod
  obtain ⟨Z,hZ⟩ := CocompactSubspace.exists_le_of_isCompact (G := G) (compact_stage E H X)
  exact ⟨Z,fun g _ hy => Z.smul_mem g (hZ hy)⟩

variable (Φ : CellType H V) (Ψ : CellType G V) (hs : ∀ s, s ∈ Φ.set ↔ s ∈ Ψ.set)
  (X : Total (G := H) (E.restrict H) (S := S)) (Z : Total (G := G) E (S := S))
  (h : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] hH hc in
theorem continuous_piecePoint :
    Continuous fun y : piece (E.restrict H) X Φ => flat E H y.val.val := by
  have k : Continuous fun y : piece (E.restrict H) X Φ => (y.val.val : S × (E.restrict H).Space) :=
    (continuous_subtype_val (p := fun w : S × (E.restrict H).Space => w ∈ X)).comp
      (continuous_subtype_val (p := fun w : X => w ∈ piece (E.restrict H) X Φ))
  exact (continuous_fst.comp k).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp k)).subtype_mk _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] hH hc in
theorem isEmbedding_piecePoint :
    IsEmbedding fun y : piece (E.restrict H) X Φ => flat E H y.val.val := by
  have k : IsEmbedding fun y : piece (E.restrict H) X Φ =>
      (y.val.val : S × (E.restrict H).Space) :=
    (IsEmbedding.subtypeVal (p := fun w : S × (E.restrict H).Space => w ∈ X)).comp
      (IsEmbedding.subtypeVal (p := fun w : X => w ∈ piece (E.restrict H) X Φ))
  have c : Continuous fun w : S × E.Space =>
      ((w.1,⟨w.2.val,w.2.prop⟩) : S × (E.restrict H).Space) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  exact IsEmbedding.of_comp (continuous_piecePoint E H Φ X) c k

include hs in
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] hH hc in
theorem translate_support (g : G) (y : piece (E.restrict H) X Φ) :
    support E (g • flat E H y.val.val).2 ∈ Ψ.set := by
  change support E (g • (flat E H y.val.val).2) ∈ Ψ.set
  rw [support_smul]
  exact Ψ.invariant g _ ((hs _).mp y.prop)

def translatePiece (g : G) : C(piece (E.restrict H) X Φ,piece E Z Ψ) where
  toFun y := ⟨⟨g • flat E H y.val.val,h g _ y.val.prop⟩,translate_support E H Φ Ψ hs X g y⟩
  continuous_toFun :=
    ((Continuous.const_smul (continuous_piecePoint E H Φ X) g).subtype_mk _).subtype_mk _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Countable V] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] hH hc in
theorem translatePiece_closed (g : G) :
    IsClosedEmbedding (translatePiece E H Φ Ψ hs X Z h g) := by
  let f : piece (E.restrict H) X Φ → S × E.Space := fun y => g • flat E H y.val.val
  have hf : IsEmbedding f :=
    (Homeomorph.smul (α := S × E.Space) g).isEmbedding.comp
      (isEmbedding_piecePoint E H Φ X)
  refine ⟨IsEmbedding.of_comp (translatePiece E H Φ Ψ hs X Z h g).continuous
    (continuous_subtype_val.comp continuous_subtype_val) hf,?_⟩
  have he : range (translatePiece E H Φ Ψ hs X Z h g) =
      (fun z : piece E Z Ψ => g⁻¹ • (z.val.val : S × E.Space)) ⁻¹' stageSet E H X := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      change g⁻¹ • g • flat E H y.val.val ∈ stageSet E H X
      rw [inv_smul_smul]
      exact y.val.prop
    · intro hz
      have hsup : support E (g⁻¹ • (z.val.val : S × E.Space)).2 ∈ Φ.set := by
        refine (hs _).mpr ?_
        change support E (g⁻¹ • (z.val.val : S × E.Space).2) ∈ Ψ.set
        rw [support_smul]
        exact Ψ.invariant g⁻¹ _ z.prop
      exact ⟨⟨⟨_,hz⟩,hsup⟩,Subtype.ext (Subtype.ext (smul_inv_smul g _))⟩
  rw [he]
  exact (show IsClosed (stageSet E H X) from X.isClosed).preimage (Continuous.const_smul
    (continuous_subtype_val.comp continuous_subtype_val :
      Continuous fun z : piece E Z Ψ => (z.val.val : S × E.Space)) g⁻¹)

def pullPoint (g : G) (a : (obj E Z Ψ).alg.carrier) : (obj (E.restrict H) X Φ).alg.carrier :=
  ofValue ((value a).comp ⟨translatePiece E H Φ Ψ hs X Z h g,
    (translatePiece_closed E H Φ Ψ hs X Z h g).tendsto_cocompact⟩)

include hs in
omit [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S] [Countable V]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hH hc in
theorem compact_fibre {C : Set (piece E Z Ψ)} (hC : IsCompact C) {N : Set G} (hN : IsCompact N)
    (hX : IsCompact (stageSet E H X)) :
    IsCompact {y : piece (E.restrict H) X Φ |
      ∃ g ∈ N, ∃ z ∈ C, g • flat E H y.val.val = z.val.val} := by
  let val : piece E Z Ψ → S × E.Space := fun z => z.val.val
  have hv : Continuous val := continuous_subtype_val.comp continuous_subtype_val
  let D : Set (S × E.Space) := N⁻¹ • (val '' C)
  have hD : IsCompact D := hN.inv.smul_set (hC.image hv)
  have hDs : ∀ w ∈ D, support E w.2 ∈ Φ.set := by
    rintro w ⟨g,_,_,⟨z,_,rfl⟩,rfl⟩
    refine (hs _).mpr ?_
    change support E (g • (val z).2) ∈ Ψ.set
    rw [support_smul]
    exact Ψ.invariant g _ z.prop
  have he := isEmbedding_piecePoint E H Φ X
  have hi : (fun y : piece (E.restrict H) X Φ => flat E H y.val.val) ''
      {y | ∃ g ∈ N, ∃ z ∈ C, g • flat E H y.val.val = z.val.val} = stageSet E H X ∩ D := by
    ext w
    constructor
    · rintro ⟨y,⟨g,hg,z,hz,heq⟩,rfl⟩
      refine ⟨y.val.prop,g⁻¹,Set.inv_mem_inv.mpr hg,val z,mem_image_of_mem _ hz,?_⟩
      change g⁻¹ • (z.val.val : S × E.Space) = y.val.val
      rw [← heq,inv_smul_smul]
    · rintro ⟨hw,hwD⟩
      refine ⟨⟨⟨w,hw⟩,hDs w hwD⟩,?_,rfl⟩
      obtain ⟨g,hg,_,⟨z,hz,rfl⟩,heq⟩ := hwD
      refine ⟨g⁻¹,hg,z,hz,?_⟩
      change g⁻¹ • w = val z
      rw [← heq]
      exact inv_smul_smul g _
  rw [he.isCompact_iff,hi]
  exact hX.inter_right hD.isClosed

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem continuous_pullPoint (a : (obj E Z Ψ).alg.carrier) :
    Continuous fun g => pullPoint E H Φ Ψ hs X Z h g a := by
  refine continuous_iff_continuousAt.mpr fun g₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hf : ∀ᶠ z in cocompact (piece E Z Ψ), ‖value a z‖ < ε / 3 := by
    simpa only [dist_zero_right] using!
      Metric.tendsto_nhds.mp (value a).zero_at_infty' (ε / 3) (by positivity)
  obtain ⟨C,hC,hsub⟩ := mem_cocompact.mp hf
  obtain ⟨N,hN,hNg⟩ := exists_compact_mem_nhds g₀
  have hD := compact_fibre E H Φ Ψ hs X Z hC hN (compact_stage E H X)
  have hcont : Continuous fun p : G × piece (E.restrict H) X Φ =>
      value a (translatePiece E H Φ Ψ hs X Z h p.1 p.2) :=
    (value a).continuous.comp (Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_fst.smul ((continuous_piecePoint E H Φ X).comp continuous_snd)) _) _)
  have hnear : ∀ᶠ g in 𝓝 g₀, ∀ y ∈ {y : piece (E.restrict H) X Φ |
      ∃ g ∈ N, ∃ z ∈ C, g • flat E H y.val.val = z.val.val},
      dist (value a (translatePiece E H Φ Ψ hs X Z h g y))
        (value a (translatePiece E H Φ Ψ hs X Z h g₀ y)) < ε / 3 := by
    refine hD.eventually_forall_of_forall_eventually fun y _ => ?_
    have k : Continuous fun p : G × piece (E.restrict H) X Φ =>
        dist (value a (translatePiece E H Φ Ψ hs X Z h p.1 p.2))
          (value a (translatePiece E H Φ Ψ hs X Z h g₀ p.2)) :=
      hcont.dist (hcont.comp (continuous_const.prodMk continuous_snd))
    exact k.continuousAt.eventually_lt continuousAt_const (by
      change dist (value a (translatePiece E H Φ Ψ hs X Z h g₀ y))
        (value a (translatePiece E H Φ Ψ hs X Z h g₀ y)) < ε / 3
      rw [dist_self]
      positivity)
  filter_upwards [hnear,hNg] with g hg hgN
  rw [dist_eq_norm]
  change ‖value (pullPoint E H Φ Ψ hs X Z h g a) - value (pullPoint E H Φ Ψ hs X Z h g₀ a)‖ < ε
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le
    (show 0 ≤ 2 * ε / 3 by positivity)).mpr fun y => ?_) (by linarith)
  change ‖value a (translatePiece E H Φ Ψ hs X Z h g y) -
    value a (translatePiece E H Φ Ψ hs X Z h g₀ y)‖ ≤ 2 * ε / 3
  by_cases hy : ∃ g ∈ N, ∃ z ∈ C, g • flat E H y.val.val = z.val.val
  · have k := hg y hy
    rw [dist_eq_norm] at k
    linarith
  · have small (g' : G) (hg' : g' ∈ N) :
        ‖value a (translatePiece E H Φ Ψ hs X Z h g' y)‖ < ε / 3 :=
      hsub fun hm => hy ⟨g',hg',_,hm,rfl⟩
    have h1 := small g hgN
    have h2 := small g₀ (mem_of_mem_nhds hNg)
    exact (norm_sub_le _ _).trans (by linarith)

omit [T2Space G] [SecondCountableTopology G] in
theorem pullPoint_vanishes (a : (obj E Z Ψ).alg.carrier) :
    VanishesModulo H fun g => ‖pullPoint E H Φ Ψ hs X Z h g a‖ := by
  intro ε hε
  have : ProperSMul G (S × E.Space) := properSMul_prod
  have hf : ∀ᶠ z in cocompact (piece E Z Ψ), ‖value a z‖ < ε / 2 := by
    simpa only [dist_zero_right] using!
      Metric.tendsto_nhds.mp (value a).zero_at_infty' (ε / 2) (half_pos hε)
  obtain ⟨C,hC,hsub⟩ := mem_cocompact.mp hf
  let val : piece E Z Ψ → S × E.Space := fun z => z.val.val
  have hv : Continuous val := continuous_subtype_val.comp continuous_subtype_val
  let K : Set G := {g | (g • (stageSet E H X) ∩ val '' C).Nonempty}
  have hK : IsCompact K :=
    ProperSMul.isCompact_setOfPred_inter_nonempty (compact_stage E H X) (hC.image hv)
  refine ⟨QuotientGroup.mk '' K,hK.image QuotientGroup.continuous_mk,fun g hg => ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change ‖value (pullPoint E H Φ Ψ hs X Z h g a)‖ ≤ ε / 2
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_
  refine (show ‖value a (translatePiece E H Φ Ψ hs X Z h g y)‖ < ε / 2 from
    hsub fun hm => hg ?_).le
  exact ⟨g,⟨g • flat E H y.val.val,smul_mem_smul_set y.val.prop,_,hm,rfl⟩,rfl⟩

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] hc in
theorem norm_pullPoint_le (a : (obj E Z Ψ).alg.carrier) (g : G) :
    ‖pullPoint E H Φ Ψ hs X Z h g a‖ ≤ ‖a‖ := by
  change ‖value (pullPoint E H Φ Ψ hs X Z h g a)‖ ≤ ‖value a‖
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y =>
    (value a).toBCF.norm_coe_le_norm _

def pullSection (a : (obj E Z Ψ).alg.carrier) :
    Induced H (obj (E.restrict H) X Φ).alg.action :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun g => pullPoint E H Φ Ψ hs X Z h g a)
      (continuous_pullPoint E H Φ Ψ hs X Z h a) ‖a‖ (norm_pullPoint_le E H Φ Ψ hs X Z h a),
    fun g k => by
      refine value_injective (ZeroAtInftyContinuousMap.ext fun y => ?_)
      change value a (translatePiece E H Φ Ψ hs X Z h (g * (k : G)) y) =
        value a (translatePiece E H Φ Ψ hs X Z h g ((k⁻¹)⁻¹ • y))
      refine congrArg (value a) (Subtype.ext (Subtype.ext ?_))
      change (g * (k : G)) • flat E H y.val.val =
        g • (((k⁻¹)⁻¹ : H) : G) • flat E H y.val.val
      rw [inv_inv,mul_smul],
    pullPoint_vanishes E H Φ Ψ hs X Z h a⟩

def piecePull : EquivHom (obj E Z Ψ) ((obj (E.restrict H) X Φ).ind H) where
  toHom := {
    toFun := pullSection E H Φ Ψ hs X Z h
    map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))
    map_add' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))
    map_mul' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))
    map_smul' := fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))
    map_star' := fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
      value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl)) }
  equivariant k a := by
    refine Subtype.ext (BoundedContinuousFunction.ext fun g =>
      value_injective (ZeroAtInftyContinuousMap.ext fun y => ?_))
    change value a (k⁻¹ • (translatePiece E H Φ Ψ hs X Z h g y)) =
      value a (translatePiece E H Φ Ψ hs X Z h (k⁻¹ * g) y)
    refine congrArg (value a) (Subtype.ext (Subtype.ext ?_))
    change k⁻¹ • g • flat E H y.val.val = (k⁻¹ * g) • flat E H y.val.val
    rw [mul_smul]

theorem piecePull_stage (Z' : Total (G := G) E (S := S)) (k : Z ≤ Z')
    (h' : ∀ (g : G), ∀ y ∈ stageSet E H X, g • y ∈ Z') :
    (restrictMap E Ψ k).comp (piecePull E H Φ Ψ hs X Z h) = piecePull E H Φ Ψ hs X Z' h' :=
  EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
    value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))

theorem piecePull_source {X' : Total (G := H) (E.restrict H) (S := S)} (k : X ≤ X')
    (h' : ∀ (g : G), ∀ y ∈ stageSet E H X', g • y ∈ Z) :
    (piecePull E H Φ Ψ hs X' Z h').comp
        (ClosedInduction.indHom H (restrictMap (E.restrict H) Φ k)) =
      piecePull E H Φ Ψ hs X Z h :=
  EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
    value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))

variable {Φ' : CellType H V} {Ψ' : CellType G V} (hs' : ∀ s, s ∈ Φ'.set ↔ s ∈ Ψ'.set)

theorem piecePull_closed (hH' : Φ'.set ⊆ Φ.set) (hG : Ψ'.set ⊆ Ψ.set)
    (cH : IsClosedEmbedding (cellMap (E.restrict H) X hH'))
    (cG : IsClosedEmbedding (cellMap E Z hG)) :
    (closedRestrict (G := G) (cellMap E Z hG) (fun _ _ => rfl) cG).comp
        (piecePull E H Φ' Ψ' hs' X Z h) =
      (piecePull E H Φ Ψ hs X Z h).comp (ClosedInduction.indHom H
        (closedRestrict (G := H) (cellMap (E.restrict H) X hH') (fun _ _ => rfl) cH)) :=
  EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
    value_injective (ZeroAtInftyContinuousMap.ext fun _ => rfl))

theorem piecePull_open (hH' : Φ'.set ⊆ Φ.set) (hG : Ψ'.set ⊆ Ψ.set)
    (oH : IsOpenEmbedding (cellMap (E.restrict H) X hH'))
    (oG : IsOpenEmbedding (cellMap E Z hG)) :
    (openExtend (G := G) (cellMap E Z hG) (fun _ _ => rfl) oG).comp
        (piecePull E H Φ Ψ hs X Z h) =
      (piecePull E H Φ' Ψ' hs' X Z h).comp (ClosedInduction.indHom H
        (openExtend (G := H) (cellMap (E.restrict H) X hH') (fun _ _ => rfl) oH)) := by
  refine EquivHom.ext fun a => Subtype.ext (BoundedContinuousFunction.ext fun g =>
    value_injective (extendFunction_ext (cellMap (E.restrict H) X hH') (fun y => ?_)
      fun w hw => ?_))
  · exact (openExtend_value (G := G) (cellMap E Z hG) (fun _ _ => rfl) oG a
      (translatePiece E H Φ' Ψ' hs' X Z h g y)).trans
      (openExtend_value (G := H) (cellMap (E.restrict H) X hH') (fun _ _ => rfl) oH
        (pullPoint E H Φ' Ψ' hs' X Z h g a) y).symm
  · refine Eq.trans ?_ (openExtend_value_notMem (G := H) (cellMap (E.restrict H) X hH')
      (fun _ _ => rfl) oH (pullPoint E H Φ' Ψ' hs' X Z h g a) w hw).symm
    refine openExtend_value_notMem (G := G) (cellMap E Z hG) (fun _ _ => rfl) oG a _
      fun hm => hw ?_
    rw [cellMap_range] at hm ⊢
    have k : support E (g • (flat E H w.val.val).2) ∈ Ψ'.set := hm
    rw [support_smul] at k
    have l := Ψ'.invariant g⁻¹ _ k
    rw [image_inv_smul_smul] at l
    exact (hs' _).mpr l

end Bost.Simplicial
