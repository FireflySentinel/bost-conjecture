module

public import Bost.Criterion.Gamma.SupportDense
public import Bost.Criterion.GammaLift.CentralAlgebra
public import Bost.Criterion.GammaLift.StageCentral
public import Bost.Criterion.Haar.StageMap
public import Bost.Analytic.C0OpenClosed
public import Bost.TopSide.Cocompact
public import Bost.KK.Category

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.Criterion.Haar Bost.Criterion.Haar.Top
  Bost.Criterion.GammaLift

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {D : Obj.{u} ℂ G}
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
  (θ : CentralAction D X) (φ : C(X,S)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)

abbrev pieceOpen (C : Compacts X) : SubMulAction G X :=
  CentralAction.compactSupportOpen (G := G) C

abbrev pieceObj (C : Compacts X) : Obj.{u} ℂ G := θ.supportObj (pieceOpen (G := G) C)

abbrev pieceIncl (C : Compacts X) : EquivHom (pieceObj (G := G) θ C) D :=
  θ.supportIncl (pieceOpen (G := G) C)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X]
  [TopologicalSpace G] [ContinuousSMul G X] in
theorem pieceOpen_subset (C : Compacts X) :
    (pieceOpen (G := G) C : Set X) ⊆ (univ : Set G) • (C : Set X) :=
  smul_subset_smul_left interior_subset

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem piece_apply_zero (C : Compacts X) (g : C₀(X,ℂ))
    (hg : ∀ t ∈ (univ : Set G) • (C : Set X), g t = 0) (d : D.alg.carrier)
    (hd : d ∈ (θ.supportStage (pieceOpen (G := G) C)).algebra) : (θ.hom g).fst d = 0 := by
  have hs : (θ.localSupport (pieceOpen (G := G) C) : Set D.alg.carrier) ⊆
      {d | (θ.hom g).fst d = 0} := by
    intro x hx
    change x ∈ Submodule.span ℂ (θ.supportSet (pieceOpen (G := G) C)) at hx
    change (θ.hom g).fst x = 0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, e, rfl⟩ := hx
      have h0 : g * f = 0 := by
        refine ZeroAtInftyContinuousMap.ext fun t => ?_
        change g t * f t = 0
        by_cases ht : t ∈ pieceOpen (G := G) C
        · rw [hg t (pieceOpen_subset C ht), zero_mul]
        · rw [hf t ht, mul_zero]
      have h : (θ.hom (g * f)).fst e = (θ.hom g).fst ((θ.hom f).fst e) := by
        rw [map_mul]
        rfl
      rw [← h, h0, map_zero]
      rfl
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  exact closure_minimal hs (isClosed_eq (θ.hom g).fst.continuous continuous_const) hd

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem piece_apply_congr (C : Compacts X) (a b : C₀(X,ℂ))
    (h : ∀ t ∈ (univ : Set G) • (C : Set X), a t = b t) (d : D.alg.carrier)
    (hd : d ∈ (θ.supportStage (pieceOpen (G := G) C)).algebra) :
    (θ.hom a).fst d = (θ.hom b).fst d := by
  have h0 := piece_apply_zero θ C (a - b) (fun t ht => by
    change a t - b t = 0
    rw [h t ht, sub_self]) d hd
  have h1 : (θ.hom (a - b)).fst d = (θ.hom a).fst d - (θ.hom b).fst d := by
    rw [map_sub]
    rfl
  exact sub_eq_zero.mp (h1.symm.trans h0)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ContinuousSMul G X]
  [ProperSMul G X] in
theorem piece_invariant (U : SubMulAction G X) [ContinuousSMul G X] (g : C₀(X,ℂ)) :
    MapsTo (θ.hom g).fst (θ.supportStage U).algebra (θ.supportStage U).algebra := by
  have hm : MapsTo (θ.hom g).fst (θ.localSupport U) (θ.localSupport U) := by
    intro a ha
    change a ∈ Submodule.span ℂ (θ.supportSet U) at ha
    change (θ.hom g).fst a ∈ Submodule.span ℂ (θ.supportSet U)
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, e, rfl⟩ := hx
      have h : (θ.hom g).fst ((θ.hom f).fst e) = (θ.hom f).fst ((θ.hom g).fst e) := by
        have h1 : (θ.hom (g * f)).fst e = (θ.hom g).fst ((θ.hom f).fst e) := by
          rw [map_mul]
          rfl
        have h2 : (θ.hom (f * g)).fst e = (θ.hom f).fst ((θ.hom g).fst e) := by
          rw [map_mul]
          rfl
        rw [← h1, mul_comm, h2]
      rw [h]
      exact Submodule.subset_span ⟨f, hf, _, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  exact hm.closure (θ.hom g).fst.continuous

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [ProperSMul G X] [TopologicalSpace G] [IsTopologicalGroup G]
  [ContinuousSMul G X] in
theorem pieceTransition_le {C C' : Compacts X} (h : C ≤ C') :
    pieceOpen (G := G) C ≤ pieceOpen C' :=
  CentralAction.compactSupportOpen_mono h

abbrev pieceTransition {C C' : Compacts X} (h : C ≤ C') :
    EquivHom (pieceObj (G := G) θ C) (pieceObj (G := G) θ C') :=
  θ.supportTransition (pieceTransition_le h)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem pieceTransition_coe {C C' : Compacts X} (h : C ≤ C')
    (x : (pieceObj (G := G) θ C).alg.carrier) : ((pieceTransition θ h).toHom x).1 = x.1 := by
  obtain ⟨x, hx⟩ := x
  rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem pieceTransition_comp_incl {C C' : Compacts X} (h : C ≤ C') :
    (pieceTransition θ h).comp (pieceIncl (G := G) θ C') = pieceIncl (G := G) θ C := by
  refine EquivHom.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  rfl

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem ofHom_pieceTransition {C C' : Compacts X} (h : C ≤ C') :
    ofHom (pieceTransition θ h) ≫ ofHom (pieceIncl (G := G) θ C') =
      ofHom (pieceIncl (G := G) θ C) :=
  (ofHom_comp _ _).symm.trans (congrArg ofHom (pieceTransition_comp_incl θ h))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem pieceIncl_injective (C : Compacts X) :
    Function.Injective (pieceIncl (G := G) θ C).toHom := by
  intro a b h
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  exact Subtype.ext h

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [ProperSMul G X] in
theorem pieceIncl_transition_apply {C C' : Compacts X} (h : C ≤ C')
    (x : (pieceObj (G := G) θ C).alg.carrier) :
    (pieceIncl (G := G) θ C').toHom ((pieceTransition θ h).toHom x) =
      (pieceIncl (G := G) θ C).toHom x := by
  obtain ⟨x, hx⟩ := x
  rfl

include hφ

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology X] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] [T2Space S] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space X] [LocallyCompactSpace X] [ContinuousSMul G X] [ProperSMul G X] in
theorem piece_mem_target (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) : ∀ t ∈ (univ : Set G) • (C : Set X), φ t ∈ L := by
  rintro _ ⟨g, -, c, hc, rfl⟩
  change φ (g • c) ∈ L
  rw [hφ]
  exact L.smul_mem g (hL c hc)

omit [SecondCountableTopology G] [T2Space G] in
theorem exists_pieceLift (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (h : C₀(L,ℂ)) :
    ∃ g : C₀(X,ℂ), ‖g‖ ≤ ‖h‖ ∧ ∀ t ∈ (univ : Set G) • (C : Set X), ∀ ht : φ t ∈ L,
      g t = h ⟨φ t, ht⟩ := by
  by_cases hh : ‖h‖ = 0
  · refine ⟨0, by rw [norm_zero]; exact norm_nonneg h, fun t _ ht => ?_⟩
    rw [norm_eq_zero.mp hh]
    rfl
  have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh)
  let Z : CocompactSubspace G X := CocompactSubspace.ofIsCompact (G := G) C.isCompact
  have hZL : ∀ t ∈ Z, φ t ∈ L := piece_mem_target φ hφ C L hL
  let f : StageMap Z L :=
    { map := ⟨fun z => ⟨φ z.1, hZL z.1 z.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
      equivariant := fun g z => Subtype.ext (hφ g z.1) }
  have : LocallyCompactSpace Z := Z.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨g0, hg0⟩ := restrictClosedC0Hom_surjective (𝕜 := ℂ)
    Z.isClosed.isClosedEmbedding_subtypeVal ((f.pull (G := G) (𝕜 := ℂ)).toHom h)
  have hbound (x : L) : ‖h x‖ ≤ ‖h‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact h.toBCF.norm_coe_le_norm x
  let r : ℂ → ℂ := fun z => ((‖h‖ / max ‖h‖ ‖z‖ : ℝ) : ℂ) * z
  have hr : Continuous r :=
    (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm)
      fun _ => (lt_max_of_lt_left hpos).ne')).mul continuous_id
  have hr0 : r 0 = 0 := mul_zero _
  refine ⟨⟨⟨fun x => r (g0 x), hr.comp g0.continuous⟩, ?_⟩, ?_, ?_⟩
  · have h1 := (hr.tendsto 0).comp (zero_at_infty g0)
    rwa [hr0] at h1
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg h)).mpr fun x => ?_
    change ‖((‖h‖ / max ‖h‖ ‖g0 x‖ : ℝ) : ℂ) * g0 x‖ ≤ ‖h‖
    have hm : 0 < max ‖h‖ ‖g0 x‖ := lt_max_of_lt_left hpos
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg h) hm.le),
      div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg h)
  · intro t ht htL
    have hv : g0 t = h ⟨φ t, htL⟩ := congrArg (fun k : C₀(Z,ℂ) => k ⟨t, ht⟩) hg0
    change ((‖h‖ / max ‖h‖ ‖g0 t‖ : ℝ) : ℂ) * g0 t = h ⟨φ t, htL⟩
    rw [hv, max_eq_left (hbound _), div_self hh, Complex.ofReal_one, one_mul]

def pieceLift (C : Compacts X) (L : CocompactSubspace G S) (hL : ∀ t ∈ (C : Set X), φ t ∈ L)
    (h : C₀(L,ℂ)) : C₀(X,ℂ) :=
  (exists_pieceLift φ hφ C L hL h).choose

omit [SecondCountableTopology G] [T2Space G] in
theorem norm_pieceLift_le (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (h : C₀(L,ℂ)) : ‖pieceLift φ hφ C L hL h‖ ≤ ‖h‖ :=
  (exists_pieceLift φ hφ C L hL h).choose_spec.1

omit [SecondCountableTopology G] [T2Space G] in
theorem pieceLift_apply (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (h : C₀(L,ℂ)) (t : X)
    (ht : t ∈ (univ : Set G) • (C : Set X)) :
    pieceLift φ hφ C L hL h t = h ⟨φ t, piece_mem_target φ hφ C L hL t ht⟩ :=
  (exists_pieceLift φ hφ C L hL h).choose_spec.2 t ht _

def pieceData (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) : CentralData (pieceObj (G := G) θ C) L where
  op h a := ⟨(θ.hom (pieceLift φ hφ C L hL h)).fst a.1,
    piece_invariant θ (pieceOpen (G := G) C) _ a.2⟩
  mul_left h a b := Subtype.ext (θ.hom_mul _ a.1 b.1)
  mul_right h a b := Subtype.ext (θ.mul_hom _ a.1 b.1).symm
  add_right h a b := Subtype.ext (map_add _ a.1 b.1)
  smul_right h c a := Subtype.ext (map_smul _ c a.1)
  bound h a := (central_norm_le θ _ a.1).trans
    (mul_le_mul_of_nonneg_right (norm_pieceLift_le φ hφ C L hL h) (norm_nonneg a.1))
  add_left h k a := by
    refine Subtype.ext ?_
    change (θ.hom (pieceLift φ hφ C L hL (h + k))).fst a.1 =
      (θ.hom (pieceLift φ hφ C L hL h)).fst a.1 + (θ.hom (pieceLift φ hφ C L hL k)).fst a.1
    refine (piece_apply_congr θ C _ (pieceLift φ hφ C L hL h + pieceLift φ hφ C L hL k)
      (fun t ht => ?_) a.1 a.2).trans (by rw [map_add]; rfl)
    rw [ZeroAtInftyContinuousMap.add_apply, pieceLift_apply φ hφ C L hL _ t ht,
      pieceLift_apply φ hφ C L hL _ t ht, pieceLift_apply φ hφ C L hL _ t ht]
    rfl
  smul_left c h a := by
    refine Subtype.ext ?_
    change (θ.hom (pieceLift φ hφ C L hL (c • h))).fst a.1 =
      c • (θ.hom (pieceLift φ hφ C L hL h)).fst a.1
    refine (piece_apply_congr θ C _ (c • pieceLift φ hφ C L hL h)
      (fun t ht => ?_) a.1 a.2).trans (by rw [map_smul]; rfl)
    rw [ZeroAtInftyContinuousMap.smul_apply, pieceLift_apply φ hφ C L hL _ t ht,
      pieceLift_apply φ hφ C L hL _ t ht]
    rfl
  mul_fun h k a := by
    refine Subtype.ext ?_
    change (θ.hom (pieceLift φ hφ C L hL (h * k))).fst a.1 =
      (θ.hom (pieceLift φ hφ C L hL h)).fst ((θ.hom (pieceLift φ hφ C L hL k)).fst a.1)
    refine (piece_apply_congr θ C _ (pieceLift φ hφ C L hL h * pieceLift φ hφ C L hL k)
      (fun t ht => ?_) a.1 a.2).trans (by rw [map_mul]; rfl)
    rw [ZeroAtInftyContinuousMap.mul_apply, pieceLift_apply φ hφ C L hL _ t ht,
      pieceLift_apply φ hφ C L hL _ t ht, pieceLift_apply φ hφ C L hL _ t ht]
    rfl
  star_op h a := by
    refine Subtype.ext ?_
    change star ((θ.hom (pieceLift φ hφ C L hL h)).fst a.1) =
      (θ.hom (pieceLift φ hφ C L hL (star h))).fst (star a.1)
    rw [θ.star_hom]
    refine piece_apply_congr θ C _ _ (fun t ht => ?_) (star a.1) (star_mem a.2)
    rw [ZeroAtInftyContinuousMap.star_apply, pieceLift_apply φ hφ C L hL _ t ht,
      pieceLift_apply φ hφ C L hL _ t ht]
    rfl
  equivariant g h h' hh a := by
    refine Subtype.ext ?_
    change (θ.hom (pieceLift φ hφ C L hL h')).fst (D.alg.action g a.1) =
      D.alg.action g ((θ.hom (pieceLift φ hφ C L hL h)).fst a.1)
    let k : C₀(X,ℂ) := zeroAtInftyAction (𝕜 := ℂ) g (pieceLift φ hφ C L hL h)
    have h1 := θ.equivariant g (pieceLift φ hφ C L hL h) k (fun _ => rfl) a.1
    refine (piece_apply_congr θ C _ k (fun t ht => ?_) _
      ((θ.supportStage (pieceOpen (G := G) C)).invariant g a.2)).trans h1
    have ht' : g⁻¹ • t ∈ (univ : Set G) • (C : Set X) :=
      (CocompactSubspace.ofIsCompact (G := G) C.isCompact).smul_mem g⁻¹ ht
    change pieceLift φ hφ C L hL h' t = pieceLift φ hφ C L hL h (g⁻¹ • t)
    rw [pieceLift_apply φ hφ C L hL _ t ht, pieceLift_apply φ hφ C L hL _ _ ht', hh]
    exact congrArg h (Subtype.ext (hφ g⁻¹ t).symm)
  tendsto a := by
    refine tendsto_subtype_rng.mpr ?_
    change Tendsto (fun h => (θ.hom (pieceLift φ hφ C L hL h)).fst a.1) (unitFilter L) (𝓝 a.1)
    have : LocallyCompactSpace L := L.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
    have hU : IsOpen (pieceOpen (G := G) C : Set X) := CentralAction.saturation_open isOpen_interior
    let s : Set D.alg.carrier := {x | ∃ f : C₀(X,ℂ), HasCompactSupport f ∧
      tsupport f ⊆ (pieceOpen (G := G) C : Set X) ∧ ∃ e, (θ.hom f).fst e = x}
    have hbound (g : C₀(X,ℂ)) (e : D.alg.carrier) : ‖(θ.hom g).fst e‖ ≤ ‖g‖ * ‖e‖ :=
      central_norm_le θ g e
    have hcont (e : D.alg.carrier) : Continuous fun g : C₀(X,ℂ) => (θ.hom g).fst e :=
      AddMonoidHomClass.continuous_of_bound
        (AddMonoidHom.mk' (fun g : C₀(X,ℂ) => (θ.hom g).fst e) fun x y => by rw [map_add]; rfl) ‖e‖
        fun g => (hbound g e).trans_eq (mul_comm _ _)
    have hsup (x : C₀(X,ℂ)) (t : X) : ‖x t‖ ≤ ‖x‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact x.toBCF.norm_coe_le_norm t
    refine tendsto_of_dense (unitFilter L) (fun h => (θ.hom (pieceLift φ hφ C L hL h)).fst)
      ((unitFilter_norm L).mono fun h hh => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun e => (hbound _ e).trans (mul_le_mul_of_nonneg_right
          ((norm_pieceLift_le φ hφ C L hL h).trans hh) (norm_nonneg e))) s ?_ a.1 ?_
    · rintro _ ⟨f, hfc, hfU, e, rfl⟩
      have hK : IsCompact ((Subtype.val : L → S) ⁻¹' (φ '' tsupport f)) :=
        L.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage (hfc.image φ.continuous)
      obtain ⟨w, hw, -, -⟩ := exists_one_on_compact _ hK
      have hf : Tendsto (fun h => pieceLift φ hφ C L hL h * f) (unitFilter L) (𝓝 f) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have h0 : Tendsto (fun h => ‖h * w - w‖ * ‖f‖) (unitFilter L) (𝓝 0) := by
          have h1 := ((unitFilter_tendsto L w).sub_const w).norm.mul_const ‖f‖
          rwa [sub_self, norm_zero, zero_mul] at h1
        refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) h0
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t => ?_
        change ‖pieceLift φ hφ C L hL h t * f t - f t‖ ≤ ‖h * w - w‖ * ‖f‖
        by_cases ht : f t = 0
        · rw [ht, mul_zero, sub_self, norm_zero]
          exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have htf : t ∈ tsupport f := subset_tsupport _ ht
        have htU : t ∈ (univ : Set G) • (C : Set X) := pieceOpen_subset C (hfU htf)
        have htL := piece_mem_target φ hφ C L hL t htU
        have hw1 : w ⟨φ t, htL⟩ = 1 := hw _ (mem_image_of_mem φ htf)
        have he : pieceLift φ hφ C L hL h t * f t - f t = (h * w - w : C₀(L,ℂ)) ⟨φ t, htL⟩ * f t := by
          change _ = (h ⟨φ t, htL⟩ * w ⟨φ t, htL⟩ - w ⟨φ t, htL⟩) * f t
          rw [pieceLift_apply φ hφ C L hL _ t htU, hw1, mul_one, sub_mul, one_mul]
        rw [he, norm_mul]
        refine mul_le_mul ?_ (hsup f t) (norm_nonneg _) (norm_nonneg _)
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact (h * w - w : C₀(L,ℂ)).toBCF.norm_coe_le_norm _
      refine ((hcont e).tendsto f |>.comp hf).congr fun h => ?_
      change (θ.hom (pieceLift φ hφ C L hL h * f)).fst e =
        (θ.hom (pieceLift φ hφ C L hL h)).fst ((θ.hom f).fst e)
      rw [map_mul]
      rfl
    · have hl : (θ.localSupport (pieceOpen (G := G) C) : Set D.alg.carrier) ⊆
          closure (Submodule.span ℂ s : Set D.alg.carrier) := by
        have hle : Submodule.span ℂ (θ.supportSet (pieceOpen (G := G) C)) ≤
            (Submodule.span ℂ s).topologicalClosure := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨f, hf, e, rfl⟩
          refine Metric.mem_closure_iff.mpr fun ε hε => ?_
          obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp ((hcont e).continuousAt (x := f)) ε hε
          have hK : IsCompact {t | δ / 2 ≤ ‖f t‖} := by
            have h := (zero_at_infty f).norm
            rw [norm_zero] at h
            obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp (h.eventually_lt_const (half_pos hδ))
            refine hK.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm)
              fun t ht => ?_
            by_contra hn
            exact absurd (hsub hn) (not_lt.mpr ht)
          have hKU : {t | δ / 2 ≤ ‖f t‖} ⊆ (pieceOpen (G := G) C : Set X) := by
            intro t ht
            by_contra hn
            have h0 : ‖f t‖ = 0 := by rw [hf t hn, norm_zero]
            exact absurd (ht.trans_eq h0) (not_le.mpr (half_pos hδ))
          obtain ⟨M, hM, hKM, hMU⟩ := exists_compact_between hK hU hKU
          obtain ⟨c, hc1, hc0, hcc, hc01⟩ := exists_continuous_one_zero_of_isCompact hK
            isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKM)
          have hcM : tsupport c ⊆ M := by
            refine closure_minimal (fun t ht => ?_) hM.isClosed
            by_contra hn
            exact ht (hc0 fun h => hn (interior_subset h))
          let cf : C₀(X,ℂ) := ⟨⟨fun t => (c t : ℂ) * f t,
            (Complex.continuous_ofReal.comp c.continuous).mul f.continuous⟩,
            HasCompactSupport.is_zero_at_infty
              ((hcc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right)⟩
          have hsupp : tsupport cf ⊆ tsupport c :=
            closure_mono fun t ht h => ht (by
              change (c t : ℂ) * f t = 0
              rw [h, Complex.ofReal_zero, zero_mul])
          refine ⟨(θ.hom cf).fst e, Submodule.subset_span ⟨cf, ?_, hsupp.trans (hcM.trans hMU), e, rfl⟩,
            ?_⟩
          · exact hcc.of_isClosed_subset (isClosed_tsupport _) hsupp
          rw [dist_comm]
          apply hfδ
          refine lt_of_le_of_lt ?_ (half_lt_self hδ)
          rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          refine (BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_
          change ‖(c t : ℂ) * f t - f t‖ ≤ δ / 2
          by_cases ht : δ / 2 ≤ ‖f t‖
          · have h1 : c t = 1 := hc1 ht
            rw [h1, Complex.ofReal_one, one_mul, sub_self, norm_zero]
            exact (half_pos hδ).le
          · have he : (c t : ℂ) * f t - f t = ((c t - 1 : ℝ) : ℂ) * f t := by
              push_cast
              ring
            rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have ha : |c t - 1| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [(hc01 t).1, (hc01 t).2]
            exact (mul_le_mul ha (lt_of_not_ge ht).le (norm_nonneg _) zero_le_one).trans_eq
              (one_mul _)
        exact fun x hx => hle hx
      exact closure_minimal hl isClosed_closure a.2

def pieceAction (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) : CentralAction (pieceObj (G := G) θ C) L :=
  (pieceData θ φ hφ C L hL).toAction

omit [SecondCountableTopology G] [T2Space G] in
theorem pieceAction_coe (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (h : C₀(L,ℂ)) (a : (pieceObj (G := G) θ C).alg.carrier) :
    (((pieceAction θ φ hφ C L hL).hom h).fst a).1 = (θ.hom (pieceLift φ hφ C L hL h)).fst a.1 := rfl

omit [SecondCountableTopology G] [T2Space G] in
theorem pieceAction_val (C : Compacts X) (L : CocompactSubspace G S)
    (hL : ∀ t ∈ (C : Set X), φ t ∈ L) (h : C₀(L,ℂ)) (a : (pieceObj (G := G) θ C).alg.carrier)
    (g : C₀(X,ℂ)) (hg : ∀ t ∈ (univ : Set G) • (C : Set X), ∀ ht : φ t ∈ L, g t = h ⟨φ t, ht⟩) :
    (pieceIncl (G := G) θ C).toHom (((pieceAction θ φ hφ C L hL).hom h).fst a) =
      (θ.hom g).fst ((pieceIncl (G := G) θ C).toHom a) := by
  refine piece_apply_congr θ C (pieceLift φ hφ C L hL h) g (fun t ht => ?_) a.1 a.2
  rw [pieceLift_apply φ hφ C L hL h t ht, hg t ht]

end Bost.Criterion.Gamma
