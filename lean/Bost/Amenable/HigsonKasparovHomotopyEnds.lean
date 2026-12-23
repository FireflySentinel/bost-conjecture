module

public import Bost.Amenable.HigsonKasparovHomotopyDefect
public import Bost.Amenable.HigsonKasparovProperOperator

@[expose] public section

noncomputable section
open Filter Topology
open scoped CStarAlgebra ComplexOrder unitInterval

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Lifting

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P)

local notation "A" => P.obj.alg.carrier
local notation "U" => Unitization ℂ P.obj.alg.carrier
local notation "V" => E.hilbert.V
local notation "M" => stinespring F hD
local notation "H" => ell E.hilbert

local instance endsOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance endsStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local instance endsUnitizationOrder : PartialOrder (Unitization ℂ P.obj.alg.carrier) :=
  CStarAlgebra.spectralOrder _
local instance endsUnitizationStarOrder :
    StarOrderedRing (Unitization ℂ P.obj.alg.carrier) :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
theorem rootOperator_zero_zero : rootOperator F hD d 0 0 = 1 := by
  rw [rootOperator, Rotation.root_zero_zero, map_one]

omit [IsTopologicalGroup G] in
theorem rootOperator_zero_succ (n : ℕ) : rootOperator F hD d 0 (n + 1) = 0 := by
  rw [rootOperator, Rotation.root_zero_succ, map_zero]

omit [IsTopologicalGroup G] in
theorem rowOperator_zero (x : (H).V) :
    rowOperator F hD d 0 x = baseIsometry F hD (ellCoordinate E.hilbert 0 x) := by
  refine congrFun ((ellData E.hilbert).clm_ext (rowOperator F hD d 0).continuous
    ((baseIsometry F hD).continuous.comp (ellCoordinate E.hilbert 0).continuous)
      fun z => ?_) x
  let z' : ℕ →₀ E.hilbert.V := z
  change rowOperator F hD d 0 (ellEmbed E.hilbert z') =
    baseIsometry F hD (ellCoordinate E.hilbert 0 (ellEmbed E.hilbert z'))
  rw [rowOperator_embed, ellCoordinate_embed,
    rowLinear_sum F hD d 0 z' (insert 0 z'.support) (Finset.subset_insert _ _),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self _ _)]
  · rw [rootOperator_zero_zero]
    rfl
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [rootOperator_zero_succ]
    rfl

omit [IsTopologicalGroup G] in
theorem homotopyColumn_zero (a : A) (y : (M).V) :
    homotopyColumn F hD d 0 a y = ellSingle E.hilbert 0
      (baseProjection F hD ((rep F hD a).val y)) := by
  have h : Tendsto (fun N => homotopySum F hD d 0 a N y) atTop
      (𝓝 (homotopyColumn F hD d 0 a y)) :=
    ((ContinuousLinearMap.apply ℂ (H).V y).continuous.tendsto _).comp
      (tendsto_homotopyColumn F hD d 0 a)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  symm
  rw [homotopySum_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
  · rw [homotopyTerm, rootOperator_zero_zero, one_mul]
    rfl
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [homotopyTerm, rootOperator_zero_succ, zero_mul]
    change ellSingle E.hilbert (m + 1) (baseProjection F hD 0) = 0
    rw [map_zero, map_zero]

omit [IsTopologicalGroup G] in
theorem pathOperator_zero (a : A) :
    pathOperator F hD d 0 a = (ellSingle E.hilbert 0).comp
      ((E.normContinuousEndomorphism (F.map 1 a)).val.comp (ellCoordinate E.hilbert 0)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change homotopyColumn F hD d 0 a (rowOperator F hD d 0 x) =
    ellSingle E.hilbert 0 ((E.normContinuousEndomorphism (F.map 1 a)).val
      (ellCoordinate E.hilbert 0 x))
  rw [homotopyColumn_zero, rowOperator_zero]
  refine congrArg (ellSingle E.hilbert 0) ?_
  have h := baseProjection_left F hD ⟨1, a⟩ (ellCoordinate E.hilbert 0 x)
  rw [crossedValue_unit] at h
  exact h

theorem pathOperator_zero_compact (τ : ExtensionLift P E)
    (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart E) (a : A) :
    pathOperator F hD d 0 a - (ellSingle E.hilbert 0).comp
      ((E.normContinuousEndomorphism (τ.lift a)).val.comp (ellCoordinate E.hilbert 0)) ∈
        (H).compactOperators := by
  have h1 : (E.normContinuousEndomorphism (F.map 1 a - τ.lift a)).val ∈
      E.hilbert.compactOperators := hL 1 a
  have h2 := compact_sandwich E.hilbert (H) (ellSingle E.hilbert 0) (ellSingle E.hilbert 0)
    (ellCoordinate E.hilbert 0) (ellCoordinate E.hilbert 0)
    (fun x y => ellSingle_inner _ _ _ _) (fun x y => ellSingle_inner _ _ _ _) h1
  refine (congrArg (· ∈ (H).compactOperators)
    (ContinuousLinearMap.ext fun x => ?_)).mp h2
  rw [pathOperator_zero]
  change ellSingle E.hilbert 0 ((E.normContinuousEndomorphism (F.map 1 a - τ.lift a)).val
      (ellCoordinate E.hilbert 0 x)) =
    ellSingle E.hilbert 0 ((E.normContinuousEndomorphism (F.map 1 a)).val
        (ellCoordinate E.hilbert 0 x)) -
      ellSingle E.hilbert 0 ((E.normContinuousEndomorphism (τ.lift a)).val
        (ellCoordinate E.hilbert 0 x))
  rw [← map_sub]
  refine congrArg (ellSingle E.hilbert 0) ?_
  have h3 : E.normContinuousEndomorphism (F.map 1 a - τ.lift a) =
      E.normContinuousEndomorphism (F.map 1 a) - E.normContinuousEndomorphism (τ.lift a) :=
    map_sub E.normContinuousEndomorphismsInclusion _ _
  rw [h3]
  rfl

variable (hd : ∀ n, 0 ≤ frameElement d n)

include hd in
omit [IsTopologicalGroup G] in
theorem rootOperator_one (n : ℕ) : rootOperator F hD d 1 n = rep F hD (d.vector n) := by
  have h : Rotation.root (frameElement d) 1 n = frameElement d n :=
    Rotation.root_one_of_nonneg _ n (hd n)
  rw [rootOperator, h]
  exact unitizedRep_inr F hD (d.vector n)

omit [IsTopologicalGroup G] in
theorem tendsto_rep_unit {y : (M).V} (hy : y ∈ essential F hD) :
    Tendsto (fun N => (rep F hD (d.unit N)).val y) atTop (𝓝 y) := by
  have hn (N : ℕ) (z : (M).V) : ‖(rep F hD (d.unit N)).val z‖ ≤ ‖z‖ := by
    refine ((rep F hD (d.unit N)).val.le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg z) ((norm_rep_le F hD _).trans ?_))
    exact d.norm_le (Finset.range N)
  have hc : IsClosed {z : (M).V | Tendsto (fun N => (rep F hD (d.unit N)).val z) atTop (𝓝 z)} := by
    refine isClosed_of_closure_subset fun z hz => Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hw (ε / 3) (by positivity)
    refine ⟨K, fun N hN => ?_⟩
    rw [dist_eq_norm] at hzw ⊢
    have h1 := hK N hN
    rw [dist_eq_norm] at h1
    have h2 : (rep F hD (d.unit N)).val z - z = (rep F hD (d.unit N)).val (z - w) +
        ((rep F hD (d.unit N)).val w - w) + (w - z) := by
      rw [map_sub]
      abel
    rw [h2]
    refine (norm_add₃_le).trans_lt ?_
    have h3 := (hn N (z - w)).trans_lt hzw
    rw [norm_sub_rev w z]
    linarith
  refine essential_induction F hD
    (C := fun z => Tendsto (fun N => (rep F hD (d.unit N)).val z) atTop (𝓝 z)) hc ?_ ?_ ?_ ?_ hy
  · simp only [map_zero]
    exact tendsto_const_nhds
  · intro x z hx hz
    simpa only [map_add] using hx.add hz
  · intro r x hx
    simpa only [map_smul] using hx.const_smul r
  · intro a m
    have h := ((continuous_rep F hD).tendsto _).comp (d.tendsto a)
    have h1 := (((ContinuousLinearMap.apply ℂ (M).V m).continuous.comp
      continuous_subtype_val).tendsto _).comp h
    refine h1.congr fun N => ?_
    change (rep F hD (d.unit N * a)).val m = _
    rw [map_mul]
    rfl

omit [IsTopologicalGroup G] in
theorem rep_unit_difference (n m : ℕ) (h : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, rep F hD (d.vector k) * rep F hD (d.vector k) =
      rep F hD (d.unit m) - rep F hD (d.unit n) := by
  rw [Finset.sum_Ico_eq_sub _ h]
  simp only [Frame.unit, _root_.map_sum, map_mul]

def embeddingSum (N : ℕ) (y : (M).V) : (H).V :=
  ∑ n ∈ Finset.range N,
    ellSingle E.hilbert n (baseProjection F hD ((rep F hD (d.vector n)).val y))

omit [IsTopologicalGroup G] in
theorem embeddingSum_difference (n m : ℕ) (h : n ≤ m) (y : (M).V) :
    ‖embeddingSum F hD d m y - embeddingSum F hD d n y‖ ^ 2 ≤
      ‖y‖ * ‖(rep F hD (d.unit m)).val y - (rep F hD (d.unit n)).val y‖ := by
  have h1 : embeddingSum F hD d m y - embeddingSum F hD d n y =
      ∑ k ∈ Finset.Ico n m,
        ellSingle E.hilbert k (baseProjection F hD ((rep F hD (d.vector k)).val y)) := by
    rw [embeddingSum, embeddingSum, Finset.sum_Ico_eq_sub _ h]
  rw [h1, ellSingle_sum_norm_sq]
  have h2 : ∑ k ∈ Finset.Ico n m, E.hilbert.inner
        (baseProjection F hD ((rep F hD (d.vector k)).val y))
        (baseProjection F hD ((rep F hD (d.vector k)).val y)) ≤
      (M).inner y ((rep F hD (d.unit m) - rep F hD (d.unit n)).val y) := by
    refine (Finset.sum_le_sum fun k _ => base_projection_bound F hD _).trans (le_of_eq ?_)
    rw [← rep_unit_difference F hD d n m h]
    have h3 : (∑ k ∈ Finset.Ico n m,
          rep F hD (d.vector k) * rep F hD (d.vector k)).val y =
        ∑ k ∈ Finset.Ico n m,
          (rep F hD (d.vector k)).val ((rep F hD (d.vector k)).val y) := by
      change (M).adjointable.val (∑ k ∈ Finset.Ico n m,
        rep F hD (d.vector k) * rep F hD (d.vector k)) y = _
      rw [_root_.map_sum, _root_.sum_apply]
      rfl
    rw [h3]
    refine Eq.trans ?_ (_root_.map_sum ((M).innerLinear y) _ _).symm
    refine Finset.sum_congr rfl fun k _ => ?_
    change (M).inner ((rep F hD (d.vector k)).val y) ((rep F hD (d.vector k)).val y) =
      (M).inner y ((rep F hD (d.vector k)).val ((rep F hD (d.vector k)).val y))
    rw [rep_star_inner, d.selfAdjoint]
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h2
    (Finset.sum_nonneg fun k _ => inner_self_nonnegative _ _)).trans ?_
  exact (M).inner_bound _ _

omit [IsTopologicalGroup G] in
theorem exists_embedding (y : (M).V) (hy : y ∈ essential F hD) :
    ∃ w : (H).V, Tendsto (fun N => embeddingSum F hD d N y) atTop (𝓝 w) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  have hδ : 0 < ε ^ 2 / (‖y‖ + 1) := by positivity
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (tendsto_rep_unit F hD d hy).cauchySeq _ hδ
  refine ⟨K, fun m hm n hn => ?_⟩
  have h (p q : ℕ) (hp : K ≤ p) (hpq : p ≤ q) :
      dist (embeddingSum F hD d q y) (embeddingSum F hD d p y) < ε := by
    rw [dist_eq_norm]
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp ?_
    refine (embeddingSum_difference F hD d p q hpq y).trans_lt ?_
    have h1 := hK q (hp.trans hpq) p hp
    rw [dist_eq_norm] at h1
    refine (mul_le_mul_of_nonneg_left h1.le (norm_nonneg y)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg y, pow_pos hε 2]
  rcases le_total n m with hnm | hmn
  · exact h n m hn hnm
  · rw [dist_comm]
    exact h m n hm hmn

def embeddingValue (y : (essentialModule F hD).V) : (H).V :=
  (exists_embedding F hD d (inclusionE F hD y) (inclusionE_mem F hD y)).choose

omit [IsTopologicalGroup G] in
theorem tendsto_embeddingValue (y : (essentialModule F hD).V) :
    Tendsto (fun N => embeddingSum F hD d N (inclusionE F hD y)) atTop
      (𝓝 (embeddingValue F hD d y)) :=
  (exists_embedding F hD d (inclusionE F hD y) (inclusionE_mem F hD y)).choose_spec

omit [IsTopologicalGroup G] in
theorem norm_embeddingValue_le (y : (essentialModule F hD).V) :
    ‖embeddingValue F hD d y‖ ≤ 1 * ‖y‖ := by
  rw [one_mul]
  refine le_of_tendsto' (tendsto_embeddingValue F hD d y).norm fun N => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  have h := embeddingSum_difference F hD d 0 N (Nat.zero_le N) (inclusionE F hD y)
  have h0 : embeddingSum F hD d 0 (inclusionE F hD y) = 0 := Finset.sum_range_zero _
  have h1 : (rep F hD (d.unit 0)).val (inclusionE F hD y) = 0 := by
    have h2 : d.unit 0 = 0 := Finset.sum_range_zero _
    rw [h2, map_zero]
    rfl
  rw [h0, h1, sub_zero, sub_zero] at h
  refine h.trans ?_
  rw [sq]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg y)
  refine ((rep F hD (d.unit N)).val.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((norm_rep_le F hD _).trans ?_))
  exact d.norm_le (Finset.range N)

def embedding : (essentialModule F hD).V →L[ℂ] (H).V :=
  LinearMap.mkContinuous
    { toFun := embeddingValue F hD d
      map_add' := fun x y => by
        refine tendsto_nhds_unique (tendsto_embeddingValue F hD d (x + y))
          (((tendsto_embeddingValue F hD d x).add (tendsto_embeddingValue F hD d y)).congr
            fun N => ?_)
        rw [embeddingSum, embeddingSum, embeddingSum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have h : inclusionE F hD (x + y) = inclusionE F hD x + inclusionE F hD y := rfl
        rw [h, map_add, map_add, map_add]
      map_smul' := fun r x => by
        refine tendsto_nhds_unique (tendsto_embeddingValue F hD d (r • x))
          (((tendsto_embeddingValue F hD d x).const_smul r).congr fun N => ?_)
        rw [embeddingSum, embeddingSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have h : inclusionE F hD (r • x) = r • inclusionE F hD x := rfl
        rw [h, map_smul, map_smul, map_smul] } 1 (norm_embeddingValue_le F hD d)

omit [IsTopologicalGroup G] in
theorem embedding_apply (y : (essentialModule F hD).V) :
    embedding F hD d y = embeddingValue F hD d y := rfl

include hd in
omit [IsTopologicalGroup G] in
theorem rowOperator_one_mem (x : (H).V) :
    rowOperator F hD d 1 x ∈ essential F hD := by
  refine isClosed_property (ellData E.hilbert).denseRange_embed
    (p := fun x => rowOperator F hD d 1 x ∈ essential F hD)
    ((isClosed_essential F hD).preimage (rowOperator F hD d 1).continuous) (fun z => ?_) x
  let z' : ℕ →₀ E.hilbert.V := z
  change rowOperator F hD d 1 (ellEmbed E.hilbert z') ∈ essential F hD
  rw [rowOperator_embed, rowLinear_sum F hD d 1 z' _ (subset_refl _)]
  refine sum_mem fun n _ => ?_
  rw [rootOperator_one F hD d hd]
  exact rep_mem F hD _ _

def coembedding : (H).V →L[ℂ] (essentialModule F hD).V :=
  LinearMap.mkContinuous
    { toFun := fun x => mkE F hD (rowOperator F hD d 1 x) (rowOperator_one_mem F hD d hd x)
      map_add' := fun x y => inclusionE_injective F hD ((rowOperator F hD d 1).map_add x y)
      map_smul' := fun r x => inclusionE_injective F hD ((rowOperator F hD d 1).map_smul r x) }
    1 fun x => (norm_rowOperator_le F hD d 1 x).trans_eq (one_mul _).symm

omit [IsTopologicalGroup G] in
theorem inclusionE_coembedding (x : (H).V) :
    inclusionE F hD (coembedding F hD d hd x) = rowOperator F hD d 1 x := rfl

include hd in
omit [IsTopologicalGroup G] in
theorem homotopyTerm_one (a : A) (n : ℕ) (y : (M).V) :
    homotopyTerm F hD d 1 a n y =
      baseProjection F hD ((rep F hD (d.vector n)).val ((rep F hD a).val y)) := by
  rw [homotopyTerm, rootOperator_one F hD d hd]
  rfl

include hd in
omit [IsTopologicalGroup G] in
theorem embedding_adjoint (y : (essentialModule F hD).V) (x : (H).V) :
    (H).inner (embedding F hD d y) x =
      (essentialModule F hD).inner y (coembedding F hD d hd x) := by
  change (H).inner (embeddingValue F hD d y) x =
    (M).inner (inclusionE F hD y) (rowOperator F hD d 1 x)
  have hl : Continuous fun x => (H).inner (embeddingValue F hD d y) x :=
    ((H).innerCLM _).continuous
  have hr : Continuous fun x => (M).inner (inclusionE F hD y) (rowOperator F hD d 1 x) :=
    ((M).innerCLM _).continuous.comp (rowOperator F hD d 1).continuous
  refine congrFun ((ellData E.hilbert).clm_ext hl hr fun z => ?_) x
  let z' : ℕ →₀ E.hilbert.V := z
  change (H).inner (embeddingValue F hD d y) (ellEmbed E.hilbert z') =
    (M).inner (inclusionE F hD y) (rowOperator F hD d 1 (ellEmbed E.hilbert z'))
  rw [rowOperator_embed]
  have hlim : Tendsto (fun N => (H).inner (embeddingSum F hD d N (inclusionE F hD y))
        (ellEmbed E.hilbert z')) atTop
      (𝓝 ((H).inner (embeddingValue F hD d y) (ellEmbed E.hilbert z'))) :=
    (((H).continuous_inner_left _).tendsto _).comp (tendsto_embeddingValue F hD d y)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  obtain ⟨N0, hN0⟩ := z'.support.exists_nat_subset_range
  filter_upwards [eventually_ge_atTop N0] with N hN
  have hs : z'.support ⊆ Finset.range N := hN0.trans (Finset.range_mono hN)
  symm
  have h1 (n : ℕ) : (H).inner (ellSingle E.hilbert n (baseProjection F hD
        ((rep F hD (d.vector n)).val (inclusionE F hD y)))) (ellEmbed E.hilbert z') =
      (M).inner (inclusionE F hD y)
        ((rootOperator F hD d 1 n).val (baseIsometry F hD (z' n))) := by
    rw [ellSingle_inner, ellCoordinate_embed, ← base_adjoint', rep_star_inner, d.selfAdjoint,
      rootOperator_one F hD d hd]
  have h2 : (H).inner (embeddingSum F hD d N (inclusionE F hD y)) (ellEmbed E.hilbert z') =
      ∑ n ∈ Finset.range N, (H).inner (ellSingle E.hilbert n (baseProjection F hD
        ((rep F hD (d.vector n)).val (inclusionE F hD y)))) (ellEmbed E.hilbert z') := by
    rw [← (H).inner_star]
    have h3 := _root_.map_sum ((H).innerLinear (ellEmbed E.hilbert z'))
      (fun n => ellSingle E.hilbert n (baseProjection F hD
        ((rep F hD (d.vector n)).val (inclusionE F hD y)))) (Finset.range N)
    change star ((H).innerLinear (ellEmbed E.hilbert z') (∑ n ∈ Finset.range N,
      ellSingle E.hilbert n (baseProjection F hD
        ((rep F hD (d.vector n)).val (inclusionE F hD y))))) = _
    rw [h3, star_sum]
    exact Finset.sum_congr rfl fun n _ => (H).inner_star _ _
  rw [h2, rowLinear_sum F hD d 1 z' _ hs]
  refine (Finset.sum_congr rfl fun n _ => h1 n).trans ?_
  exact (_root_.map_sum ((M).innerLinear (inclusionE F hD y)) _ _).symm

include hd in
omit [IsTopologicalGroup G] in
theorem coembedding_embedding (y : (essentialModule F hD).V) :
    coembedding F hD d hd (embedding F hD d y) = properOperator F hD d 1 y := by
  refine inclusionE_injective F hD ?_
  rw [inclusionE_coembedding, embedding_apply]
  have h1 : Tendsto (fun N => rowOperator F hD d 1
        (embeddingSum F hD d N (inclusionE F hD y))) atTop
      (𝓝 (rowOperator F hD d 1 (embeddingValue F hD d y))) :=
    ((rowOperator F hD d 1).continuous.tendsto _).comp (tendsto_embeddingValue F hD d y)
  refine tendsto_nhds_unique h1 ((tendsto_properOperator F hD d 1 y).congr fun N => ?_)
  rw [embeddingSum, _root_.map_sum, compression, frameCompression]
  change (M).adjointable.val (∑ n ∈ Finset.range N, _) (inclusionE F hD y) = _
  rw [_root_.map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h2 : frameLeft F hD d 1 n = rep F hD (d.vector n) := by
    rw [frameLeft, P.obj.alg.action.one_apply, rep_eq]
  rw [rowOperator_single, rootOperator_one F hD d hd, h2, ← map_star, d.selfAdjoint]
  rfl

include hd in
omit [IsTopologicalGroup G] in
theorem pathOperator_one (a : A) :
    pathOperator F hD d 1 a = (embedding F hD d).comp
      ((repValue F hD a).comp (coembedding F hD d hd)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change homotopyColumn F hD d 1 a (rowOperator F hD d 1 x) =
    embeddingValue F hD d (repValue F hD a (coembedding F hD d hd x))
  have h : Tendsto (fun N => homotopySum F hD d 1 a N (rowOperator F hD d 1 x)) atTop
      (𝓝 (homotopyColumn F hD d 1 a (rowOperator F hD d 1 x))) :=
    ((ContinuousLinearMap.apply ℂ (H).V (rowOperator F hD d 1 x)).continuous.tendsto _).comp
      (tendsto_homotopyColumn F hD d 1 a)
  refine tendsto_nhds_unique h
    ((tendsto_embeddingValue F hD d (repValue F hD a (coembedding F hD d hd x))).congr
      fun N => ?_)
  rw [homotopySum_apply, embeddingSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [homotopyTerm_one F hD d hd, inclusionE_repValue, inclusionE_coembedding]

end Bost.Amenable.HigsonKasparov.ProperExtension
