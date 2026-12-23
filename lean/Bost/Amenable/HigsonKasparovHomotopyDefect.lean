module

public import Bost.Amenable.HigsonKasparovHomotopyCompact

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

local instance defectOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance defectStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

variable (τ : ExtensionLift P E)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart E)

omit [IsTopologicalGroup G] in
theorem homotopyColumn_unitized (t : I) (a : A) (x : U) :
    homotopyColumn F hD d t (productUnit a x) =
      (homotopyColumn F hD d t a).comp (unitizedRep F hD x).val := by
  refine tendsto_nhds_unique (tendsto_homotopyColumn F hD d t (productUnit a x))
    ((((ContinuousLinearMap.compL ℂ (M).V (M).V (H).V).flip
      (unitizedRep F hD x).val).continuous.tendsto _ |>.comp
        (tendsto_homotopyColumn F hD d t a)).congr fun N => ?_)
  refine ContinuousLinearMap.ext fun y => ?_
  change homotopySum F hD d t a N ((unitizedRep F hD x).val y) =
    homotopySum F hD d t (productUnit a x) N y
  rw [homotopySum_apply, homotopySum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [homotopyTerm, homotopyTerm, ← rep_mul_unitized, ← mul_assoc]
  rfl

omit [IsTopologicalGroup G] in
theorem rowOperator_single (t : I) (n : ℕ) (z : V) :
    rowOperator F hD d t (ellSingle E.hilbert n z) =
      (rootOperator F hD d t n).val (baseIsometry F hD z) := by
  rw [ellSingle_apply, rowOperator_embed, rowLinear_sum F hD d t _ {n}
    Finsupp.support_single_subset, Finset.sum_singleton, Finsupp.single_eq_same]

def middleTerm (t : I) (e : A) (k : ℕ) : (M).adjointable :=
  rootOperator F hD d t k * baseProjector F hD * rootOperator F hD d t k * rep F hD e

omit [IsTopologicalGroup G] in
theorem rowOperator_homotopySum (t : I) (e : A) (N : ℕ) :
    (rowOperator F hD d t).comp (homotopySum F hD d t e N) =
      (∑ k ∈ Finset.range N, middleTerm F hD d t e k : (M).adjointable).val := by
  refine ContinuousLinearMap.ext fun y => ?_
  change rowOperator F hD d t (homotopySum F hD d t e N y) =
    (M).adjointable.val (∑ k ∈ Finset.range N, middleTerm F hD d t e k) y
  rw [homotopySum_apply, _root_.map_sum, _root_.map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rowOperator_single]
  rfl

omit [IsTopologicalGroup G] in
theorem sum_rootOperator_square (t : I) (N : ℕ) :
    ∑ k ∈ Finset.range N, rootOperator F hD d t k * rootOperator F hD d t k =
      1 - (((t : ℝ) : ℂ) ^ N) • (1 - rep F hD (d.unit N)) := by
  have h := congrArg (unitizedRep F hD) (Rotation.sum_root_square _
    (frameElement_selfAdjoint d) (frameElement_le d) t N)
  rw [_root_.map_sum, map_sub, map_one, map_smul, map_sub, map_one, frameElement_unit,
    unitizedRep_inr] at h
  refine (Finset.sum_congr rfl fun k _ => ?_).trans h
  exact (_root_.map_mul (unitizedRep F hD) _ _).symm

omit [IsTopologicalGroup G] in
theorem tendsto_weighted_product (t : I) (c e : A) :
    Tendsto (fun N => rep F hD c *
      (∑ k ∈ Finset.range N, rootOperator F hD d t k * rootOperator F hD d t k) *
        rep F hD e) atTop (𝓝 (rep F hD (c * e))) := by
  have h : Tendsto (fun N => (((t : ℝ) : ℂ) ^ N) • rep F hD (c * (e - d.unit N * e))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun N => c * (e - d.unit N * e)) atTop (𝓝 (c * (e - e))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (d.tendsto e))
    rw [sub_self, mul_zero] at h1
    have h2 := ((continuous_rep F hD).tendsto _).comp h1
    rw [map_zero] at h2
    refine squeeze_zero_norm (fun N => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h2)
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ t.2.1 t.2.2)
  have h3 := (tendsto_const_nhds (x := rep F hD (c * e))).sub h
  rw [sub_zero] at h3
  refine h3.congr fun N => ?_
  rw [sum_rootOperator_square, mul_sub c e, map_sub, map_mul, map_mul, map_mul]
  simp only [mul_sub, sub_mul, mul_one, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]

include τ hL in
theorem sandwiched_row_column_compact (t : I) (c e : A) :
    (rep F hD c).val.comp ((rowOperator F hD d t).comp (homotopyColumn F hD d t e)) -
      (baseProjector F hD * rep F hD (c * e)).val ∈ (M).compactOperators := by
  let J := (M).compactClosedStarIdeal
  let c' (k : ℕ) : A := productUnit c (Rotation.root (frameElement d) t k)
  let e' (k : ℕ) : A := unitProduct (Rotation.root (frameElement d) t k) e
  have hc (k : ℕ) : rep F hD c * rootOperator F hD d t k = rep F hD (c' k) :=
    rep_mul_unitized F hD c _
  have he (k : ℕ) : rootOperator F hD d t k * rep F hD e = rep F hD (e' k) :=
    unitized_mul_rep F hD _ e
  have h1 (k : ℕ) : rep F hD c * middleTerm F hD d t e k -
      baseProjector F hD * rep F hD (c' k * e' k) ∈ J.ideal := by
    have h2 := commutator_left_compact F hD τ hL ⟨1, c' k⟩
    have h3 : rep F hD c * middleTerm F hD d t e k -
          baseProjector F hD * rep F hD (c' k * e' k) =
        -((baseProjector F hD * rep F hD (c' k) - rep F hD (c' k) * baseProjector F hD) *
          rep F hD (e' k)) := by
      have h4 : rep F hD c * middleTerm F hD d t e k =
          rep F hD (c' k) * baseProjector F hD * rep F hD (e' k) := by
        rw [← hc, ← he]
        simp only [middleTerm, mul_assoc]
      rw [h4, map_mul]
      noncomm_ring
    rw [h3]
    exact neg_mem (J.ideal.mul_mem_right _ _ h2)
  have hN (N : ℕ) : (rep F hD c * (∑ k ∈ Finset.range N, middleTerm F hD d t e k) -
      baseProjector F hD * (rep F hD c *
        (∑ k ∈ Finset.range N, rootOperator F hD d t k * rootOperator F hD d t k) *
          rep F hD e)).val ∈ (M).compactOperators := by
    refine ((M).mem_compactIdeal _).mp ?_
    have h2 : rep F hD c * (∑ k ∈ Finset.range N, middleTerm F hD d t e k) -
          baseProjector F hD * (rep F hD c *
            (∑ k ∈ Finset.range N, rootOperator F hD d t k * rootOperator F hD d t k) *
              rep F hD e) =
        ∑ k ∈ Finset.range N, (rep F hD c * middleTerm F hD d t e k -
          baseProjector F hD * rep F hD (c' k * e' k)) := by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, ← hc, ← he]
      simp only [mul_assoc]
    rw [h2]
    exact sum_mem fun k _ => h1 k
  refine (M).isClosed_compactOperators.mem_of_tendsto (b := atTop)
    (f := fun N => (rep F hD c * (∑ k ∈ Finset.range N, middleTerm F hD d t e k) -
      baseProjector F hD * (rep F hD c *
        (∑ k ∈ Finset.range N, rootOperator F hD d t k * rootOperator F hD d t k) *
          rep F hD e)).val) ?_ (Eventually.of_forall hN)
  have h2 : Tendsto (fun N => (rowOperator F hD d t).comp (homotopySum F hD d t e N)) atTop
      (𝓝 ((rowOperator F hD d t).comp (homotopyColumn F hD d t e))) :=
    ((ContinuousLinearMap.compL ℂ (M).V (H).V (M).V (rowOperator F hD d t)).continuous.tendsto
      _).comp (tendsto_homotopyColumn F hD d t e)
  have h3 := ((ContinuousLinearMap.compL ℂ (M).V (M).V (M).V
    (rep F hD c).val).continuous.tendsto _).comp h2
  have h4 := (continuous_subtype_val.tendsto _).comp
    ((tendsto_const_nhds (x := baseProjector F hD)).mul (tendsto_weighted_product F hD d t c e))
  refine (h3.sub h4).congr fun N => ?_
  change (rep F hD c).val.comp ((rowOperator F hD d t).comp (homotopySum F hD d t e N)) - _ = _
  rw [rowOperator_homotopySum]
  rfl

include τ hL in
theorem entry_compact (t : I) (a b : A) (m n : ℕ) :
    (homotopyTerm F hD d t a m).comp
        (((rowOperator F hD d t).comp (homotopyColumn F hD d t b) - (rep F hD b).val).comp
          ((rootOperator F hD d t n).val.comp (baseIsometry F hD))) ∈
      E.hilbert.compactOperators := by
  set c := unitProduct (Rotation.root (frameElement d) t m) a with hc
  set e := productUnit b (Rotation.root (frameElement d) t n) with he
  have h1 := compact_sandwich (M) E.hilbert (baseProjection F hD) (baseProjection F hD)
    (baseIsometry F hD) (baseIsometry F hD) (fun x y => (base_adjoint' F hD y x).symm)
    (fun x y => (base_adjoint' F hD y x).symm) (sandwiched_row_column_compact F hD d τ hL t c e)
  refine (congrArg (· ∈ E.hilbert.compactOperators)
    (ContinuousLinearMap.ext fun z => ?_)).mp h1
  have h2 : rootOperator F hD d t m * rep F hD a = rep F hD c := unitized_mul_rep F hD _ a
  have h3 : rep F hD b * rootOperator F hD d t n = rep F hD e := rep_mul_unitized F hD b _
  have h4 : homotopyColumn F hD d t e =
      (homotopyColumn F hD d t b).comp (rootOperator F hD d t n).val :=
    homotopyColumn_unitized F hD d t b _
  have h5 (w : (M).V) : baseProjection F hD ((baseProjector F hD).val w) =
      baseProjection F hD w := by
    rw [baseProjector_apply, baseProjection_base]
  change baseProjection F hD ((rep F hD c).val (rowOperator F hD d t
      (homotopyColumn F hD d t e (baseIsometry F hD z))) -
        (baseProjector F hD).val ((rep F hD (c * e)).val (baseIsometry F hD z))) =
    homotopyTerm F hD d t a m
      (rowOperator F hD d t (homotopyColumn F hD d t b
          ((rootOperator F hD d t n).val (baseIsometry F hD z))) -
        (rep F hD b).val ((rootOperator F hD d t n).val (baseIsometry F hD z)))
  rw [homotopyTerm, h2, h4, map_sub, h5, map_mul]
  change _ - baseProjection F hD ((rep F hD c).val ((rep F hD e).val (baseIsometry F hD z))) = _
  rw [← h3]
  exact ((map_sub ((baseProjection F hD).comp (rep F hD c).val) _ _).trans rfl).symm

include τ hL in
theorem path_multiplicative_compact (t : I) (a b : A) :
    (pathOperator F hD d t a).comp (pathOperator F hD d t b) -
      pathOperator F hD d t (a * b) ∈ (H).compactOperators := by
  set X := (pathOperator F hD d t a).comp (pathOperator F hD d t b) -
    pathOperator F hD d t (a * b) with hX
  have h1 : X = (homotopyColumn F hD d t a).comp
      (((rowOperator F hD d t).comp (homotopyColumn F hD d t b) - (rep F hD b).val).comp
        (rowOperator F hD d t)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change homotopyColumn F hD d t a (rowOperator F hD d t
        (homotopyColumn F hD d t b (rowOperator F hD d t x))) -
          homotopyColumn F hD d t (a * b) (rowOperator F hD d t x) =
      homotopyColumn F hD d t a (rowOperator F hD d t
        (homotopyColumn F hD d t b (rowOperator F hD d t x)) -
          (rep F hD b).val (rowOperator F hD d t x))
    rw [homotopyColumn_mul, map_sub]
    rfl
  have h2 (m n : ℕ) : (ellSingle E.hilbert m).comp
      (((ellCoordinate E.hilbert m).comp (X.comp (ellSingle E.hilbert n))).comp
        (ellCoordinate E.hilbert n)) ∈ (H).compactOperators := by
    refine compact_sandwich E.hilbert (H) (ellSingle E.hilbert m) (ellSingle E.hilbert n)
      (ellCoordinate E.hilbert m) (ellCoordinate E.hilbert n)
      (fun x y => ellSingle_inner _ _ _ _) (fun x y => ellSingle_inner _ _ _ _) ?_
    have h3 : (ellCoordinate E.hilbert m).comp (X.comp (ellSingle E.hilbert n)) =
        (homotopyTerm F hD d t a m).comp
          (((rowOperator F hD d t).comp (homotopyColumn F hD d t b) - (rep F hD b).val).comp
            ((rootOperator F hD d t n).val.comp (baseIsometry F hD))) := by
      refine ContinuousLinearMap.ext fun z => ?_
      rw [h1]
      change ellCoordinate E.hilbert m (homotopyColumn F hD d t a
        (((rowOperator F hD d t).comp (homotopyColumn F hD d t b) - (rep F hD b).val)
          (rowOperator F hD d t (ellSingle E.hilbert n z)))) = _
      rw [ellCoordinate_column, rowOperator_single]
      rfl
    rw [h3]
    exact entry_compact F hD d τ hL t a b m n
  have h3 (M' N : ℕ) : (cut (E := E) M').comp (X.comp (cut (E := E) N)) ∈
      (H).compactOperators := by
    have h4 : (cut (E := E) M').comp (X.comp (cut (E := E) N)) =
        ∑ m ∈ Finset.range M', ∑ n ∈ Finset.range N, (ellSingle E.hilbert m).comp
          (((ellCoordinate E.hilbert m).comp (X.comp (ellSingle E.hilbert n))).comp
            (ellCoordinate E.hilbert n)) := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp only [cut, ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.map_sum]
      exact Finset.sum_comm
    rw [h4]
    exact sum_mem fun m _ => sum_mem fun n _ => h2 m n
  have h4 : Tendsto (fun N => X.comp (cut (E := E) N)) atTop (𝓝 X) := by
    have h5 := ((ContinuousLinearMap.compL ℂ (H).V (H).V (H).V
      (pathOperator F hD d t a)).continuous.tendsto _).comp (tendsto_path_cut F hD d t b)
    refine (h5.sub (tendsto_path_cut F hD d t (a * b))).congr fun N => ?_
    rw [hX, ContinuousLinearMap.sub_comp]
    rfl
  have h5 : Tendsto (fun N => (cut (E := E) N).comp X) atTop (𝓝 X) := by
    have h6 := ((ContinuousLinearMap.compL ℂ (H).V (H).V (H).V).flip
      (pathOperator F hD d t b)).continuous.tendsto _ |>.comp (tendsto_cut_path F hD d t a)
    refine (h6.sub (tendsto_cut_path F hD d t (a * b))).congr fun N => ?_
    rw [hX, ContinuousLinearMap.comp_sub]
    rfl
  refine (H).isClosed_compactOperators.mem_of_tendsto h5 (Eventually.of_forall fun M' => ?_)
  refine (H).isClosed_compactOperators.mem_of_tendsto
    (((ContinuousLinearMap.compL ℂ (H).V (H).V (H).V (cut (E := E) M')).continuous.tendsto _).comp
      h4) (Eventually.of_forall fun N => h3 M' N)

end Bost.Amenable.HigsonKasparov.ProperExtension
