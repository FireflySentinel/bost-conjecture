module

public import Bost.Amenable.HigsonKasparovHomotopyColumns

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

local instance pathOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance pathStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def homotopyTerm (t : I) (a : A) (n : ℕ) : (M).V →L[ℂ] V :=
  (baseProjection F hD).comp ((rootOperator F hD d t n * rep F hD a).val)

def homotopySum (t : I) (a : A) (N : ℕ) : (M).V →L[ℂ] (ell E.hilbert).V :=
  ∑ n ∈ Finset.range N, (ellSingle E.hilbert n).comp (homotopyTerm F hD d t a n)

omit [IsTopologicalGroup G] in
theorem homotopySum_apply (t : I) (a : A) (N : ℕ) (y : (M).V) :
    homotopySum F hD d t a N y =
      ∑ n ∈ Finset.range N, ellSingle E.hilbert n (homotopyTerm F hD d t a n y) := by
  rw [homotopySum, _root_.sum_apply]
  rfl

omit [IsTopologicalGroup G] in
theorem ellSingle_sum_norm_sq (s : Finset ℕ) (f : ℕ → V) :
    ‖∑ n ∈ s, ellSingle E.hilbert n (f n)‖ ^ 2 = ‖∑ n ∈ s, E.hilbert.inner (f n) (f n)‖ := by
  have h : ∑ n ∈ s, ellSingle E.hilbert n (f n) =
      ellEmbed E.hilbert (∑ n ∈ s, Finsupp.single n (f n)) := by
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun n _ => ellSingle_apply _ _ _
  have h1 (n : ℕ) (hn : n ∈ s) :
      (∑ m ∈ s, Finsupp.single m (f m)) n = f n := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem n hn]
    · exact Finsupp.single_eq_same
    · exact fun m _ hm => Finsupp.single_eq_of_ne (Ne.symm hm)
  have h2 : (∑ m ∈ s, Finsupp.single m (f m)).support ⊆ s := by
    intro n hn
    by_contra hns
    refine Finsupp.mem_support_iff.mp hn ?_
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun m hm =>
      Finsupp.single_eq_of_ne fun h => hns (h ▸ hm)
  rw [h, ellEmbed_norm_sq, ellPair_sum E.hilbert _ _ s h2]
  exact congrArg (‖·‖) (Finset.sum_congr rfl fun n hn => by rw [h1 n hn])

omit [IsTopologicalGroup G] in
theorem homotopyTerm_bound (t : I) (a : A) (s : Finset ℕ) (T : U) (y : (M).V)
    (h : ∑ n ∈ s, Rotation.root (frameElement d) t n * Rotation.root (frameElement d) t n ≤ T) :
    ‖∑ n ∈ s, ellSingle E.hilbert n (homotopyTerm F hD d t a n y)‖ ^ 2 ≤
      ‖(M).inner (rep F hD a |>.val y)
        ((unitizedRep F hD T).val ((rep F hD a).val y))‖ := by
  rw [ellSingle_sum_norm_sq]
  refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
    (Finset.sum_nonneg fun n _ => inner_self_nonnegative _ _)
  refine (Finset.sum_le_sum fun n _ => ?_).trans
    (rootOperator_sum_bound F hD d t s T ((rep F hD a).val y) h)
  exact base_projection_bound F hD _

omit [IsTopologicalGroup G] in
theorem norm_homotopySum_le (t : I) (a : A) (N : ℕ) (y : (M).V) :
    ‖homotopySum F hD d t a N y‖ ≤ ‖a‖ * ‖y‖ := by
  rw [homotopySum_apply]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).mp ?_
  refine (homotopyTerm_bound F hD d t a (Finset.range N) 1 y
    (Rotation.sum_root_le _ (frameElement_selfAdjoint d) (frameElement_le d) t _)).trans ?_
  have h1 : (unitizedRep F hD 1).val ((rep F hD a).val y) = (rep F hD a).val y := by
    rw [map_one]
    rfl
  have h2 : ‖(rep F hD a).val y‖ ≤ ‖a‖ * ‖y‖ :=
    ((rep F hD a).val.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (norm_rep_le F hD a) (norm_nonneg y))
  rw [h1, sq]
  exact ((M).inner_bound _ _).trans
    (mul_le_mul h2 h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

def homotopyError (a : A) (N : ℕ) : ℝ := ‖star a * a - star a * (d.unit N * a)‖

omit [IsTopologicalGroup G] in
theorem tendsto_homotopyError (a : A) : Tendsto (homotopyError d a) atTop (𝓝 0) := by
  have h : Tendsto (fun N => ‖star a * a - star a * (d.unit N * a)‖) atTop
      (𝓝 ‖star a * a - star a * a‖) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (d.tendsto a))).norm
  rwa [sub_self, norm_zero] at h

omit [IsTopologicalGroup G] in
theorem homotopySum_tail (t : I) (a : A) (N n m : ℕ) (hn : N ≤ n) (hm : n ≤ m) (y : (M).V) :
    ‖homotopySum F hD d t a m y - homotopySum F hD d t a n y‖ ^ 2 ≤
      homotopyError d a N * ‖y‖ ^ 2 := by
  have he : homotopySum F hD d t a m y - homotopySum F hD d t a n y =
      ∑ k ∈ Finset.Ico n m, ellSingle E.hilbert k (homotopyTerm F hD d t a k y) := by
    rw [homotopySum_apply, homotopySum_apply, Finset.sum_Ico_eq_sub _ hm]
  have hle : ∑ k ∈ Finset.Ico n m, Rotation.root (frameElement d) t k *
      Rotation.root (frameElement d) t k ≤ 1 - (d.unit N : U) := by
    have h := Rotation.sum_root_tail _ (frameElement_selfAdjoint d) (frameElement_le d) t N m
      (hn.trans hm)
    rw [frameElement_unit] at h
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_left hn) fun k _ _ => ?_).trans h
    rw [Rotation.root_square _ (frameElement_selfAdjoint d) (frameElement_le d)]
    exact Rotation.weight_nonneg _ (frameElement_selfAdjoint d) (frameElement_le d) t k
  rw [he]
  refine (homotopyTerm_bound F hD d t a _ _ y hle).trans ?_
  have h1 : (M).inner ((rep F hD a).val y)
        ((unitizedRep F hD (1 - (d.unit N : U))).val ((rep F hD a).val y)) =
      (M).inner y ((rep F hD (star a * a - star a * (d.unit N * a))).val y) := by
    have h2 : (unitizedRep F hD (1 - (d.unit N : U))).val ((rep F hD a).val y) =
        (rep F hD (a - d.unit N * a)).val y := by
      rw [map_sub, map_one, unitizedRep_inr, map_sub, map_mul]
      rfl
    have h3 (z : (M).V) : (M).inner ((rep F hD a).val y) z =
        (M).inner y ((rep F hD (star a)).val z) := by
      have h := (M).isAdjoint_star (rep F hD a) y z
      rwa [← map_star] at h
    have h4 : star a * a - star a * (d.unit N * a) = star a * (a - d.unit N * a) := by
      rw [mul_sub]
    rw [h2, h3, h4, map_mul]
    rfl
  rw [h1]
  refine ((M).inner_bound _ _).trans ?_
  have h2 := ((rep F hD (star a * a - star a * (d.unit N * a))).val.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (norm_rep_le F hD _) (norm_nonneg y))
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg y)).trans_eq ?_
  rw [homotopyError, sq]
  ring

omit [IsTopologicalGroup G] in
theorem norm_homotopySum_sub (t : I) (a : A) (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
    ‖homotopySum F hD d t a n - homotopySum F hD d t a m‖ ≤ Real.sqrt (homotopyError d a N) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
  have h (p q : ℕ) (hp : N ≤ p) (hpq : p ≤ q) :
      ‖homotopySum F hD d t a q y - homotopySum F hD d t a p y‖ ≤
        Real.sqrt (homotopyError d a N) * ‖y‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp ?_
    have h0 : 0 ≤ homotopyError d a N := norm_nonneg _
    rw [mul_pow, Real.sq_sqrt h0]
    exact homotopySum_tail F hD d t a N p q hp hpq y
  rw [_root_.sub_apply]
  rcases le_total n m with hnm | hmn
  · rw [norm_sub_rev]
    exact h n m hn hnm
  · exact h m n hm hmn

omit [IsTopologicalGroup G] in
theorem exists_homotopyColumn (t : I) (a : A) : ∃ C : (M).V →L[ℂ] (ell E.hilbert).V,
    Tendsto (homotopySum F hD d t a) atTop (𝓝 C) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0
    (fun N => Real.sqrt (homotopyError d a N)) (fun n m N hn hm => ?_) ?_)
  · rw [dist_eq_norm]
    exact norm_homotopySum_sub F hD d t a N n m hn hm
  · have h := (tendsto_homotopyError d a).sqrt
    rwa [Real.sqrt_zero] at h

def homotopyColumn (t : I) (a : A) : (M).V →L[ℂ] (ell E.hilbert).V := (exists_homotopyColumn F hD d t a).choose

omit [IsTopologicalGroup G] in
theorem tendsto_homotopyColumn (t : I) (a : A) :
    Tendsto (homotopySum F hD d t a) atTop (𝓝 (homotopyColumn F hD d t a)) :=
  (exists_homotopyColumn F hD d t a).choose_spec

omit [IsTopologicalGroup G] in
theorem norm_homotopyColumn_le (t : I) (a : A) : ‖homotopyColumn F hD d t a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  have h : Tendsto (fun N => ‖homotopySum F hD d t a N y‖) atTop (𝓝 ‖homotopyColumn F hD d t a y‖) :=
    (((ContinuousLinearMap.apply ℂ (ell E.hilbert).V y).continuous.tendsto _).comp
      (tendsto_homotopyColumn F hD d t a)).norm
  exact le_of_tendsto' h fun N => norm_homotopySum_le F hD d t a N y

omit [IsTopologicalGroup G] in
theorem norm_homotopySum_column (t : I) (a : A) (N : ℕ) :
    ‖homotopySum F hD d t a N - homotopyColumn F hD d t a‖ ≤ Real.sqrt (homotopyError d a N) := by
  have h : Tendsto (fun m => ‖homotopySum F hD d t a N - homotopySum F hD d t a m‖) atTop
      (𝓝 ‖homotopySum F hD d t a N - homotopyColumn F hD d t a‖) :=
    (tendsto_const_nhds.sub (tendsto_homotopyColumn F hD d t a)).norm
  exact le_of_tendsto h (eventually_atTop.mpr ⟨N, fun m hm =>
    norm_homotopySum_sub F hD d t a N N m le_rfl hm⟩)

omit [IsTopologicalGroup G] in
theorem continuous_homotopySum (a : A) (N : ℕ) :
    Continuous fun t : I => homotopySum F hD d t a N := by
  refine continuous_finsetSum _ fun n _ => ?_
  have h : Continuous fun t : I => (rootOperator F hD d t n * rep F hD a).val :=
    continuous_subtype_val.comp
      ((continuous_rootOperator F hD d n).mul continuous_const)
  exact continuous_const.clm_comp (continuous_const.clm_comp h)

omit [IsTopologicalGroup G] in
theorem continuous_homotopyColumn (a : A) : Continuous fun t : I => homotopyColumn F hD d t a := by
  have h : TendstoUniformly (fun N (t : I) => homotopySum F hD d t a N)
      (fun t => homotopyColumn F hD d t a) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h0 := (tendsto_homotopyError d a).sqrt
    rw [Real.sqrt_zero] at h0
    filter_upwards [h0.eventually_lt_const hε] with N hN t
    rw [dist_comm, dist_eq_norm]
    exact (norm_homotopySum_column F hD d t a N).trans_lt hN
  exact h.continuous (Frequently.of_forall fun N => continuous_homotopySum F hD d a N)

end Bost.Amenable.HigsonKasparov.ProperExtension
