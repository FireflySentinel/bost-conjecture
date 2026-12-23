module

public import Bost.Amenable.HigsonKasparovHomotopyPath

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
local notation "V" => E.hilbert.V
local notation "M" => stinespring F hD
local notation "H" => ell E.hilbert

local instance homotopyOpOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance homotopyOpStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
theorem homotopyColumn_inner (t : I) (a : A) (y : (M).V) (x : (H).V) :
    (H).inner (homotopyColumn F hD d t a y) x =
      (M).inner y ((rep F hD (star a)).val (rowOperator F hD d t x)) := by
  have hl : Continuous fun x => (H).inner (homotopyColumn F hD d t a y) x :=
    ((H).innerCLM _).continuous
  have hr : Continuous fun x => (M).inner y ((rep F hD (star a)).val (rowOperator F hD d t x)) :=
    ((M).innerCLM y).continuous.comp
      ((rep F hD (star a)).val.continuous.comp (rowOperator F hD d t).continuous)
  refine congrFun ((ellData E.hilbert).clm_ext hl hr fun z => ?_) x
  let z' : ℕ →₀ E.hilbert.V := z
  change (H).inner (homotopyColumn F hD d t a y) (ellEmbed E.hilbert z') =
    (M).inner y ((rep F hD (star a)).val (rowOperator F hD d t (ellEmbed E.hilbert z')))
  rw [rowOperator_embed]
  have hlim : Tendsto (fun N => (H).inner (homotopySum F hD d t a N y) (ellEmbed E.hilbert z'))
      atTop (𝓝 ((H).inner (homotopyColumn F hD d t a y) (ellEmbed E.hilbert z'))) :=
    (((H).continuous_inner_left _).tendsto _).comp
      ((((ContinuousLinearMap.apply ℂ (H).V y).continuous.tendsto _).comp
        (tendsto_homotopyColumn F hD d t a)))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  obtain ⟨N0, hN0⟩ := z'.support.exists_nat_subset_range
  filter_upwards [eventually_ge_atTop N0] with N hN
  have hs : z'.support ⊆ Finset.range N := hN0.trans (Finset.range_mono hN)
  symm
  have h1 (n : ℕ) : (H).inner (ellSingle E.hilbert n (homotopyTerm F hD d t a n y))
        (ellEmbed E.hilbert z') =
      (M).inner y ((rep F hD (star a)).val
        ((rootOperator F hD d t n).val (baseIsometry F hD (z' n)))) := by
    rw [ellSingle_inner, ellCoordinate_embed]
    change E.hilbert.inner (baseProjection F hD
      ((rootOperator F hD d t n * rep F hD a).val y)) (z' n) = _
    rw [← base_adjoint']
    have h2 := (M).isAdjoint_star (rootOperator F hD d t n * rep F hD a) y
      (baseIsometry F hD (z' n))
    rw [star_mul, rootOperator_star, ← map_star] at h2
    exact h2
  rw [homotopySum_apply]
  have h2 (w : (H).V) : (H).inner (∑ n ∈ Finset.range N,
        ellSingle E.hilbert n (homotopyTerm F hD d t a n y)) w =
      ∑ n ∈ Finset.range N,
        (H).inner (ellSingle E.hilbert n (homotopyTerm F hD d t a n y)) w := by
    rw [← (H).inner_star]
    have h3 := _root_.map_sum ((H).innerLinear w)
      (fun n => ellSingle E.hilbert n (homotopyTerm F hD d t a n y)) (Finset.range N)
    change star ((H).innerLinear w (∑ n ∈ Finset.range N, _)) = _
    rw [h3, star_sum]
    exact Finset.sum_congr rfl fun n _ => (H).inner_star _ _
  rw [h2, rowLinear_sum F hD d t z' _ hs, _root_.map_sum]
  refine (Finset.sum_congr rfl fun n _ => h1 n).trans ?_
  exact (_root_.map_sum ((M).innerLinear y) _ _).symm

def pathOperator (t : I) (a : A) : (H).V →L[ℂ] (H).V :=
  (homotopyColumn F hD d t a).comp (rowOperator F hD d t)

omit [IsTopologicalGroup G] in
theorem rep_star_inner (a : A) (x y : (M).V) :
    (M).inner ((rep F hD a).val x) y = (M).inner x ((rep F hD (star a)).val y) := by
  have h := (M).isAdjoint_star (rep F hD a) x y
  rwa [← map_star] at h

omit [IsTopologicalGroup G] in
theorem pathOperator_adjoint (t : I) (a : A) :
    (H).IsAdjoint (pathOperator F hD d t a) (pathOperator F hD d t (star a)) := by
  intro x y
  change (H).inner (homotopyColumn F hD d t a (rowOperator F hD d t x)) y =
    (H).inner x (homotopyColumn F hD d t (star a) (rowOperator F hD d t y))
  rw [homotopyColumn_inner, ← (H).inner_star
    (homotopyColumn F hD d t (star a) (rowOperator F hD d t y)) x,
    homotopyColumn_inner, star_star, (M).inner_star, rep_star_inner]

def pathAdjointable (t : I) (a : A) : (H).adjointable :=
  ⟨pathOperator F hD d t a, pathOperator F hD d t (star a), pathOperator_adjoint F hD d t a⟩

omit [IsTopologicalGroup G] in
theorem pathAdjointable_star (t : I) (a : A) :
    star (pathAdjointable F hD d t a) = pathAdjointable F hD d t (star a) :=
  Subtype.ext (((H).isAdjoint_star (pathAdjointable F hD d t a)).unique
    (pathOperator_adjoint F hD d t a))

omit [IsTopologicalGroup G] in
theorem homotopyColumn_add (t : I) (a b : A) :
    homotopyColumn F hD d t (a + b) =
      homotopyColumn F hD d t a + homotopyColumn F hD d t b := by
  refine tendsto_nhds_unique (tendsto_homotopyColumn F hD d t (a + b))
    (((tendsto_homotopyColumn F hD d t a).add (tendsto_homotopyColumn F hD d t b)).congr
      fun N => ?_)
  simp only [homotopySum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [homotopyTerm, homotopyTerm, homotopyTerm, map_add, mul_add, ← ContinuousLinearMap.comp_add,
    ← ContinuousLinearMap.comp_add]
  rfl

omit [IsTopologicalGroup G] in
theorem homotopyColumn_smul (t : I) (r : ℂ) (a : A) :
    homotopyColumn F hD d t (r • a) = r • homotopyColumn F hD d t a := by
  refine tendsto_nhds_unique (tendsto_homotopyColumn F hD d t (r • a))
    (((tendsto_homotopyColumn F hD d t a).const_smul r).congr fun N => ?_)
  simp only [homotopySum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [homotopyTerm, homotopyTerm, map_smul, mul_smul_comm, ← ContinuousLinearMap.comp_smul,
    ← ContinuousLinearMap.comp_smul]
  rfl

def pathLinear (t : I) : A →ₗ[ℂ] (H).adjointable where
  toFun a := pathAdjointable F hD d t a
  map_add' a b := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    change homotopyColumn F hD d t (a + b) (rowOperator F hD d t x) =
      homotopyColumn F hD d t a (rowOperator F hD d t x) +
        homotopyColumn F hD d t b (rowOperator F hD d t x)
    rw [homotopyColumn_add]
    rfl
  map_smul' r a := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    change homotopyColumn F hD d t (r • a) (rowOperator F hD d t x) =
      r • homotopyColumn F hD d t a (rowOperator F hD d t x)
    rw [homotopyColumn_smul]
    rfl

omit [IsTopologicalGroup G] in
theorem norm_pathOperator_le (t : I) (a : A) : ‖pathOperator F hD d t a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact ((homotopyColumn F hD d t a).le_opNorm _).trans
    (mul_le_mul (norm_homotopyColumn_le F hD d t a) (norm_rowOperator_le F hD d t x)
      (norm_nonneg _) (norm_nonneg _))

omit [IsTopologicalGroup G] in
theorem homotopyColumn_mul (t : I) (a u : A) :
    homotopyColumn F hD d t (a * u) =
      (homotopyColumn F hD d t a).comp (rep F hD u).val := by
  refine tendsto_nhds_unique (tendsto_homotopyColumn F hD d t (a * u))
    ((((ContinuousLinearMap.compL ℂ (M).V (M).V (H).V).flip
      (rep F hD u).val).continuous.tendsto _ |>.comp
        (tendsto_homotopyColumn F hD d t a)).congr fun N => ?_)
  change (homotopySum F hD d t a N).comp (rep F hD u).val = homotopySum F hD d t (a * u) N
  refine ContinuousLinearMap.ext fun y => ?_
  change homotopySum F hD d t a N ((rep F hD u).val y) = homotopySum F hD d t (a * u) N y
  rw [homotopySum_apply, homotopySum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [homotopyTerm, homotopyTerm, map_mul, ← mul_assoc]
  rfl

omit [IsTopologicalGroup G] in
theorem norm_rep_row_sub (s t : I) (u : A) :
    ‖(rep F hD u).val.comp (rowOperator F hD d s) -
        (rep F hD u).val.comp (rowOperator F hD d t)‖ ≤
      ‖homotopyColumn F hD d s (star u) - homotopyColumn F hD d t (star u)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  set w := (rep F hD u).val (rowOperator F hD d s x) -
    (rep F hD u).val (rowOperator F hD d t x) with hw
  change ‖w‖ ≤ _
  set C := homotopyColumn F hD d s (star u) - homotopyColumn F hD d t (star u) with hC
  have h1 : (M).inner w w = (H).inner x (C w) := by
    have h2 (r : I) : (M).inner ((rep F hD u).val (rowOperator F hD d r x)) w =
        (H).inner x (homotopyColumn F hD d r (star u) w) := by
      rw [← (H).inner_star (homotopyColumn F hD d r (star u) w) x, homotopyColumn_inner,
        star_star, (M).inner_star, rep_star_inner]
    have h3 (p q : (M).V) : (M).inner (p - q) w = (M).inner p w - (M).inner q w := by
      rw [← (M).inner_star, (M).inner_sub_right, star_sub, (M).inner_star, (M).inner_star]
    refine (congrArg (fun q => (M).inner q w) hw).trans ?_
    rw [h3, h2, h2, ← (H).inner_sub_right]
    rfl
  have h4 : ‖w‖ ^ 2 ≤ (‖C‖ * ‖x‖) * ‖w‖ := by
    refine ((M).inner_norm w).symm.trans_le ?_
    rw [h1]
    refine ((H).inner_bound _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (C.le_opNorm w) (norm_nonneg x)).trans_eq (by ring)
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · rw [← h0]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [sq] at h4
  exact le_of_mul_le_mul_right h4 h0

omit [IsTopologicalGroup G] in
theorem continuous_rep_row (u : A) :
    Continuous fun t : I => (rep F hD u).val.comp (rowOperator F hD d t) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Tendsto (fun s : I => ‖homotopyColumn F hD d s (star u) -
      homotopyColumn F hD d t (star u)‖) (𝓝 t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((continuous_homotopyColumn F hD d (star u)).tendsto t)
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => norm_rep_row_sub F hD d s t u) h

omit [IsTopologicalGroup G] in
theorem continuous_pathOperator (a : A) : Continuous fun t : I => pathOperator F hD d t a := by
  have h1 (u : A) : Continuous fun t : I => pathOperator F hD d t (a * u) := by
    have h : Continuous fun t : I => (homotopyColumn F hD d t a).comp
        ((rep F hD u).val.comp (rowOperator F hD d t)) :=
      (continuous_homotopyColumn F hD d a).clm_comp (continuous_rep_row F hD d u)
    refine h.congr fun t => ?_
    rw [pathOperator, homotopyColumn_mul]
    rfl
  have h2 : Tendsto (fun N => a * d.unit N) atTop (𝓝 a) := by
    have h := (d.tendsto (star a)).star
    rw [star_star] at h
    refine h.congr fun N => ?_
    rw [star_mul, star_star]
    congr 1
    change star (d.unit N) = d.unit N
    rw [Frame.unit, star_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [star_mul, d.selfAdjoint]
  have h3 : TendstoUniformly (fun N (t : I) => pathOperator F hD d t (a * d.unit N))
      (fun t => pathOperator F hD d t a) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h4 := tendsto_iff_norm_sub_tendsto_zero.mp h2
    filter_upwards [h4.eventually_lt_const hε] with N hN t
    rw [dist_comm, dist_eq_norm]
    have h5 : pathOperator F hD d t (a * d.unit N) - pathOperator F hD d t a =
        pathOperator F hD d t (a * d.unit N - a) := by
      have h := congrArg Subtype.val (map_sub (pathLinear F hD d t) (a * d.unit N) a)
      exact h.symm
    rw [h5]
    exact (norm_pathOperator_le F hD d t _).trans_lt hN
  exact h3.continuous (Frequently.of_forall fun N => h1 _)

end Bost.Amenable.HigsonKasparov.ProperExtension
