module

public import Bost.Amenable.HigsonKasparovEll2
public import Bost.Amenable.HigsonKasparovRotationRoots
public import Bost.Amenable.HigsonKasparovProperModule
public import Bost.Amenable.HigsonKasparovProjectionCompact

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

local instance columnOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance columnStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance unitizationOrder : PartialOrder (Unitization ℂ P.obj.alg.carrier) :=
  CStarAlgebra.spectralOrder _
local instance unitizationStarOrder : StarOrderedRing (Unitization ℂ P.obj.alg.carrier) :=
  CStarAlgebra.spectralOrderedRing _

def frameElement (n : ℕ) : U := (d.vector n : U)

omit [IsTopologicalGroup G] in
theorem frameElement_selfAdjoint (n : ℕ) : IsSelfAdjoint (frameElement d n) := by
  change star (d.vector n : U) = _
  rw [← Unitization.inr_star, d.selfAdjoint]
  rfl

omit [IsTopologicalGroup G] in
theorem frameElement_unit (N : ℕ) : Rotation.unit (frameElement d) N = (d.unit N : U) := by
  change _ = Unitization.inrNonUnitalAlgHom ℂ A (d.unit N)
  rw [Frame.unit, _root_.map_sum]
  exact Finset.sum_congr rfl fun m _ =>
    (_root_.map_mul (Unitization.inrNonUnitalAlgHom ℂ A) _ _).symm

omit [IsTopologicalGroup G] in
theorem frameElement_le (N : ℕ) : Rotation.unit (frameElement d) N ≤ 1 := by
  refine Rotation.unit_le_one _ (frameElement_selfAdjoint d) N ?_
  rw [frameElement_unit, Unitization.norm_inr]
  exact d.norm_le (Finset.range N)

def unitizedRep : U →⋆ₐ[ℂ] (M).adjointable := Unitization.starLift (rep F hD)

omit [IsTopologicalGroup G] in
theorem unitizedRep_inr (a : A) : unitizedRep F hD (a : U) = rep F hD a := by
  change algebraMap ℂ (M).adjointable (0 : ℂ) + rep F hD a = rep F hD a
  rw [map_zero, zero_add]

def rootOperator (t : I) (n : ℕ) : (M).adjointable :=
  unitizedRep F hD (Rotation.root (frameElement d) t n)

omit [IsTopologicalGroup G] in
theorem rootOperator_star (t : I) (n : ℕ) :
    star (rootOperator F hD d t n) = rootOperator F hD d t n := by
  rw [rootOperator, ← map_star, (Rotation.root_selfAdjoint _ t n).star_eq]

omit [IsTopologicalGroup G] in
theorem continuous_rootOperator (n : ℕ) : Continuous fun t : I => rootOperator F hD d t n := by
  have h : Continuous (unitizedRep F hD) :=
    AddMonoidHomClass.continuous_of_bound (unitizedRep F hD) 1 fun x => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le (unitizedRep F hD).toNonUnitalStarAlgHom x
  exact h.comp (Rotation.continuous_root _ (frameElement_selfAdjoint d) (frameElement_le d) n)

omit [IsTopologicalGroup G] in
theorem rootOperator_sum_bound (t : I) (s : Finset ℕ) (T : U) (y : (M).V)
    (h : ∑ n ∈ s, Rotation.root (frameElement d) t n * Rotation.root (frameElement d) t n ≤ T) :
    ∑ n ∈ s, (M).inner ((rootOperator F hD d t n).val y) ((rootOperator F hD d t n).val y) ≤
      (M).inner y ((unitizedRep F hD T).val y) := by
  obtain ⟨S, h1⟩ := Rotation.exists_add_square h
  have he : unitizedRep F hD T =
      (∑ n ∈ s, star (rootOperator F hD d t n) * rootOperator F hD d t n) +
        star (unitizedRep F hD S) * unitizedRep F hD S := by
    conv_lhs => rw [h1]
    rw [map_add, _root_.map_sum, map_mul, map_star]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by
      rw [rootOperator_star, _root_.map_mul]
      rfl
  have h2 (R : (M).adjointable) : (M).inner y ((star R * R).val y) =
      (M).inner (R.val y) (R.val y) :=
    ((M).isAdjoint_star R y (R.val y)).symm
  have h3 : (M).inner y ((unitizedRep F hD T).val y) =
      (∑ n ∈ s, (M).inner ((rootOperator F hD d t n).val y)
        ((rootOperator F hD d t n).val y)) +
      (M).inner ((unitizedRep F hD S).val y) ((unitizedRep F hD S).val y) := by
    rw [he]
    change (M).innerLinear y ((M).adjointable.val
      ((∑ n ∈ s, star (rootOperator F hD d t n) * rootOperator F hD d t n) +
        star (unitizedRep F hD S) * unitizedRep F hD S) y) = _
    rw [map_add, _root_.map_sum, _root_.add_apply, _root_.sum_apply, map_add, _root_.map_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ => h2 _) (h2 _)
  rw [h3]
  exact le_add_of_nonneg_right (inner_self_nonnegative _ _)

omit [IsTopologicalGroup G] in
theorem base_isometry_inner (x y : V) :
    (M).inner (baseIsometry F hD x) (baseIsometry F hD y) = E.hilbert.inner x y := by
  rw [base_adjoint, baseProjection_base]

omit [IsTopologicalGroup G] in
theorem base_projection_bound (y : (M).V) :
    E.hilbert.inner (baseProjection F hD y) (baseProjection F hD y) ≤ (M).inner y y := by
  set p := baseIsometry F hD (baseProjection F hD y) with hp
  have h1 : (M).inner y p = E.hilbert.inner (baseProjection F hD y) (baseProjection F hD y) :=
    base_adjoint' F hD _ _
  have h2 : (M).inner p y = E.hilbert.inner (baseProjection F hD y) (baseProjection F hD y) :=
    base_adjoint F hD _ _
  have h3 : (M).inner p p = E.hilbert.inner (baseProjection F hD y) (baseProjection F hD y) :=
    base_isometry_inner F hD _ _
  have h4 : (M).inner (y - p) (y - p) = (M).inner y y -
      E.hilbert.inner (baseProjection F hD y) (baseProjection F hD y) := by
    have h5 : (M).inner (y - p) y = (M).inner y y - (M).inner p y := by
      rw [← (M).inner_star, (M).inner_sub_right, star_sub, (M).inner_star, (M).inner_star]
    have h6 : (M).inner (y - p) p = (M).inner y p - (M).inner p p := by
      rw [← (M).inner_star, (M).inner_sub_right, star_sub, (M).inner_star, (M).inner_star]
    rw [(M).inner_sub_right, h5, h6, h1, h2, h3, sub_self, sub_zero]
  rw [← sub_nonneg, ← h4]
  exact inner_self_nonnegative _ _

def finiteColumn {W : Type*} [Zero W] (s : Finset ℕ) (f : ℕ → W) : ℕ →₀ W :=
  Finsupp.onFinset s (fun n => if n ∈ s then f n else 0) fun n h => by
    by_contra hn
    exact h (ite_eq_right hn)

omit [IsTopologicalGroup G] in
theorem finiteColumn_pair (W : HilbertModule.{0, u, max u v} ℂ D.alg.carrier) (s : Finset ℕ)
    (f g : ℕ → W.V) : ellPair W (finiteColumn s f) (finiteColumn s g) =
      ∑ n ∈ s, W.inner (f n) (g n) := by
  have h : (finiteColumn s g).support ⊆ s := Finsupp.support_onFinset_subset
  rw [ellPair_sum W _ _ s h]
  exact Finset.sum_congr rfl fun n hn => by
    change W.inner (if n ∈ s then f n else 0) (if n ∈ s then g n else 0) = _
    rw [ite_eq_left hn, ite_eq_left hn]

def rowLinear (t : I) : (ℕ →₀ V) →ₗ[ℂ] (M).V :=
  Finsupp.lsum ℂ fun n =>
    ((rootOperator F hD d t n).val.comp (baseIsometry F hD)).toLinearMap

omit [IsTopologicalGroup G] in
theorem rowLinear_sum (t : I) (x : ℕ →₀ V) (s : Finset ℕ) (h : x.support ⊆ s) :
    rowLinear F hD d t x =
      ∑ n ∈ s, (rootOperator F hD d t n).val (baseIsometry F hD (x n)) :=
  Finsupp.sum_of_support_subset x h _ fun n _ => map_zero
    (((rootOperator F hD d t n).val.comp (baseIsometry F hD)).toLinearMap)

omit [IsTopologicalGroup G] in
theorem norm_rowLinear_le (t : I) (x : ℕ →₀ V) :
    ‖rowLinear F hD d t x‖ ≤ 1 * ‖ellEmbed E.hilbert x‖ := by
  rw [one_mul]
  set v := rowLinear F hD d t x with hv
  let s := x.support
  let w := finiteColumn s fun n => baseIsometry F hD (x n)
  let z := finiteColumn s fun n => (rootOperator F hD d t n).val v
  have h1 : (M).inner v v = (ell M).inner (ellEmbed M w) (ellEmbed M z) := by
    rw [ellEmbed_inner, finiteColumn_pair]
    have h2 : v = ∑ n ∈ s, (rootOperator F hD d t n).val (baseIsometry F hD (x n)) :=
      rowLinear_sum F hD d t x s (subset_refl _)
    have h3 (q : (M).V) : (M).inner v q =
        ∑ n ∈ s, (M).inner (baseIsometry F hD (x n)) ((rootOperator F hD d t n).val q) := by
      have h4 : (M).inner q v = ∑ n ∈ s,
          (M).inner q ((rootOperator F hD d t n).val (baseIsometry F hD (x n))) := by
        rw [h2]
        exact _root_.map_sum ((M).innerLinear q) _ _
      rw [← (M).inner_star, h4, star_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [(M).inner_star]
      have h5 := (M).isAdjoint_star (rootOperator F hD d t n) (baseIsometry F hD (x n)) q
      rw [rootOperator_star] at h5
      exact h5
    exact h3 v
  have hw : ‖ellEmbed M w‖ = ‖ellEmbed E.hilbert x‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [ellEmbed_norm_sq, ellEmbed_norm_sq, finiteColumn_pair,
      ellPair_sum E.hilbert x x s (subset_refl _)]
    exact congrArg (‖·‖) (Finset.sum_congr rfl fun n _ => base_isometry_inner F hD _ _)
  have hz : ‖ellEmbed M z‖ ≤ ‖v‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    refine le_of_eq_of_le (ellEmbed_norm_sq M z) ?_
    rw [finiteColumn_pair]
    refine le_of_le_of_eq ?_ ((M).inner_norm v)
    refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
      (Finset.sum_nonneg fun n _ => inner_self_nonnegative _ _)
    have h := rootOperator_sum_bound F hD d t s 1 v
      (Rotation.sum_root_le _ (frameElement_selfAdjoint d) (frameElement_le d) t s)
    have h1 : (unitizedRep F hD 1).val v = v := by
      rw [map_one]
      rfl
    rwa [h1] at h
  have h2 : ‖v‖ ^ 2 ≤ ‖ellEmbed E.hilbert x‖ * ‖v‖ := by
    refine ((M).inner_norm v).symm.trans_le ?_
    rw [h1, ← hw]
    exact ((ell M).inner_bound _ _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  rw [sq] at h2
  exact le_of_mul_le_mul_right h2 h0

omit [IsTopologicalGroup G] in
theorem exists_rowOperator (t : I) : ∃ R : (ell E.hilbert).V →L[ℂ] (M).V,
    ∀ x, R (ellEmbed E.hilbert x) = rowLinear F hD d t x :=
  exists_extension_embed (ellData E.hilbert) (rowLinear F hD d t) 1
    (norm_rowLinear_le F hD d t)

def rowOperator (t : I) : (ell E.hilbert).V →L[ℂ] (M).V := (exists_rowOperator F hD d t).choose

omit [IsTopologicalGroup G] in
theorem rowOperator_embed (t : I) (x : ℕ →₀ V) :
    rowOperator F hD d t (ellEmbed E.hilbert x) = rowLinear F hD d t x :=
  (exists_rowOperator F hD d t).choose_spec x

omit [IsTopologicalGroup G] in
theorem norm_rowOperator_le (t : I) (x : (ell E.hilbert).V) :
    ‖rowOperator F hD d t x‖ ≤ ‖x‖ := by
  have h := (ellData E.hilbert).clm_ext
    (F := fun x => max (‖rowOperator F hD d t x‖ - ‖x‖) 0) (G := fun _ => (0 : ℝ))
    (((rowOperator F hD d t).continuous.norm.sub continuous_norm).max continuous_const)
    continuous_const fun y => by
      have h1 := rowOperator_embed F hD d t (y : ℕ →₀ E.hilbert.V)
      have h2 := norm_rowLinear_le F hD d t y
      exact max_eq_right (sub_nonpos.mpr ((congrArg norm h1).trans_le
        (h2.trans_eq (one_mul _))))
  have h1 := congrFun h x
  exact sub_nonpos.mp ((le_max_left _ _).trans h1.le)

end Bost.Amenable.HigsonKasparov.ProperExtension
