module

public import Bost.Amenable.HigsonKasparovProperOperator

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier

local instance compactOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance compactStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance compactAdjointableOrder : PartialOrder (stinespring F hD).adjointable :=
  CStarAlgebra.spectralOrder _
local instance compactAdjointableStarOrder : StarOrderedRing (stinespring F hD).adjointable :=
  CStarAlgebra.spectralOrderedRing _

structure Approximable (Y : (stinespring F hD).adjointable) : Prop where
  compact : Y ∈ (stinespring F hD).compactClosedStarIdeal.ideal
  tendsto : Tendsto (fun N => rep F hD (d.unit N) * Y) atTop (𝓝 Y)

omit [IsTopologicalGroup G] in
theorem Approximable.add {Y Z : (stinespring F hD).adjointable} (hY : Approximable F hD d Y)
    (hZ : Approximable F hD d Z) : Approximable F hD d (Y + Z) :=
  ⟨(stinespring F hD).compactClosedStarIdeal.ideal.add_mem hY.compact hZ.compact, by
    simp only [mul_add]
    exact hY.tendsto.add hZ.tendsto⟩

omit [IsTopologicalGroup G] in
theorem Approximable.sub {Y Z : (stinespring F hD).adjointable} (hY : Approximable F hD d Y)
    (hZ : Approximable F hD d Z) : Approximable F hD d (Y - Z) :=
  ⟨(stinespring F hD).compactClosedStarIdeal.ideal.sub_mem hY.compact hZ.compact, by
    simp only [mul_sub]
    exact hY.tendsto.sub hZ.tendsto⟩

omit [IsTopologicalGroup G] in
theorem Approximable.mul_right {Y : (stinespring F hD).adjointable} (hY : Approximable F hD d Y)
    (Z : (stinespring F hD).adjointable) : Approximable F hD d (Y * Z) :=
  ⟨(stinespring F hD).compactClosedStarIdeal.ideal.mul_mem_right _ _ hY.compact, by
    simp only [← mul_assoc]
    exact hY.tendsto.mul_const Z⟩

omit [IsTopologicalGroup G] in
theorem approximable_rep_mul (a : A) {Y : (stinespring F hD).adjointable}
    (hY : Y ∈ (stinespring F hD).compactClosedStarIdeal.ideal) :
    Approximable F hD d (rep F hD a * Y) := by
  refine ⟨(stinespring F hD).compactClosedStarIdeal.ideal.mul_mem_left _ _ hY, ?_⟩
  have h := (((continuous_rep F hD).tendsto _).comp (d.tendsto_left a)).mul_const Y
  refine h.congr fun N => ?_
  change rep F hD (d.unit N * a) * Y = _
  rw [map_mul, mul_assoc]

variable (τ : ExtensionLift P E)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart E)

include τ hL in
theorem commutator_compact (h : CrossedElement P) :
    baseProjector F hD * leftAdjointable F hD h -
      leftAdjointable F hD h * baseProjector F hD ∈
        (stinespring F hD).compactClosedStarIdeal.ideal :=
  commutator_left_compact F hD τ hL h

include τ hL in
theorem leftTerm_compact (g : G) (a : A) (n : ℕ) :
    leftTerm (frameLeft F hD d g) (baseProjector F hD) (rep F hD a) n ∈
      (stinespring F hD).compactClosedStarIdeal.ideal := by
  refine (stinespring F hD).compactClosedStarIdeal.ideal.mul_mem_left _ _ ?_
  rw [frameLeft_star]
  exact commutator_compact F hD τ hL _

include τ hL in
theorem rightTerm_compact (g : G) (a : A) (n : ℕ) :
    rightTerm (frameLeft F hD d g) (baseProjector F hD) (rep F hD a) n ∈
      (stinespring F hD).compactClosedStarIdeal.ideal := by
  refine (stinespring F hD).compactClosedStarIdeal.ideal.mul_mem_left _ _ ?_
  rw [frameLeft_star, rep_eq, leftAdjointable_mul]
  exact commutator_compact F hD τ hL _

include τ hL in
theorem leftSeries_compact (g : G) (a : A) :
    leftSeries F hD d g a ∈ (stinespring F hD).compactClosedStarIdeal.ideal :=
  (stinespring F hD).compactClosedStarIdeal.isClosed.mem_of_tendsto
    (summable_left F hD d g a).hasSum (Eventually.of_forall fun _ =>
      (stinespring F hD).compactClosedStarIdeal.ideal.finsetSum_mem _ _ fun n _ =>
        leftTerm_compact F hD d τ hL g a n)

include τ hL in
theorem rightSeries_compact (g : G) (a : A) :
    rightSeries F hD d g a ∈ (stinespring F hD).compactClosedStarIdeal.ideal :=
  (stinespring F hD).compactClosedStarIdeal.isClosed.mem_of_tendsto
    (summable_right F hD d g a).hasSum (Eventually.of_forall fun _ =>
      (stinespring F hD).compactClosedStarIdeal.ideal.finsetSum_mem _ _ fun n _ =>
        rightTerm_compact F hD d τ hL g a n)

omit [IsTopologicalGroup G] in
theorem leftSeries_sub (g : G) (a b : A) :
    leftSeries F hD d g (a - b) = leftSeries F hD d g a - leftSeries F hD d g b := by
  unfold leftSeries
  rw [← (summable_left F hD d g a).tsum_sub (summable_left F hD d g b)]
  refine tsum_congr fun n => ?_
  unfold leftTerm
  rw [map_sub, sub_mul, sub_mul]

omit [IsTopologicalGroup G] in
theorem leftSeries_mul (g : G) (b a : A) :
    leftSeries F hD d g (b * a) = rep F hD b * leftSeries F hD d g a := by
  unfold leftSeries
  rw [← (summable_left F hD d g a).tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold leftTerm
  rw [map_mul]
  simp only [mul_assoc]

omit [IsTopologicalGroup G] in
theorem norm_leftSeries_le (g : G) (a : A) : ‖leftSeries F hD d g a‖ ≤ 2 * ‖a‖ :=
  (norm_tsum_leftTerm (rowFrame F hD d g) _ (baseProjector_star F hD) (baseProjector_mul F hD) _
    (summable_left F hD d g a)).trans
      (mul_le_mul_of_nonneg_left (norm_rep_le F hD a) (by norm_num))

include τ hL in
theorem approximable_leftSeries (g : G) (a : A) :
    Approximable F hD d (leftSeries F hD d g a) := by
  refine ⟨leftSeries_compact F hD d τ hL g a, ?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h := ((tendsto_iff_norm_sub_tendsto_zero.mp (d.tendsto_left a)).const_mul 2)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h
  rw [← leftSeries_mul, ← leftSeries_sub]
  exact norm_leftSeries_le F hD d g _

omit [IsTopologicalGroup G] in
theorem tendsto_rep_frameLeft (g : G) (n : ℕ) :
    Tendsto (fun N => rep F hD (d.unit N) * frameLeft F hD d g n) atTop
      (𝓝 (frameLeft F hD d g n)) := by
  have hc : Continuous (leftLinear F hD g) :=
    AddMonoidHomClass.continuous_of_bound (leftLinear F hD g) 1 fun a => by
      rw [one_mul]
      exact norm_leftAdjointable_le F hD ⟨g, a⟩
  have h := (hc.tendsto _).comp (d.tendsto_left (P.obj.alg.action g (d.vector n)))
  refine h.congr fun N => ?_
  change leftAdjointable F hD ⟨g, d.unit N * P.obj.alg.action g (d.vector n)⟩ = _
  rw [rep_eq, frameLeft, leftAdjointable_mul]
  congr 1
  unfold CrossedElement.mul
  rw [P.obj.alg.action.one_apply, one_mul]

omit [IsTopologicalGroup G] in
theorem tendsto_rep_hasSum {f : ℕ → (stinespring F hD).adjointable}
    {s : (stinespring F hD).adjointable} (hs : HasSum f s)
    (hf : ∀ n, Tendsto (fun N => rep F hD (d.unit N) * f n) atTop (𝓝 (f n))) :
    Tendsto (fun N => rep F hD (d.unit N) * s) atTop (𝓝 s) := by
  have hn (N : ℕ) : ‖rep F hD (d.unit N)‖ ≤ 1 :=
    (norm_rep_le F hD _).trans (d.norm_unit_le N)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.mp hs.tendsto_sum_nat (ε / 3) (by positivity))
  have h0 := ht t le_rfl
  have h1 : Tendsto (fun N => rep F hD (d.unit N) * ∑ n ∈ Finset.range t, f n) atTop
      (𝓝 (∑ n ∈ Finset.range t, f n)) := by
    simp only [Finset.mul_sum]
    exact tendsto_finsetSum _ fun n _ => hf n
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 (ε / 3) (by positivity)
  refine ⟨N, fun n hn' => ?_⟩
  set S := ∑ n ∈ Finset.range t, f n with hS
  have h2 : dist (rep F hD (d.unit n) * s) (rep F hD (d.unit n) * S) ≤ dist S s := by
    rw [dist_eq_norm, ← mul_sub, dist_comm, dist_eq_norm]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hn n) (norm_nonneg _)).trans_eq
      (one_mul _))
  have h3 := hN n hn'
  have h4 := dist_triangle4 (rep F hD (d.unit n) * s) (rep F hD (d.unit n) * S) S s
  linarith

include τ hL in
theorem approximable_rightSeries (g : G) (a : A) :
    Approximable F hD d (rightSeries F hD d g a) := by
  refine ⟨rightSeries_compact F hD d τ hL g a, ?_⟩
  refine tendsto_rep_hasSum F hD d (summable_right F hD d g a).hasSum fun n => ?_
  have h := (tendsto_rep_frameLeft F hD d g n).mul_const
    (baseProjector F hD * (star (frameLeft F hD d g n) * rep F hD a) -
      star (frameLeft F hD d g n) * rep F hD a * baseProjector F hD)
  refine h.congr fun N => ?_
  rw [mul_assoc]
  rfl

def compressed (N : ℕ) : ((stinespring F hD).V →L[ℂ] (stinespring F hD).V) →L[ℂ]
    ((essentialModule F hD).V →L[ℂ] (essentialModule F hD).V) :=
  LinearMap.mkContinuous
    { toFun := fun X => restrictOperator F hD
        ((rep F hD (d.unit N)).val.comp (X.comp (rep F hD (d.unit N)).val))
        fun _ _ => rep_mem F hD _ _
      map_add' := fun X Y => by
        refine ContinuousLinearMap.ext fun x => inclusionE_injective F hD ?_
        change (rep F hD (d.unit N)).val
            (X ((rep F hD (d.unit N)).val (inclusionE F hD x)) +
              Y ((rep F hD (d.unit N)).val (inclusionE F hD x))) = _
        rw [map_add]
        rfl
      map_smul' := fun r X => by
        refine ContinuousLinearMap.ext fun x => inclusionE_injective F hD ?_
        change (rep F hD (d.unit N)).val
            (r • X ((rep F hD (d.unit N)).val (inclusionE F hD x))) = _
        rw [map_smul]
        rfl }
    1 fun X => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun x => ?_
      have hn : ‖(rep F hD (d.unit N)).val‖ ≤ 1 :=
        (norm_rep_le F hD (d.unit N)).trans (d.norm_unit_le N)
      have h1 (m : (stinespring F hD).V) : ‖(rep F hD (d.unit N)).val m‖ ≤ ‖m‖ :=
        ((rep F hD (d.unit N)).val.le_opNorm m).trans
          ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (one_mul _))
      change ‖(rep F hD (d.unit N)).val (X ((rep F hD (d.unit N)).val (inclusionE F hD x)))‖ ≤ _
      refine (h1 _).trans ((X.le_opNorm _).trans ?_)
      exact mul_le_mul_of_nonneg_left (h1 _) (norm_nonneg X)

omit [IsTopologicalGroup G] in
theorem inclusionE_compressed (N : ℕ) (X : (stinespring F hD).V →L[ℂ] (stinespring F hD).V)
    (x : (essentialModule F hD).V) :
    inclusionE F hD (compressed F hD d N X x) =
      (rep F hD (d.unit N)).val (X ((rep F hD (d.unit N)).val (inclusionE F hD x))) := rfl

omit [IsTopologicalGroup G] in
theorem rep_unit_star (N : ℕ) : star (rep F hD (d.unit N)) = rep F hD (d.unit N) := by
  rw [← map_star, d.unit_star]

omit [IsTopologicalGroup G] in
theorem compressed_compact (N : ℕ) (T : (stinespring F hD).adjointable)
    (hT : T.val ∈ (stinespring F hD).compactOperators) :
    compressed F hD d N T.val ∈ (essentialModule F hD).compactOperators := by
  refine (stinespring F hD).mapsTo_compact (essentialModule F hD) (compressed F hD d N)
    (fun x y => ?_) hT
  have h : compressed F hD d N ((stinespring F hD).rankOne x y) =
      (essentialModule F hD).rankOne
        (mkE F hD ((rep F hD (d.unit N)).val x) (rep_mem F hD _ _))
        (mkE F hD ((rep F hD (d.unit N)).val y) (rep_mem F hD _ _)) := by
    refine ContinuousLinearMap.ext fun z => inclusionE_injective F hD ?_
    change (rep F hD (d.unit N)).val ((stinespring F hD).right
        ((stinespring F hD).inner y ((rep F hD (d.unit N)).val (inclusionE F hD z))) x) =
      (stinespring F hD).right ((stinespring F hD).inner
          ((rep F hD (d.unit N)).val y) (inclusionE F hD z))
        ((rep F hD (d.unit N)).val x)
    have h2 := (stinespring F hD).isAdjoint_star (rep F hD (d.unit N)) y (inclusionE F hD z)
    rw [rep_unit_star] at h2
    rw [adjointable_right, h2]
  rw [h]
  exact (essentialModule F hD).rankOne_mem_compact _ _

omit [IsTopologicalGroup G] in
theorem compact_of_restriction (T T' : (essentialModule F hD).adjointable)
    (hT : (essentialModule F hD).IsAdjoint T.val T'.val)
    {Y Y' : (stinespring F hD).adjointable} (hY : Approximable F hD d Y)
    (hY' : Approximable F hD d Y')
    (h : ∀ x, inclusionE F hD (T.val x) = Y.val (inclusionE F hD x))
    (h' : ∀ x, inclusionE F hD (T'.val x) = Y'.val (inclusionE F hD x)) :
    T.val ∈ (essentialModule F hD).compactOperators := by
  have hstar : star T = T' :=
    Subtype.ext (((essentialModule F hD).isAdjoint_star T).unique hT)
  let e (N : ℕ) := repE F hD (d.unit N)
  have hen (N : ℕ) : ‖e N‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le (repE F hD) _).trans (d.norm_unit_le N)
  have hes (N : ℕ) : star (e N) = e N := by
    change star (repE F hD (d.unit N)) = repE F hD (d.unit N)
    rw [← map_star, d.unit_star]
  have hb (S : (essentialModule F hD).adjointable) (Z : (stinespring F hD).adjointable)
      (hS : ∀ x, inclusionE F hD (S.val x) = Z.val (inclusionE F hD x)) (N : ℕ) :
      ‖e N * S - S‖ ≤ ‖rep F hD (d.unit N) * Z - Z‖ := by
    change ‖(e N * S - S).val‖ ≤ ‖(rep F hD (d.unit N) * Z - Z).val‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 : inclusionE F hD ((e N * S - S).val x) =
        (rep F hD (d.unit N) * Z - Z).val (inclusionE F hD x) := by
      change (rep F hD (d.unit N)).val (inclusionE F hD (S.val x)) - inclusionE F hD (S.val x) =
        (rep F hD (d.unit N)).val (Z.val (inclusionE F hD x)) - Z.val (inclusionE F hD x)
      rw [hS]
    rw [← norm_inclusionE F hD, h1]
    exact (rep F hD (d.unit N) * Z - Z).val.le_opNorm _
  have hlim : Tendsto (fun N => compressed F hD d N Y.val) atTop (𝓝 T.val) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hY.tendsto).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hY'.tendsto)
    rw [add_zero] at h0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h0
    have h1 : compressed F hD d N Y.val = (e N * T * e N).val := by
      refine ContinuousLinearMap.ext fun x => inclusionE_injective F hD ?_
      change (rep F hD (d.unit N)).val (Y.val (inclusionE F hD (repValue F hD (d.unit N) x))) =
        (rep F hD (d.unit N)).val (inclusionE F hD (T.val (repValue F hD (d.unit N) x)))
      rw [h]
    rw [h1]
    change ‖(e N * T * e N - T)‖ ≤ _
    have h2 : e N * T * e N - T = e N * (T * e N - T) + (e N * T - T) := by
      noncomm_ring
    have h3 : ‖T * e N - T‖ = ‖e N * T' - T'‖ := by
      rw [← norm_star, star_sub, star_mul, hes, hstar]
    have h4 : ‖e N * (T * e N - T)‖ ≤ ‖T * e N - T‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hen N) (norm_nonneg _)).trans_eq
        (one_mul _))
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm (‖rep F hD (d.unit N) * Y - Y‖)]
    exact add_le_add (h4.trans (h3.le.trans (hb T' Y' h' N))) (hb T Y h N)
  exact (essentialModule F hD).isClosed_compactOperators.mem_of_tendsto hlim
    (Eventually.of_forall fun N => compressed_compact F hD d N Y
      ((stinespring F hD).mem_compactIdeal _ |>.mp hY.compact))

include τ hL in
theorem commutator_proper_compact (a : A) :
    (repE F hD a * properAdjointable F hD d 1 -
      properAdjointable F hD d 1 * repE F hD a).val ∈
        (essentialModule F hD).compactOperators := by
  set X := properAdjointable F hD d 1 with hX
  have hstar : star (repE F hD a * X - X * repE F hD a) =
      X * repE F hD (star a) - repE F hD (star a) * X := by
    rw [star_sub, star_mul, star_mul, hX, properAdjointable_star, ← map_star]
  refine compact_of_restriction F hD d _ _
    (show (essentialModule F hD).IsAdjoint (repE F hD a * X - X * repE F hD a).val
        (X * repE F hD (star a) - repE F hD (star a) * X).val by
      rw [← hstar]
      exact (essentialModule F hD).isAdjoint_star _)
    (Approximable.sub F hD d (approximable_leftSeries F hD d τ hL 1 a)
      (approximable_rightSeries F hD d τ hL 1 a))
    (Approximable.sub F hD d (approximable_rightSeries F hD d τ hL 1 (star a))
      (approximable_leftSeries F hD d τ hL 1 (star a))) (fun x => ?_) (fun x => ?_)
  · change inclusionE F hD (repValue F hD a (properOperator F hD d 1 x)) -
        inclusionE F hD (properOperator F hD d 1 (repValue F hD a x)) = _
    rw [inclusionE_rep_proper, inclusionE_proper_rep]
    change (rep F hD a * baseProjector F hD).val _ + (leftSeries F hD d 1 a).val _ -
        ((rep F hD a * baseProjector F hD).val _ + (rightSeries F hD d 1 a).val _) =
      (leftSeries F hD d 1 a).val _ - (rightSeries F hD d 1 a).val _
    rw [add_sub_add_left_eq_sub]
  · change inclusionE F hD (properOperator F hD d 1 (repValue F hD (star a) x)) -
        inclusionE F hD (repValue F hD (star a) (properOperator F hD d 1 x)) = _
    rw [inclusionE_rep_proper, inclusionE_proper_rep]
    change (rep F hD (star a) * baseProjector F hD).val _ +
          (rightSeries F hD d 1 (star a)).val _ -
        ((rep F hD (star a) * baseProjector F hD).val _ +
          (leftSeries F hD d 1 (star a)).val _) =
      (rightSeries F hD d 1 (star a)).val _ - (leftSeries F hD d 1 (star a)).val _
    rw [add_sub_add_left_eq_sub]

include τ hL in
theorem translate_proper_compact (g : G) (a : A) :
    (repE F hD a * (properAdjointable F hD d g - properAdjointable F hD d 1)).val ∈
      (essentialModule F hD).compactOperators := by
  set X := properAdjointable F hD d g - properAdjointable F hD d 1 with hX
  have hstar : star (repE F hD a * X) = X * repE F hD (star a) := by
    rw [star_mul, hX, star_sub, properAdjointable_star, properAdjointable_star, ← map_star]
  refine compact_of_restriction F hD d _ _
    (show (essentialModule F hD).IsAdjoint (repE F hD a * X).val
        (X * repE F hD (star a)).val by
      rw [← hstar]
      exact (essentialModule F hD).isAdjoint_star _)
    (Approximable.sub F hD d (approximable_leftSeries F hD d τ hL g a)
      (approximable_leftSeries F hD d τ hL 1 a))
    (Approximable.sub F hD d (approximable_rightSeries F hD d τ hL g (star a))
      (approximable_rightSeries F hD d τ hL 1 (star a))) (fun x => ?_) (fun x => ?_)
  · change (rep F hD a).val (inclusionE F hD (properOperator F hD d g x) -
        inclusionE F hD (properOperator F hD d 1 x)) = _
    rw [map_sub]
    change inclusionE F hD (repValue F hD a (properOperator F hD d g x)) -
      inclusionE F hD (repValue F hD a (properOperator F hD d 1 x)) = _
    rw [inclusionE_rep_proper, inclusionE_rep_proper]
    change (rep F hD a * baseProjector F hD).val _ + (leftSeries F hD d g a).val _ -
        ((rep F hD a * baseProjector F hD).val _ + (leftSeries F hD d 1 a).val _) =
      (leftSeries F hD d g a).val _ - (leftSeries F hD d 1 a).val _
    rw [add_sub_add_left_eq_sub]
  · change inclusionE F hD (properOperator F hD d g (repValue F hD (star a) x)) -
        inclusionE F hD (properOperator F hD d 1 (repValue F hD (star a) x)) = _
    rw [inclusionE_proper_rep, inclusionE_proper_rep]
    change (rep F hD (star a) * baseProjector F hD).val _ +
          (rightSeries F hD d g (star a)).val _ -
        ((rep F hD (star a) * baseProjector F hD).val _ +
          (rightSeries F hD d 1 (star a)).val _) =
      (rightSeries F hD d g (star a)).val _ - (rightSeries F hD d 1 (star a)).val _
    rw [add_sub_add_left_eq_sub]

include τ hL in
theorem approximable_defect_left (b c : A) : Approximable F hD d
    ((rep F hD b * baseProjector F hD + leftSeries F hD d 1 b) *
        (rep F hD c * baseProjector F hD + leftSeries F hD d 1 c) -
      (rep F hD (b * c) * baseProjector F hD + leftSeries F hD d 1 (b * c))) := by
  set Q := baseProjector F hD with hQ
  have hQQ : Q * Q = Q := baseProjector_mul F hD
  have hcomm : Q * rep F hD c - rep F hD c * Q ∈
      (stinespring F hD).compactClosedStarIdeal.ideal :=
    commutator_compact F hD τ hL ⟨1, c⟩
  have he : (rep F hD b * Q + leftSeries F hD d 1 b) *
          (rep F hD c * Q + leftSeries F hD d 1 c) -
        (rep F hD (b * c) * Q + leftSeries F hD d 1 (b * c)) =
      rep F hD b * ((Q * rep F hD c - rep F hD c * Q) * Q) +
        rep F hD b * (Q * leftSeries F hD d 1 c) +
        leftSeries F hD d 1 b * (rep F hD c * Q) +
        leftSeries F hD d 1 b * leftSeries F hD d 1 c - leftSeries F hD d 1 (b * c) := by
    have h : rep F hD b * ((Q * rep F hD c - rep F hD c * Q) * Q) =
        rep F hD b * Q * (rep F hD c * Q) - rep F hD (b * c) * Q := by
      rw [sub_mul, mul_sub, map_mul]
      simp only [mul_assoc, hQQ]
    rw [h]
    simp only [mul_add, add_mul, mul_assoc]
    abel
  rw [he]
  have h1 := approximable_rep_mul F hD d b
    ((stinespring F hD).compactClosedStarIdeal.ideal.mul_mem_right
      ((Q * rep F hD c - rep F hD c * Q)) Q hcomm)
  have h2 := approximable_rep_mul F hD d b
    ((stinespring F hD).compactClosedStarIdeal.ideal.mul_mem_left Q _
      (leftSeries_compact F hD d τ hL 1 c))
  have h3 := Approximable.mul_right F hD d (approximable_leftSeries F hD d τ hL 1 b)
    (rep F hD c * Q)
  have h4 := Approximable.mul_right F hD d (approximable_leftSeries F hD d τ hL 1 b)
    (leftSeries F hD d 1 c)
  exact Approximable.sub F hD d (Approximable.add F hD d (Approximable.add F hD d
    (Approximable.add F hD d h1 h2) h3) h4) (approximable_leftSeries F hD d τ hL 1 (b * c))

include τ hL in
theorem approximable_defect_right (b c : A) : Approximable F hD d
    ((rep F hD b * baseProjector F hD + rightSeries F hD d 1 b) *
        (rep F hD c * baseProjector F hD + rightSeries F hD d 1 c) -
      (rep F hD (b * c) * baseProjector F hD + rightSeries F hD d 1 (b * c))) := by
  set Q := baseProjector F hD with hQ
  have hQQ : Q * Q = Q := baseProjector_mul F hD
  have hcomm : Q * rep F hD c - rep F hD c * Q ∈
      (stinespring F hD).compactClosedStarIdeal.ideal :=
    commutator_compact F hD τ hL ⟨1, c⟩
  have he : (rep F hD b * Q + rightSeries F hD d 1 b) *
          (rep F hD c * Q + rightSeries F hD d 1 c) -
        (rep F hD (b * c) * Q + rightSeries F hD d 1 (b * c)) =
      rep F hD b * ((Q * rep F hD c - rep F hD c * Q) * Q) +
        rep F hD b * (Q * rightSeries F hD d 1 c) +
        rightSeries F hD d 1 b * (rep F hD c * Q) +
        rightSeries F hD d 1 b * rightSeries F hD d 1 c - rightSeries F hD d 1 (b * c) := by
    have h : rep F hD b * ((Q * rep F hD c - rep F hD c * Q) * Q) =
        rep F hD b * Q * (rep F hD c * Q) - rep F hD (b * c) * Q := by
      rw [sub_mul, mul_sub, map_mul]
      simp only [mul_assoc, hQQ]
    rw [h]
    simp only [mul_add, add_mul, mul_assoc]
    abel
  rw [he]
  have h1 := approximable_rep_mul F hD d b
    ((stinespring F hD).compactClosedStarIdeal.ideal.mul_mem_right
      ((Q * rep F hD c - rep F hD c * Q)) Q hcomm)
  have h2 := approximable_rep_mul F hD d b
    ((stinespring F hD).compactClosedStarIdeal.ideal.mul_mem_left Q _
      (rightSeries_compact F hD d τ hL 1 c))
  have h3 := Approximable.mul_right F hD d (approximable_rightSeries F hD d τ hL 1 b)
    (rep F hD c * Q)
  have h4 := Approximable.mul_right F hD d (approximable_rightSeries F hD d τ hL 1 b)
    (rightSeries F hD d 1 c)
  exact Approximable.sub F hD d (Approximable.add F hD d (Approximable.add F hD d
    (Approximable.add F hD d h1 h2) h3) h4) (approximable_rightSeries F hD d τ hL 1 (b * c))

include τ hL in
theorem square_proper_compact (a : A) :
    (repE F hD a * (properAdjointable F hD d 1 * properAdjointable F hD d 1 -
      properAdjointable F hD d 1)).val ∈ (essentialModule F hD).compactOperators := by
  set X := properAdjointable F hD d 1 with hX
  have hXs : star X = X := properAdjointable_star F hD d 1
  let J := (essentialModule F hD).compactClosedStarIdeal
  have hprod (b c : A) : repE F hD (b * c) * (X * X - X) ∈ J.ideal := by
    have h1 : repE F hD b * (repE F hD c * X - X * repE F hD c) * X ∈ J.ideal :=
      J.ideal.mul_mem_right _ _ (J.ideal.mul_mem_left _ _
        (((essentialModule F hD).mem_compactIdeal _).mpr
          (commutator_proper_compact F hD d τ hL c)))
    have h2 : repE F hD b * X * (repE F hD c * X) - repE F hD (b * c) * X ∈ J.ideal := by
      refine ((essentialModule F hD).mem_compactIdeal _).mpr ?_
      have hstar : star (repE F hD b * X * (repE F hD c * X) - repE F hD (b * c) * X) =
          X * repE F hD (star c) * (X * repE F hD (star b)) -
            X * repE F hD (star c * star b) := by
        rw [star_sub, star_mul, star_mul, star_mul, star_mul, hXs, ← map_star, ← map_star,
          ← map_star, star_mul b c]
      have hr (y : A) (x : (essentialModule F hD).V) :
          inclusionE F hD (repValue F hD y (properOperator F hD d 1 x)) =
            (rep F hD y * baseProjector F hD + leftSeries F hD d 1 y).val
              (inclusionE F hD x) := inclusionE_rep_proper F hD d 1 y x
      have hl (y : A) (x : (essentialModule F hD).V) :
          inclusionE F hD (properOperator F hD d 1 (repValue F hD y x)) =
            (rep F hD y * baseProjector F hD + rightSeries F hD d 1 y).val
              (inclusionE F hD x) := inclusionE_proper_rep F hD d 1 y x
      refine compact_of_restriction F hD d _ _
        (show (essentialModule F hD).IsAdjoint
            (repE F hD b * X * (repE F hD c * X) - repE F hD (b * c) * X).val
            (X * repE F hD (star c) * (X * repE F hD (star b)) -
              X * repE F hD (star c * star b)).val by
          rw [← hstar]
          exact (essentialModule F hD).isAdjoint_star _)
        (approximable_defect_left F hD d τ hL b c)
        (approximable_defect_right F hD d τ hL (star c) (star b)) (fun x => ?_) (fun x => ?_)
      · change inclusionE F hD (repValue F hD b (properOperator F hD d 1
              (repValue F hD c (properOperator F hD d 1 x)))) -
            inclusionE F hD (repValue F hD (b * c) (properOperator F hD d 1 x)) = _
        rw [hr, hr, hr]
        rfl
      · change inclusionE F hD (properOperator F hD d 1 (repValue F hD (star c)
              (properOperator F hD d 1 (repValue F hD (star b) x)))) -
            inclusionE F hD (properOperator F hD d 1 (repValue F hD (star c * star b) x)) = _
        rw [hl, hl, hl]
        rfl
    have he : repE F hD (b * c) * (X * X - X) =
        repE F hD b * (repE F hD c * X - X * repE F hD c) * X +
          (repE F hD b * X * (repE F hD c * X) - repE F hD (b * c) * X) := by
      rw [map_mul]
      noncomm_ring
    rw [he]
    exact J.ideal.add_mem h1 h2
  have hlim : Tendsto (fun N => repE F hD (d.unit N * a) * (X * X - X)) atTop
      (𝓝 (repE F hD a * (X * X - X))) := by
    have hc : Continuous (repE F hD) :=
      AddMonoidHomClass.continuous_of_bound (repE F hD) 1 fun y => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le (repE F hD) y
    exact ((hc.tendsto _).comp (d.tendsto_left a)).mul_const _
  refine ((essentialModule F hD).mem_compactIdeal _).mp
    (J.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun N => ?_))
  have he : d.unit N * a = ∑ n ∈ Finset.range N, d.vector n * (d.vector n * a) := by
    rw [Frame.unit, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => mul_assoc _ _ _
  rw [he, map_sum, Finset.sum_mul]
  exact J.ideal.finsetSum_mem _ _ fun n _ => hprod _ _

end Bost.Amenable.HigsonKasparov.ProperExtension
