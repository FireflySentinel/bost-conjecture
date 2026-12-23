module

public import Bost.LocallyCompact.HaarCompactNeumann
public import Bost.LocallyCompact.HaarReducedNormedAlgebra
public import Bost.Analytic.UnitizedAlgebraMap
public import Bost.Analytic.DenseMatrixInverse
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology WithLp
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact

set_option backward.isDefEq.respectTransparency false

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖)

local notation "B" => HaarCrossedProduct α μ
local notation "R" => reducedHaarSubalgebra α μ ρ hρ
local notation "U" => BanachUnitization 𝕜 B
local notation "W" => BanachUnitization 𝕜 R

local instance compactLiftReducedRing : NonUnitalNormedRing ↥R :=
  NonUnitalSubalgebra.nonUnitalNormedRing R

local instance compactLiftSourceUnitizedRing : Ring U :=
  WithLp.instUnitizationRing

local instance compactLiftUnitizedRing : Ring W :=
  WithLp.instUnitizationRing

local instance compactLiftUnitizedNormedRing : NormedRing W :=
  WithLp.instUnitizationNormedRing

def compactRegularUnitizedComparison : U →ₐ[𝕜] W :=
  unitizedComparison (regularHaarComparison α μ ρ hρ)

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem compactRegularUnitizedComparison_apply (z : U) :
    ofLp (compactRegularUnitizedComparison α μ ρ hρ z) =
      ⟨(ofLp z).fst, regularHaarComparison α μ ρ hρ (ofLp z).snd⟩ :=
  unitizedComparison_apply _ z

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem compactRegularUnitizedComparison_include (f : B) :
    compactRegularUnitizedComparison α μ ρ hρ (includeIdeal 𝕜 f) =
      includeIdeal 𝕜 (regularHaarComparison α μ ρ hρ f) :=
  unitizedComparison_include _ f

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem norm_compactRegularUnitizedComparison_le (x : U) :
    ‖compactRegularUnitizedComparison α μ ρ hρ x‖ ≤ ‖x‖ :=
  norm_unitizedComparison_le _ (norm_regularHaarComparison_le α μ ρ hρ) x

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem continuous_compactRegularUnitizedComparison : Continuous (compactRegularUnitizedComparison α μ ρ hρ) :=
  AddMonoidHomClass.continuous_of_bound (compactRegularUnitizedComparison α μ ρ hρ) 1 fun x =>
    (norm_compactRegularUnitizedComparison_le α μ ρ hρ x).trans_eq (one_mul _).symm

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem denseRange_compactRegularUnitizedComparison : DenseRange (compactRegularUnitizedComparison α μ ρ hρ) :=
  denseRange_unitizedComparison _ (denseRange_regularHaarComparison α μ ρ hρ)

def compactUnitizedHaarClass (c : 𝕜) (f : C(G, A)) : U :=
  toLp 1 ⟨c, compactHaarClass α μ f⟩

omit [IsScalarTower ℝ 𝕜 A] in
omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] in
private theorem compactHaarClass_add (f g : C(G, A)) :
    compactHaarClass α μ (f + g) = compactHaarClass α μ f + compactHaarClass α μ g :=
  map_add (ContinuousMap.toLp 1 μ 𝕜) f g

omit [IsScalarTower ℝ 𝕜 A] in
omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] in
private theorem compactHaarClass_smul (c : 𝕜) (f : C(G, A)) :
    compactHaarClass α μ (c • f) = c • compactHaarClass α μ f := map_smul (ContinuousMap.toLp 1 μ 𝕜) c f

omit [IsScalarTower ℝ 𝕜 A] in
omit [T2Space G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A]
    [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] in
private theorem compactHaarClass_neg (f : C(G, A)) :
    compactHaarClass α μ (-f) = -compactHaarClass α μ f := map_neg (ContinuousMap.toLp 1 μ 𝕜) f

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] in
private theorem compactUnitizedHaarClass_one_sub_mul (c d : 𝕜) (f k : C(G, A)) (hcd : c * d = 1) :
    1 - compactUnitizedHaarClass α μ c f * compactUnitizedHaarClass α μ d k =
      includeIdeal 𝕜 (compactHaarClass α μ (-(c • k + d • f + compactHaarConvolution α μ f k))) := by
  apply ofLp_injective 1
  apply Unitization.ext
  · change 1 - c * d = 0
    rw [hcd, sub_self]
  · change (0 : B) - (c • compactHaarClass α μ k + d • compactHaarClass α μ f +
      compactHaarClass α μ f * compactHaarClass α μ k) = _
    simp only [zero_sub, includeIdeal_second, compactHaarClass_neg, compactHaarClass_add, compactHaarClass_smul, compactHaarClass_mul]

omit [IsScalarTower ℝ 𝕜 A] in
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarRing A] [CStarRing A] in
theorem denseRange_regular_compactHaarClass :
    DenseRange (fun f : C(G, A) => regularHaarComparison α μ ρ hρ (compactHaarClass α μ f)) := by
  let f := regularHaarComparison α μ ρ hρ
  have hF : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun a =>
    (norm_regularHaarComparison_le α μ ρ hρ a).trans_eq (one_mul _).symm
  have hdense : DenseRange (compactHaarClass α μ) :=
    ContinuousMap.toLp_denseRange (p := 1) A μ 𝕜 (by norm_num)
  exact (denseRange_regularHaarComparison α μ ρ hρ).comp hdense hF

omit [μ.WeaklyRegular] in
include hstar hiso in
private theorem isUnit_compactRegular_one_sub_product (c d : 𝕜) (f k : C(G, A)) (hcd : c * d = 1)
    (hsmall : ‖1 - compactRegularUnitizedComparison α μ ρ hρ
        (compactUnitizedHaarClass α μ c f * compactUnitizedHaarClass α μ d k)‖ < 1) :
    IsUnit (compactUnitizedHaarClass α μ c f * compactUnitizedHaarClass α μ d k) := by
  let e := -(c • k + d • f + compactHaarConvolution α μ f k)
  let q := compactUnitizedHaarClass α μ c f * compactUnitizedHaarClass α μ d k
  let M := compactRegularUnitizedComparison α μ ρ hρ
  have he : 1 - q = includeIdeal 𝕜 (compactHaarClass α μ e) :=
    compactUnitizedHaarClass_one_sub_mul α μ c d f k hcd
  change ‖1 - M q‖ < 1 at hsmall
  have hE : ‖(haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ (compactHaarClass α μ e)‖ < 1 := by
    change ‖regularHaarComparison α μ ρ hρ (compactHaarClass α μ e)‖ < 1
    rwa [← includeIdeal_norm 𝕜, ← compactRegularUnitizedComparison_include, ← he, map_sub, map_one]
  change IsUnit q
  rw [← sub_sub_cancel (1 : U) q, he]
  exact isUnit_one_sub_compactHaarClass α μ ρ hρ hstar hiso e hE

private theorem norm_one_sub_approximate_products_lt_one {D : Type*} [NormedRing D]
    {x y b : D} (hx : x * b = 1) (hb : b * x = 1) (h : ‖x‖ * ‖y - b‖ < 1) :
    ‖1 - x * y‖ < 1 ∧ ‖1 - y * x‖ < 1 := by
  have hd : ‖x‖ * ‖b - y‖ < 1 := by rwa [norm_sub_rev b y]
  constructor
  · rw [← hx, ← mul_sub]
    exact (norm_mul_le x (b - y)).trans_lt hd
  · rw [← hb, ← sub_mul]
    apply (norm_mul_le (b - y) x).trans_lt
    rwa [mul_comm]

include hstar hiso in
theorem isUnit_compactUnitizedHaarClass_of_regular (c : 𝕜) (f : C(G, A))
    (h : IsUnit (compactRegularUnitizedComparison α μ ρ hρ (compactUnitizedHaarClass α μ c f))) :
    IsUnit (compactUnitizedHaarClass α μ c f) := by
  let q := compactUnitizedHaarClass α μ c f
  let M := compactRegularUnitizedComparison α μ ρ hρ
  obtain ⟨b, hbR, hbL⟩ := isUnit_iff_exists.mp h
  let d := (ofLp b).fst
  have hd : c * d = 1 := by
    have hb := congrArg (fun z : W => (ofLp z).fst) hbR
    simp only [WithLp.unitization_mul, Unitization.fst_mul, WithLp.unitization_ofLp_one,
      Unitization.fst_one, compactRegularUnitizedComparison_apply] at hb
    exact hb
  let δ := (‖M q‖ + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp
    (denseRange_regular_compactHaarClass α μ ρ hρ (ofLp b).snd) δ hδ
  let z := compactUnitizedHaarClass α μ d k
  have hz : ‖M z - b‖ < δ := by
    rw [WithLp.unitization_norm_def]
    change ‖(ofLp (M z)).fst - d‖ + ‖(ofLp (M z)).snd - (ofLp b).snd‖ < δ
    rw [show M = compactRegularUnitizedComparison α μ ρ hρ from rfl,
      compactRegularUnitizedComparison_apply]
    change ‖d - d‖ + ‖regularHaarComparison α μ ρ hρ (compactHaarClass α μ k) - (ofLp b).snd‖ < δ
    rw [sub_self, norm_zero, zero_add]
    let u := regularHaarComparison α μ ρ hρ (compactHaarClass α μ k)
    let v := (ofLp b).snd
    exact (dist_eq_norm u v).symm.trans_lt ((dist_comm u v).trans_lt hk)
  have hbound : ‖M q‖ * ‖M z - b‖ < 1 := calc
    _ ≤ (‖M q‖ + 1) * ‖M z - b‖ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg (M z - b))
    _ < (‖M q‖ + 1) * δ := mul_lt_mul_of_pos_left hz (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨hR, hL⟩ := norm_one_sub_approximate_products_lt_one hbR hbL hbound
  have huR := isUnit_compactRegular_one_sub_product α μ ρ hρ hstar hiso c d f k hd
    (by simpa only [map_mul] using hR)
  have huL := isUnit_compactRegular_one_sub_product α μ ρ hρ hstar hiso d c k f (by rw [mul_comm, hd])
    (by simpa only [map_mul] using hL)
  obtain ⟨w, hw⟩ := huR.exists_right_inv
  obtain ⟨v, hv⟩ := huL.exists_left_inv
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨z * w, by rw [← mul_assoc, hw]⟩,
    ⟨v * z, by rw [mul_assoc, hv]⟩⟩

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] in
private theorem unitizedHaar_mul_include (v : U) (f : C(G, A)) :
    v * includeIdeal 𝕜 (compactHaarClass α μ f) = includeIdeal 𝕜 (compactHaarClass α μ
      ((ofLp v).fst • f + compactHaarConvolutionLeft α μ (ofLp v).snd f)) := by
  apply ofLp_injective 1
  apply Unitization.ext
  · change (ofLp v).fst * 0 = 0
    exact mul_zero _
  · change (ofLp v).fst • compactHaarClass α μ f + (0 : 𝕜) • (ofLp v).snd +
      (ofLp v).snd * compactHaarClass α μ f = _
    rw [zero_smul, add_zero, includeIdeal_second, compactHaarClass_add, compactHaarClass_smul,
      compactHaarClass_mul_left]

omit [T2Space G] [StarRing A] [CStarRing A] [μ.InnerRegularCompactLTTop] [μ.WeaklyRegular] in
private theorem one_add_include_compactHaarClass (f : C(G, A)) :
    1 + includeIdeal 𝕜 (compactHaarClass α μ f) = compactUnitizedHaarClass α μ 1 f := by
  apply ofLp_injective 1
  apply Unitization.ext
  · exact add_zero (1 : 𝕜)
  · exact zero_add (compactHaarClass α μ f)

omit [T2Space G] [StarRing A] [CStarRing A] [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
    [μ.WeaklyRegular] in
private theorem isUnit_unitizedHaar_of_small_ideal (t : U) (c : 𝕜) (hc : c ≠ 0)
    (hfst : (ofLp t).fst = c) (hsnd : ‖(ofLp t).snd‖ < ‖c‖) : IsUnit t := by
  let a := -(c⁻¹ • (ofLp t).snd)
  have ha : ‖includeIdeal 𝕜 a‖ < 1 := by
    rw [includeIdeal_norm, show a = -(c⁻¹ • (ofLp t).snd) from rfl, norm_neg, norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hc)).mpr (by rwa [mul_one])
  have hprod : algebraMap 𝕜 U c * (1 - includeIdeal 𝕜 a) = t := by
    apply ofLp_injective 1
    apply Unitization.ext
    · change c * (1 - 0) = (ofLp t).fst
      rw [hfst, sub_zero, mul_one]
    · change c • ((0 : B) - a) + (1 - (0 : 𝕜)) • (0 : B) + 0 * (0 - a) = (ofLp t).snd
      rw [zero_mul, smul_zero, add_zero, add_zero, zero_sub, show a = -(c⁻¹ • (ofLp t).snd) from rfl,
        neg_neg, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [← hprod]
  exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap 𝕜 U)).mul (isUnit_one_sub_of_norm_lt_one ha)

include hstar hiso in
theorem isUnit_unitizedHaar_of_regular (x : U) :
    IsUnit (compactRegularUnitizedComparison α μ ρ hρ x) ↔ IsUnit x := by
  let M := compactRegularUnitizedComparison α μ ρ hρ
  refine ⟨fun hx => ?_, fun hx => hx.map M⟩
  let c := (ofLp x).fst
  have hc : c ≠ 0 := by
    have h := hx.map (scalarQuotient 𝕜 (I := R))
    rw [scalarQuotient_apply, compactRegularUnitizedComparison_apply] at h
    exact isUnit_iff_ne_zero.mp h
  have hdense : DenseRange (compactHaarClass α μ) :=
    ContinuousMap.toLp_denseRange (p := 1) A μ 𝕜 (by norm_num)
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp (hdense (ofLp x).snd) ‖c‖ (norm_pos_iff.mpr hc)
  let t := x - includeIdeal 𝕜 (compactHaarClass α μ f)
  have hts : ‖(ofLp t).snd‖ < ‖c‖ := by
    change ‖(ofLp x).snd - compactHaarClass α μ f‖ < ‖c‖
    exact (dist_eq_norm (ofLp x).snd (compactHaarClass α μ f)).symm.trans_lt hf
  have htf : (ofLp t).fst = c := sub_zero c
  obtain ⟨v, hvR, hvL⟩ := isUnit_iff_exists.mp (isUnit_unitizedHaar_of_small_ideal α μ t c hc htf hts)
  let g := (ofLp v).fst • f + compactHaarConvolutionLeft α μ (ofLp v).snd f
  have hg : v * x = compactUnitizedHaarClass α μ 1 g := calc
    _ = v * (t + includeIdeal 𝕜 (compactHaarClass α μ f)) := congrArg (v * ·) (sub_add_cancel _ _).symm
    _ = 1 + includeIdeal 𝕜 (compactHaarClass α μ g) := by rw [mul_add, hvL, unitizedHaar_mul_include]
    _ = _ := one_add_include_compactHaarClass α μ g
  have hv : IsUnit v := isUnit_iff_exists.mpr ⟨t, hvL, hvR⟩
  have hu : IsUnit (v * x) := by
    rw [hg]
    apply isUnit_compactUnitizedHaarClass_of_regular α μ ρ hρ hstar hiso
    rw [← hg, map_mul]
    exact (hv.map M).mul hx
  convert (isUnit_iff_exists.mpr ⟨v, hvR, hvL⟩ : IsUnit t).mul hu using 1
  rw [← mul_assoc, hvR, one_mul]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance compactLiftSourceMatrixMonoid : Monoid (Matrix ι ι U) :=
  (Matrix.instRing : Ring (Matrix ι ι U)).toSemiring.toMonoidWithZero.toMonoid

local instance compactLiftTargetMatrixMonoid : Monoid (Matrix ι ι W) :=
  (Matrix.instRing : Ring (Matrix ι ι W)).toSemiring.toMonoidWithZero.toMonoid

include hstar hiso in
theorem isUnit_matrix_unitizedHaar_of_regular (X : Matrix ι ι U) :
    IsUnit (X.map (compactRegularUnitizedComparison α μ ρ hρ)) ↔ IsUnit X := by
  let M : U →+* W := (compactRegularUnitizedComparison α μ ρ hρ).toRingHom
  exact isUnit_dense_mapMatrix_iff M (denseRange_compactRegularUnitizedComparison α μ ρ hρ)
    (fun x => (isUnit_unitizedHaar_of_regular α μ ρ hρ hstar hiso x).mp) X

end Matrix

end Bost.LocallyCompact
