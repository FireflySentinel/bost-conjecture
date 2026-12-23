module

public import Bost.Amenable.HigsonKasparovVacuumField

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.Asymptotic ContinuousField FockSpace OAI.Pureness

universe u v

local instance vacuumUnitOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance vacuumUnitDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance vacuumUnitCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local notation "T" => Set.Ici (1 : ℝ)

theorem one_le_time (t : T) : (1 : ℝ) ≤ t := t.2

def diracBoundedHom : C₀(DiracBase.{u}, ℂ) →⋆ₙₐ[ℂ] (DiracBase.{u} →ᵇ ℂ) where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem diracBoundedHom_apply (k : C₀(DiracBase.{u}, ℂ)) (y : DiracBase.{u}) :
    diracBoundedHom k y = k y := rfl

theorem injective_diracBoundedHom : Function.Injective diracBoundedHom.{u} := fun _ _ h =>
  ZeroAtInftyContinuousMap.ext fun y => DFunLike.congr_fun h y

theorem exists_diracBoundedHom_mul (m : DiracBase.{u} →ᵇ ℂ) (k : C₀(DiracBase.{u}, ℂ)) :
    ∃ k' : C₀(DiracBase.{u}, ℂ), diracBoundedHom k' = m * diracBoundedHom k := by
  have h : Tendsto (fun y => m y * k y) (cocompact DiracBase.{u}) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun y => ‖m‖ * ‖k y‖) (fun y => ?_) ?_
    · exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (m.norm_coe_le_norm y) (norm_nonneg _))
    · have h := ((zero_at_infty k).norm).const_mul ‖m‖
      rwa [norm_zero, mul_zero] at h
  exact ⟨⟨⟨fun y => m y * k y, m.continuous.mul k.continuous⟩, h⟩,
    BoundedContinuousFunction.ext fun _ => rfl⟩

theorem rampValue_eq_one {t : ℝ} {y : DiracBase.{u}} (h₁ : 1 ≤ t * (y.down.1 : ℝ))
    (h₂ : 1 ≤ t * (1 - (y.down.1 : ℝ))) (h₃ : |y.down.2| ≤ t) : rampValue t y = 1 := by
  rw [rampValue, min_eq_left h₂, min_eq_right h₁, one_mul,
    min_eq_left (show (1 : ℝ) ≤ t + 1 - |y.down.2| by linarith), max_eq_right zero_le_one]

theorem eventually_rampValue_eq_one {K : Set DiracBase.{u}} (hK : IsCompact K) :
    ∀ᶠ t : T in atTop, ∀ y ∈ K, rampValue t y = 1 := by
  have hval : Tendsto (fun t : T => (t : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (⟨max 1 b, le_max_left _ _⟩ : T)] with t ht
    exact (le_max_right _ _).trans ht
  have hc : Continuous fun y : DiracBase.{u} => (y.down.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_uliftDown)
  have hf : Continuous fun y : DiracBase.{u} =>
      max (max (y.down.1 : ℝ)⁻¹ (1 - (y.down.1 : ℝ))⁻¹) |y.down.2| :=
    ((hc.inv₀ fun y => y.down.1.property.1.ne').max
      ((continuous_const.sub hc).inv₀ fun y => (sub_pos.mpr y.down.1.property.2).ne')).max
        (continuous_snd.comp continuous_uliftDown).abs
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  filter_upwards [hval.eventually_ge_atTop M] with t ht y hy
  have h := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM y hy).trans ht)
  have h₁ := (le_max_left _ _).trans ((le_max_left _ _).trans h)
  have h₂ := (le_max_right _ _).trans ((le_max_left _ _).trans h)
  refine rampValue_eq_one ?_ ?_ ((le_max_right _ _).trans h)
  · rwa [inv_le_iff_one_le_mul₀ y.down.1.property.1] at h₁
  · rwa [inv_le_iff_one_le_mul₀ (sub_pos.mpr y.down.1.property.2)] at h₂

theorem tendsto_ramp_mul_sub (k : C₀(DiracBase.{u}, ℂ)) :
    Tendsto (fun t : T => ramp t * k - k) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hK : IsCompact {y | ε / 2 ≤ ‖k y‖} := isCompact_c0_superlevel k (half_pos hε)
  filter_upwards [eventually_rampValue_eq_one hK] with t ht
  rw [dist_zero_right, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun y => ?_).trans_lt
    (half_lt_self hε)
  change ‖(rampValue t y : ℂ) * k y - k y‖ ≤ ε / 2
  by_cases hy : ε / 2 ≤ ‖k y‖
  · rw [ht y hy, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    exact (half_pos hε).le
  · have h₀ := rampValue_nonneg (zero_le_one.trans t.property) y
    have h₁ := rampValue_le_one t y
    rw [show (rampValue t y : ℂ) * k y - k y = -(((1 - rampValue t y : ℝ) : ℂ) * k y) by
      push_cast
      ring, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h₀)).trans (not_le.mp hy).le

variable {G : Type v} [Group G] [TopologicalSpace G]

theorem exists_ramp_star_mul_self (t : T) :
    ∃ b : C₀(DiracBase.{u}, ℂ), ramp t = star b * b := by
  have h : Tendsto (fun y : DiracBase.{u} => (Real.sqrt (rampValue t y) : ℂ))
      (cocompact _) (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0).comp
      (tendsto_rampValue.{u} (lt_of_lt_of_le one_pos t.property))
    rwa [Function.comp_apply, Real.sqrt_zero, Complex.ofReal_zero] at h
  refine ⟨⟨⟨fun y => (Real.sqrt (rampValue t y) : ℂ), Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (continuous_rampValue.comp
      (continuous_const.prodMk continuous_id)))⟩, h⟩,
    ZeroAtInftyContinuousMap.ext fun y => ?_⟩
  change (rampValue t y : ℂ) =
    star (Real.sqrt (rampValue t y) : ℂ) * (Real.sqrt (rampValue t y) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (rampValue_nonneg (zero_le_one.trans t.property) y)]

def rampUnit : QuasicentralUnit
    (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ))
    diracBoundedHom (range scalarSection.{u}) where
  unit t := ramp t
  continuous_unit := continuous_ramp
  positive t := exists_ramp_star_mul_self t
  norm_le_one t := norm_ramp_le t
  approximate x := tendsto_ramp_mul_sub x
  central x _ := tendsto_const_nhds.congr fun t => by
    rw [mul_comm x, sub_self]
  invariant _ _ := Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    Eventually.of_forall fun t g _ => by
      change dist 0 (ramp t - ramp t) < ε
      rwa [sub_self, dist_self]

def timeBump : C₀(OpenTime, ℂ) where
  toFun s := (((s : ℝ) * (1 - (s : ℝ)) : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))
  zero_at_infty' := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let S : Set OpenTime := {s | (s : ℝ) ∈ Icc ε (1 - ε)}
    have hS : IsCompact S := by
      refine IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
      have h : Subtype.val '' S = Icc ε (1 - ε) := by
        ext x
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact hs
        · intro hx
          exact ⟨⟨x, hε.trans_le hx.1, hx.2.trans_lt (sub_lt_self _ hε)⟩, hx, rfl⟩
      rw [h]
      exact isCompact_Icc
    filter_upwards [hS.compl_mem_cocompact] with s hs
    have h₀ := s.property.1
    have h₁ := s.property.2
    rw [dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg h₀.le (sub_nonneg.mpr h₁.le))]
    refine lt_of_not_ge fun hn => hs ⟨?_, ?_⟩
    · exact hn.trans (mul_le_of_le_one_right h₀.le (sub_le_self _ h₀.le))
    · have h := hn.trans (mul_le_of_le_one_left (sub_nonneg.mpr h₁.le) h₁.le)
      exact le_sub_comm.mp h

theorem scalarSection_mul_sub (a b : C₀(openCube 1, ULift.{u} ℂ)) :
    scalarSection (a * b) - scalarSection a * scalarSection b ∈ range diracBoundedHom.{u} := by
  refine ⟨c0Reindex diracBaseHomeomorph.{u}
    (c0UncurryHom (scalarCoefficientSection timeBump (innerSymbol (a * b)))),
    BoundedContinuousFunction.ext fun y => ?_⟩
  change (((y.down.1 : ℝ) * (1 - (y.down.1 : ℝ)) : ℝ) : ℂ) * innerSymbol (a * b) y.down.2 =
    ((1 - (y.down.1 : ℝ) : ℝ) : ℂ) * innerSymbol (a * b) y.down.2 -
      (((1 - (y.down.1 : ℝ) : ℝ) : ℂ) * innerSymbol a y.down.2) *
        (((1 - (y.down.1 : ℝ) : ℝ) : ℂ) * innerSymbol b y.down.2)
  rw [map_mul, ZeroAtInftyContinuousMap.mul_apply]
  push_cast
  ring

theorem scalarSection_add (a b : C₀(openCube 1, ULift.{u} ℂ)) :
    scalarSection (a + b) = scalarSection a + scalarSection b :=
  BoundedContinuousFunction.ext fun y => by
    change _ * innerSymbol (a + b) y.down.2 = _ * innerSymbol a y.down.2 + _ * innerSymbol b y.down.2
    rw [map_add, ZeroAtInftyContinuousMap.add_apply, mul_add]

theorem scalarSection_smul (c : ℂ) (a : C₀(openCube 1, ULift.{u} ℂ)) :
    scalarSection (c • a) = c • scalarSection a :=
  BoundedContinuousFunction.ext fun y => by
    change _ * innerSymbol (c • a) y.down.2 = c * (_ * innerSymbol a y.down.2)
    rw [map_smul, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, mul_left_comm]

theorem scalarSection_star (a : C₀(openCube 1, ULift.{u} ℂ)) :
    scalarSection (star a) = star (scalarSection a) :=
  BoundedContinuousFunction.ext fun y => by
    change _ * innerSymbol (star a) y.down.2 = star (_ * innerSymbol a y.down.2)
    rw [map_star, ZeroAtInftyContinuousMap.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]

theorem cfc_boundedContinuous_apply (h : ℂ → ℂ) (hh : Continuous h)
    (F : DiracBase.{u} →ᵇ ℂ) (hF : IsSelfAdjoint F) (y : DiracBase.{u}) :
    cfc h F y = h (F y) := by
  let ev : (DiracBase.{u} →ᵇ ℂ) →⋆ₐ[ℂ] ℂ :=
    { toFun := fun G => G y
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  have hc : Continuous ev := continuous_eval_const (F := DiracBase.{u} →ᵇ ℂ) y
  have e := StarAlgHom.map_cfc (S := ℂ) ev h F hh.continuousOn hc hF.isStarNormal
    (hF.map ev).isStarNormal
  change (cfc h F) y = cfc h (F y) at e
  rw [e]
  exact cfc_algebraMap (A := ℂ) (F y) h

theorem norm_extendZero_cube_le (f : C₀(openCube 1, ℂ)) (z : ℂ) :
    ‖extendZero cubeCoordinate f z‖ ≤ ‖f‖ := by
  change ‖Function.extend cubeCoordinate f 0 z.re‖ ≤ ‖f‖
  by_cases h : z.re ∈ range cubeCoordinate
  · obtain ⟨x, hx⟩ := h
    rw [← hx, isOpenEmbedding_cubeCoordinate.injective.extend_apply]
    exact f.toBCF.norm_coe_le_norm x
  · rw [extend_eq_zero cubeCoordinate f h, norm_zero]
    exact norm_nonneg _

theorem extendZero_cube_eq_zero (f : C₀(openCube 1, ℂ)) {r : ℝ} (hr : r ∉ Ioo (0 : ℝ) 1) :
    extendZero cubeCoordinate f r = 0 := by
  change Function.extend cubeCoordinate f 0 r = 0
  exact extend_eq_zero cubeCoordinate f (by rwa [range_cubeCoordinate])

theorem transpositionSymbol_scalarSection (r : ℝ) (hr : 1 ≤ r) (f : C₀(openCube 1, ℂ))
    (a : C₀(openCube 1, ULift.{u} ℂ)) (y : DiracBase.{u}) :
    transpositionSymbol r hr (scalarCoefficientSection f a) y =
      extendZero cubeCoordinate f ((r * y.down.1 : ℝ)) * innerSymbol a y.down.2 := by
  rw [transpositionSymbol_apply, timeExtension_outerSymbol]
  rfl

theorem norm_ramp_difference_le {t : ℝ} (ht : 2 ≤ t) (f : C₀(openCube 1, ℂ))
    (a : C₀(openCube 1, ULift.{u} ℂ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ x : ℝ, t < |x| → ‖innerSymbol a x‖ ≤ ε) (y : DiracBase.{u}) :
    ‖extendZero cubeCoordinate f (rampValue t y) * scalarSection a y -
        extendZero cubeCoordinate f ((t * y.down.1 : ℝ)) * innerSymbol a y.down.2‖ ≤
      ‖f‖ * ‖innerSymbol a‖ * t⁻¹ + 2 * ‖f‖ * ε := by
  have ht₀ : 0 < t := by linarith
  have hs₀ := y.down.1.property.1
  have hs₁ := y.down.1.property.2
  have hb : ‖innerSymbol a y.down.2‖ ≤ ‖innerSymbol a‖ :=
    (innerSymbol a).toBCF.norm_coe_le_norm _
  have hfirst : 0 ≤ ‖f‖ * ‖innerSymbol a‖ * t⁻¹ := by positivity
  have hsecond : 0 ≤ 2 * ‖f‖ * ε := by positivity
  have hone : extendZero cubeCoordinate f ((1 : ℝ) : ℂ) = 0 :=
    extendZero_cube_eq_zero f fun h => lt_irrefl _ h.2
  by_cases hx : t < |y.down.2|
  · have hd := hsmall _ hx
    have h₁ : ‖extendZero cubeCoordinate f (rampValue t y) * scalarSection a y‖ ≤ ‖f‖ * ε := by
      rw [norm_mul, scalarSection_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hs₁.le)]
      exact mul_le_mul (norm_extendZero_cube_le _ _)
        ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs₀.le)).trans hd)
        (mul_nonneg (sub_nonneg.mpr hs₁.le) (norm_nonneg _)) (norm_nonneg _)
    have h₂ : ‖extendZero cubeCoordinate f ((t * y.down.1 : ℝ)) * innerSymbol a y.down.2‖ ≤
        ‖f‖ * ε := by
      rw [norm_mul]
      exact mul_le_mul (norm_extendZero_cube_le _ _) hd (norm_nonneg _) (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    linarith
  · rw [not_lt] at hx
    have hb' : max 0 (min 1 (t + 1 - |y.down.2|)) = 1 := by
      rw [min_eq_left (show (1 : ℝ) ≤ t + 1 - |y.down.2| by linarith), max_eq_right zero_le_one]
    have hmain : ∀ c : ℝ, 0 ≤ c → c ≤ t⁻¹ → ∀ z : ℂ, ‖z‖ ≤ ‖f‖ →
        ‖z * (((c : ℝ) : ℂ) * innerSymbol a y.down.2)‖ ≤ ‖f‖ * ‖innerSymbol a‖ * t⁻¹ := by
      intro c hc₀ hc z hz
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀, mul_assoc,
        mul_comm ‖innerSymbol a‖]
      exact mul_le_mul hz (mul_le_mul hc hb (norm_nonneg _) (inv_nonneg.mpr ht₀.le))
        (mul_nonneg hc₀ (norm_nonneg _)) (norm_nonneg _)
    refine le_trans ?_ (le_add_of_nonneg_right hsecond)
    by_cases hs : (y.down.1 : ℝ) ≤ 1 - t⁻¹
    · have h₂ : 1 ≤ t * (1 - (y.down.1 : ℝ)) := by
        rw [← inv_le_iff_one_le_mul₀' ht₀]
        linarith
      by_cases h : t * (y.down.1 : ℝ) < 1
      · have hu : rampValue t y = t * y.down.1 := by
          rw [rampValue, hb', mul_one, min_eq_left h₂, min_eq_left h.le]
        have hsmalls : (y.down.1 : ℝ) ≤ t⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀' ht₀]
          exact h.le
        rw [hu, scalarSection_apply,
          show ∀ z w : ℂ, z * (((1 - (y.down.1 : ℝ) : ℝ) : ℂ) * w) - z * w =
            -(z * (((y.down.1 : ℝ) : ℂ) * w)) from fun z w => by
              push_cast
              ring, norm_neg]
        exact hmain _ hs₀.le hsmalls _ (norm_extendZero_cube_le _ _)
      · rw [not_lt] at h
        have hu : rampValue t y = 1 := by
          rw [rampValue, hb', mul_one, min_eq_left h₂, min_eq_right h]
        have h' : extendZero cubeCoordinate f ((t * y.down.1 : ℝ)) = 0 :=
          extendZero_cube_eq_zero f fun hm => (not_lt.mpr h) hm.2
        rw [hu, hone, h', zero_mul, zero_mul, sub_zero, norm_zero]
        exact hfirst
    · rw [not_le] at hs
      have hti : t⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos ht
      have h : 1 ≤ t * (y.down.1 : ℝ) := by
        have h₁ : (2 : ℝ)⁻¹ ≤ y.down.1 := by
          have h₂ : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
          linarith
        have h₂ := mul_le_mul ht h₁ (by norm_num) ht₀.le
        rwa [mul_inv_cancel₀ (two_ne_zero' ℝ)] at h₂
      have h' : extendZero cubeCoordinate f ((t * y.down.1 : ℝ)) = 0 :=
        extendZero_cube_eq_zero f fun hm => (not_lt.mpr h) hm.2
      rw [h', zero_mul, sub_zero, scalarSection_apply]
      exact hmain _ (sub_nonneg.mpr hs₁.le) (by linarith) _ (norm_extendZero_cube_le _ _)

theorem isSelfAdjoint_diracBoundedHom_ramp (t : T) :
    IsSelfAdjoint (diracBoundedHom (ramp.{u} t)) := by
  obtain ⟨b, hb⟩ := exists_ramp_star_mul_self.{u} t
  rw [hb]
  exact (IsSelfAdjoint.star_mul_self b).map diracBoundedHom

theorem tendsto_cfc_ramp_sub (f : C₀(openCube 1, ℂ)) (a : C₀(openCube 1, ULift.{u} ℂ)) :
    Tendsto (fun t : T =>
      cfc (extendZero cubeCoordinate f) (diracBoundedHom (ramp.{u} t)) * scalarSection a -
        diracBoundedHom (transpositionSymbol t (one_le_time t) (scalarCoefficientSection f a)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ : ℝ := ε / (4 * (‖f‖ + 1))
  have hδ : 0 < δ := by positivity
  have h := Metric.tendsto_nhds.mp (zero_at_infty (innerSymbol a)) δ hδ
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp h
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hval : Tendsto (fun t : T => (t : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (⟨max 1 b, le_max_left _ _⟩ : T)] with t ht
    exact (le_max_right _ _).trans ht
  have hlim : Tendsto (fun t : T => ‖f‖ * ‖innerSymbol a‖ * (t : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hval).const_mul (‖f‖ * ‖innerSymbol a‖)
    rwa [mul_zero] at h
  filter_upwards [hval.eventually_ge_atTop 2, hval.eventually_gt_atTop R,
    hlim.eventually_lt_const (half_pos hε)] with t ht htR hsmallt
  rw [dist_zero_right]
  have hbound (x : ℝ) (hx : (t : ℝ) < |x|) : ‖innerSymbol a x‖ ≤ δ := by
    have hxK : x ∉ K := fun hm => by
      have h := hR x hm
      rw [Real.norm_eq_abs] at h
      linarith
    have h := hsub hxK
    change dist (innerSymbol a x) 0 < δ at h
    rw [dist_zero_right] at h
    exact h.le
  have hb : 0 ≤ ‖f‖ * ‖innerSymbol a‖ * (t : ℝ)⁻¹ + 2 * ‖f‖ * δ := by
    have ht₀ : (0 : ℝ) ≤ t := zero_le_one.trans t.property
    positivity
  refine ((BoundedContinuousFunction.norm_le hb).mpr fun y => ?_).trans_lt ?_
  · change ‖(cfc (extendZero cubeCoordinate f) (diracBoundedHom (ramp.{u} t))) y *
      scalarSection a y - transpositionSymbol t (one_le_time t) (scalarCoefficientSection f a) y‖ ≤ _
    rw [cfc_boundedContinuous_apply _
      (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f) _
      (isSelfAdjoint_diracBoundedHom_ramp t), transpositionSymbol_scalarSection,
      diracBoundedHom_apply, ramp_apply]
    exact norm_ramp_difference_le ht f a hδ.le hbound y
  · have h : 2 * ‖f‖ * δ ≤ ε / 2 := by
      have h₁ : δ * (4 * (‖f‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [norm_nonneg f]
    linarith

end Bost.Amenable.HigsonKasparov
