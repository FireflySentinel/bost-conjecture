module

public import Bost.Lafforgue.Model
public import Bost.Lafforgue.Geometry.Instance
public import Bost.Analytic.CompactCosetProjection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public noncomputable section

open Set Filter Topology NormedSpace
open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob

namespace Bost.LieQuotient.SymmetricModel

open Bost.Lafforgue Bost.Lafforgue.Geometry

universe u

variable {H : Type u} [Group H] [TopologicalSpace H] (M : SymmetricModel H)

set_option backward.isDefEq.respectTransparency false

theorem expUnit_mem_range {A : Matrix (Fin M.n) (Fin M.n) ℝ} (hA : Aᵀ = A)
    (h : ∃ g ∈ M.G, (g : Matrix (Fin M.n) (Fin M.n) ℝ) = exp A) (t : ℝ) :
    Bost.Lafforgue.expUnit (t • A) ∈ M.ρ.range := by
  apply M.component_subset (Bost.Lafforgue.expUnit_mem_component M _)
  intro s
  obtain ⟨g, hg, hge⟩ := M.exp_smul_mem A hA h (s * t)
  have he : g = Bost.Lafforgue.expUnit (s • (t • A)) := Units.ext (by
    rw [hge, smul_smul]
    rfl)
  exact he ▸ hg

theorem transpose_mem_range (g : GL (Fin M.n) ℝ) (hg : g ∈ M.ρ.range) :
    ∃ q ∈ M.ρ.range, (q : Matrix (Fin M.n) (Fin M.n) ℝ) = (g : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ := by
  let X := (g : Matrix (Fin M.n) (Fin M.n) ℝ) * (g : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ
  obtain ⟨q, hq, hqv⟩ := M.transpose_mem g (M.range_le hg)
  have hX : IsPosM X := isPosM_mul_transpose g.isUnit
  have hp : ∃ p ∈ M.G, (p : Matrix (Fin M.n) (Fin M.n) ℝ) = exp (logm X) := by
    refine ⟨g * q, M.G.mul_mem (M.range_le hg) hq, ?_⟩
    rw [Units.val_mul, hqv, exp_logm hX]
  have hR := expUnit_mem_range M (logm_transpose X) hp 1
  rw [one_smul] at hR
  refine ⟨g⁻¹ * Bost.Lafforgue.expUnit (logm X), M.ρ.range.mul_mem (M.ρ.range.inv_mem hg) hR, ?_⟩
  change ((g⁻¹ : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ) *
    exp (logm X) = (g : Matrix (Fin M.n) (Fin M.n) ℝ)ᵀ
  rw [exp_logm hX, show X = _ from rfl, ← Matrix.mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.one_mul]

abbrev rangeSymGroup : SymGroup (Fin M.n) where
  G := M.ρ.range
  isClosed_G := M.isClosed_range
  transpose_mem := M.transpose_mem_range
  exp_smul_mem A hA h t :=
    ⟨Bost.Lafforgue.expUnit (t • A),
      expUnit_mem_range M hA (by
        obtain ⟨g, hg, he⟩ := h
        exact ⟨g, M.range_le hg, he⟩) t, rfl⟩

abbrev chartGroup : Type := ↥M.rangeSymGroup.G

instance instChartMulAction : MulAction M.chartGroup M.rangeSymGroup.V :=
  SymGroup.instMulActionSubtypeGeneralLinearGroupRealMemSubgroupGV (S := M.rangeSymGroup)

abbrev chart : Chart M.rangeSymGroup.V M.chartGroup := M.rangeSymGroup.chart

instance : ContinuousSMul M.chartGroup M.rangeSymGroup.V :=
  ⟨M.chart.continuous_smul⟩

abbrev toChartGroup : H →* M.chartGroup := M.ρ.rangeRestrict

theorem continuous_toChartGroup : Continuous M.toChartGroup :=
  M.continuous_ρ.subtype_mk _

theorem surjective_toChartGroup : Function.Surjective M.toChartGroup :=
  MonoidHom.rangeRestrict_surjective M.ρ

instance : LocallyCompactSpace M.chartGroup := by
  have : LocallyCompactSpace (Matrix (Fin M.n) (Fin M.n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin M.n → Fin M.n → ℝ))
  exact M.isClosed_range.isClosedEmbedding_subtypeVal.locallyCompactSpace

def chartK : Subgroup M.chartGroup := (orthogonalGL M.n).comap M.rangeSymGroup.G.subtype

theorem isCompact_chartK : IsCompact (M.chartK : Set M.chartGroup) :=
  M.isClosed_range.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_orthogonalGL M.n)

theorem chartK_comap : M.chartK.comap M.ρ.rangeRestrict = M.Ktilde := rfl

theorem chart_smul_zero_eq_iff (g : M.chartGroup) :
    g • (0 : M.rangeSymGroup.V) = 0 ↔ g ∈ M.chartK := by
  let A := ((g : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ)
  change g • (0 : M.rangeSymGroup.V) = 0 ↔ Aᵀ * A = 1
  constructor
  · intro hg
    have he : act A (0 : Matrix (Fin M.n) (Fin M.n) ℝ) = 0 := by
      simpa only [SymGroup.valL_smul, map_zero] using congrArg M.rangeSymGroup.valL hg
    have ht := exp_two_act (g := A) (A := (0 : Matrix (Fin M.n) (Fin M.n) ℝ))
      (SymGroup.isUnit_coe (S := M.rangeSymGroup) g) Matrix.transpose_zero
    change exp ((2 : ℝ) • act A 0) = A * exp ((2 : ℝ) • (0 : Matrix (Fin M.n) (Fin M.n) ℝ)) * Aᵀ at ht
    rw [he, smul_zero, exp_zero, Matrix.mul_one] at ht
    exact mul_eq_one_comm.mp ht.symm
  · intro hg
    apply SymGroup.ext_valL
    rw [SymGroup.valL_smul, map_zero]
    apply act_of_exp_eq
    · exact Matrix.transpose_zero
    · rw [smul_zero, exp_zero, Matrix.mul_one]
      exact (mul_eq_one_comm.mp hg).symm

def chartOfCoset (y : M.chartGroup ⧸ M.chartK) : M.rangeSymGroup.V :=
  Quotient.liftOn' y (fun g : M.chartGroup => g • (0 : M.rangeSymGroup.V)) fun g h hgh => by
    rw [QuotientGroup.leftRel_apply] at hgh
    have hz := (M.chart_smul_zero_eq_iff (g⁻¹ * h)).2 hgh
    have e := congrArg (fun a : M.rangeSymGroup.V => g • a) hz
    rw [smul_smul, mul_inv_cancel_left] at e
    exact e.symm

theorem chartOfCoset_mk (g : M.chartGroup) :
    M.chartOfCoset (QuotientGroup.mk g) = g • (0 : M.rangeSymGroup.V) := rfl

theorem continuous_chartOfCoset : Continuous M.chartOfCoset := by
  apply (QuotientGroup.isQuotientMap_mk M.chartK).continuous_iff.mpr
  change Continuous (fun g : M.chartGroup => g • (0 : M.rangeSymGroup.V))
  exact continuous_id.smul continuous_const

def cosetOfChart (A : M.rangeSymGroup.V) : M.chartGroup ⧸ M.chartK :=
  QuotientGroup.mk (M.chart.sec A)

theorem continuous_cosetOfChart : Continuous M.cosetOfChart :=
  QuotientGroup.continuous_mk.comp M.chart.continuous_sec

theorem chartOfCoset_cosetOfChart (A : M.rangeSymGroup.V) :
    M.chartOfCoset (M.cosetOfChart A) = A :=
  M.chart.sec_smul_zero A

theorem cosetOfChart_chartOfCoset (x : M.chartGroup ⧸ M.chartK) :
    M.cosetOfChart (M.chartOfCoset x) = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [chartOfCoset_mk]
  apply QuotientGroup.eq.mpr
  apply (M.chart_smul_zero_eq_iff _).1
  rw [mul_smul]
  let A := g • (0 : M.rangeSymGroup.V)
  change (M.chart.sec A)⁻¹ • A = 0
  exact (congrArg (fun v : M.rangeSymGroup.V => (M.chart.sec A)⁻¹ • v)
    (M.chart.sec_smul_zero A).symm).trans (inv_smul_smul _ _)

def chartHomeomorph : M.rangeSymGroup.V ≃ₜ M.chartGroup ⧸ M.chartK where
  toFun := M.cosetOfChart
  invFun := M.chartOfCoset
  left_inv := M.chartOfCoset_cosetOfChart
  right_inv := M.cosetOfChart_chartOfCoset
  continuous_toFun := M.continuous_cosetOfChart
  continuous_invFun := M.continuous_chartOfCoset

theorem chartHomeomorph_symm_mk (g : M.chartGroup) :
    M.chartHomeomorph.symm (QuotientGroup.mk g) = g • (0 : M.rangeSymGroup.V) := M.chartOfCoset_mk g

theorem chartHomeomorph_zero :
    M.chartHomeomorph (0 : M.rangeSymGroup.V) = QuotientGroup.mk (1 : M.chartGroup) := by
  apply M.chartHomeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply, chartHomeomorph_symm_mk, one_smul]

theorem chartHomeomorph_symm_smul (g : M.chartGroup) (x : M.chartGroup ⧸ M.chartK) :
    M.chartHomeomorph.symm (g • x) = g • M.chartHomeomorph.symm x := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk, chartHomeomorph_symm_mk, chartHomeomorph_symm_mk, smul_eq_mul, mul_smul]

theorem chartHomeomorph_smul (g : M.chartGroup) (A : M.rangeSymGroup.V) :
    M.chartHomeomorph (g • A) = g • M.chartHomeomorph A := by
  apply M.chartHomeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply, chartHomeomorph_symm_smul, Homeomorph.symm_apply_apply]

theorem chart_sec_pow_smul_zero (A : M.rangeSymGroup.V) (m : ℕ) :
    M.chart.sec A ^ m • (0 : M.rangeSymGroup.V) = (m : ℝ) • A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih]
    apply SymGroup.ext_valL
    simp only [SymGroup.valL_smul, map_smul]
    change act (exp (M.rangeSymGroup.valL A)) ((m : ℝ) • M.rangeSymGroup.valL A) =
      ((m + 1 : ℕ) : ℝ) • M.rangeSymGroup.valL A
    rw [show exp (M.rangeSymGroup.valL A) = exp ((1 : ℝ) • M.rangeSymGroup.valL A) by rw [one_smul],
      act_exp_smul (SymGroup.valL_symm A), Nat.cast_succ, add_comm (1 : ℝ)]

theorem le_chartK_of_isCompact (J : Subgroup M.chartGroup) (hJ : IsCompact (J : Set M.chartGroup))
    (hK : M.chartK ≤ J) : J ≤ M.chartK := by
  intro g hg
  apply (M.chart_smul_zero_eq_iff g).1
  let A : M.rangeSymGroup.V := g • (0 : M.rangeSymGroup.V)
  change A = 0
  let a := M.chart.sec A
  have hk : a⁻¹ * g ∈ M.chartK := by
    apply (M.chart_smul_zero_eq_iff _).1
    rw [mul_smul]
    change a⁻¹ • A = 0
    rw [← M.chart.sec_smul_zero A]
    exact inv_smul_smul a (0 : M.rangeSymGroup.V)
  have ha : a ∈ J := by
    have hm := J.mul_mem hg (J.inv_mem (hK hk))
    rwa [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at hm
  obtain ⟨R, hR⟩ := hJ.exists_bound_of_continuousOn
    (f := fun q : M.chartGroup => q • (0 : M.rangeSymGroup.V))
    (M.chart.continuous_smul.comp (continuous_id.prodMk continuous_const)).continuousOn
  by_contra hn
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr hn
  obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖A‖)
  have hb := hR (a ^ m) (J.pow_mem ha m)
  change ‖M.chart.sec A ^ m • (0 : M.rangeSymGroup.V)‖ ≤ R at hb
  rw [M.chart_sec_pow_smul_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)] at hb
  exact ((div_lt_iff₀ hp).mp hm).not_ge hb

instance : MulAction.IsPretransitive M.chartGroup M.rangeSymGroup.V where
  exists_smul_eq A B := by
    refine ⟨M.chart.sec B * (M.chart.sec A)⁻¹, ?_⟩
    rw [mul_smul]
    have h : (M.chart.sec A)⁻¹ • A = 0 :=
      (congrArg (fun v : M.rangeSymGroup.V => (M.chart.sec A)⁻¹ • v)
        (M.chart.sec_smul_zero A).symm).trans (inv_smul_smul _ _)
    rw [h, M.chart.sec_smul_zero]

theorem isProperMap_chartOrbit :
    IsProperMap (fun g : M.chartGroup => g • (0 : M.rangeSymGroup.V)) := by
  have hp := M.chartHomeomorph.symm.isProperMap.comp
    (Bost.Analytic.isProperMap_compactCosetProjection M.chartK M.isCompact_chartK)
  exact hp

instance : ProperSMul M.chartGroup M.rangeSymGroup.V :=
  MulAction.properSMul_of_proper_orbitMap M.isProperMap_chartOrbit

theorem isCompact_chartDisplacement_le (R : ℝ) :
    IsCompact {g : M.chartGroup | M.chart.dist 0 (g • (0 : M.rangeSymGroup.V)) ≤ R} := by
  have h := M.isProperMap_chartOrbit.isCompact_preimage
    (isCompact_closedBall (0 : M.rangeSymGroup.V) R)
  simpa only [Set.preimage, Metric.mem_closedBall, dist_zero_right, M.chart.dist_zero_left] using h

variable [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]

theorem isOpenMap_toChartGroup : IsOpenMap M.toChartGroup := M.isOpenMap_rangeRestrict

def chartCosetHomeomorph : H ⧸ M.Ktilde ≃ₜ M.chartGroup ⧸ M.chartK :=
  Bost.Analytic.comapCosetHomeomorph M.toChartGroup M.chartK M.continuous_toChartGroup
    M.isOpenMap_toChartGroup M.surjective_toChartGroup

theorem chartCosetHomeomorph_mk (h : H) :
    M.chartCosetHomeomorph (QuotientGroup.mk h) = QuotientGroup.mk (M.toChartGroup h) := rfl

def chartOrbitHomeomorph : M.rangeSymGroup.V ≃ₜ M.X :=
  M.chartHomeomorph.trans (M.chartCosetHomeomorph.symm.trans M.quotientHomeomorph)

theorem chartOrbitHomeomorph_toChartGroup_smul_zero (h : H) :
    M.chartOrbitHomeomorph (M.toChartGroup h • (0 : M.rangeSymGroup.V)) = h • M.basePoint := by
  rw [← M.chartHomeomorph_symm_mk (M.toChartGroup h)]
  change M.quotientHomeomorph (M.chartCosetHomeomorph.symm
    (M.chartHomeomorph (M.chartHomeomorph.symm (QuotientGroup.mk (M.toChartGroup h))))) = _
  rw [Homeomorph.apply_symm_apply, ← M.chartCosetHomeomorph_mk h,
    Homeomorph.symm_apply_apply, M.quotientHomeomorph_mk]

theorem chartOrbitHomeomorph_zero : M.chartOrbitHomeomorph 0 = M.basePoint := by
  simpa only [map_one, one_smul] using M.chartOrbitHomeomorph_toChartGroup_smul_zero 1

theorem chartOrbitHomeomorph_smul (h : H) (A : M.rangeSymGroup.V) :
    M.chartOrbitHomeomorph (M.toChartGroup h • A) = h • M.chartOrbitHomeomorph A := by
  obtain ⟨k, hk⟩ := M.surjective_toChartGroup (M.chart.sec A)
  rw [← M.chart.sec_smul_zero A, ← hk, ← mul_smul, ← map_mul,
    M.chartOrbitHomeomorph_toChartGroup_smul_zero,
    M.chartOrbitHomeomorph_toChartGroup_smul_zero, mul_smul]

theorem coe_chartOrbitHomeomorph (A : M.rangeSymGroup.V) :
    (M.chartOrbitHomeomorph A : Matrix (Fin M.n) (Fin M.n) ℝ) =
      exp ((2 : ℝ) • M.rangeSymGroup.valL A) := by
  obtain ⟨h, hh⟩ := M.surjective_toChartGroup (M.chart.sec A)
  have hA : M.toChartGroup h • (0 : M.rangeSymGroup.V) = A :=
    hh.symm ▸ M.chart.sec_smul_zero A
  have he : (M.ρ h : Matrix (Fin M.n) (Fin M.n) ℝ) = exp (M.rangeSymGroup.valL A) :=
    congrArg (fun g : M.chartGroup => ((g : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ)) hh
  calc
    (M.chartOrbitHomeomorph A : Matrix (Fin M.n) (Fin M.n) ℝ) =
        ((h • M.basePoint : M.X) : Matrix (Fin M.n) (Fin M.n) ℝ) := by
      rw [← M.chartOrbitHomeomorph_toChartGroup_smul_zero h, hA]
    _ = _ := by rw [M.coe_smul_basePoint, he, exp_transpose_eq (SymGroup.valL_symm A), exp_two_smul]

end Bost.LieQuotient.SymmetricModel

namespace Bost.Lafforgue.SymGroup

open Bost.Lafforgue.Geometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SymGroup ι)

set_option backward.isDefEq.respectTransparency false

theorem valL_frameV_eq_exp_derivative (A W : S.V) :
    S.valL (S.frameV A W) = (1 / 2 : ℝ) • (exp (-S.valL A) *
      fderiv ℝ (fun B : S.V => exp ((2 : ℝ) • S.valL B)) A W * exp (-S.valL A)) := by
  have h := (hasFDerivAt_exp ((2 : ℝ) • S.valL A)).comp A
    ((S.valL.hasFDerivAt (x := A)).const_smul (2 : ℝ))
  change HasFDerivAt (fun B : S.V => exp ((2 : ℝ) • S.valL B))
    ((dexp ((2 : ℝ) • S.valL A)).comp ((2 : ℝ) • S.valL)) A at h
  rw [valL_frameV, frameL_apply, h.fderiv, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num

def chartPathLength (σ : ℝ → S.V) : ℝ :=
  ∫ s in (0 : ℝ)..1, ‖S.frameV (σ s) (deriv σ s)‖

theorem distV_le_chartPathLength {σ : ℝ → S.V} (hσ : ContDiff ℝ 1 σ) :
    S.distV (σ 0) (σ 1) ≤ S.chartPathLength σ := by
  let g := (S.sec (σ 0))⁻¹
  let τ : ℝ → S.V := fun t => g • σ t
  have hτ0 : τ 0 = 0 := by
    change (S.sec (σ 0))⁻¹ • σ 0 = 0
    exact (congrArg (fun v : S.V => (S.sec (σ 0))⁻¹ • v) (sec_smul_zero (σ 0)).symm).trans
      (inv_smul_smul _ _)
  have hg : ContDiff ℝ 1 (fun x : S.V => g • x) := contDiff_smulV g
  have hτ : ContDiff ℝ 1 τ := hg.comp hσ
  have hderiv (s : ℝ) : deriv τ s =
      fderiv ℝ (fun x : S.V => g • x) (σ s) (deriv σ s) :=
    (((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt s
      ((hσ.differentiable one_ne_zero).differentiableAt.hasDerivAt)).deriv
  have hspeed (s : ℝ) : ‖deriv τ s‖ ≤ ‖S.frameV (σ s) (deriv σ s)‖ := by
    have hi := S.chart.norm_frame_fderiv_smul g (σ s) (S.frameV (σ s) (deriv σ s))
    change ‖S.frameV (τ s) (fderiv ℝ (fun x : S.V => g • x) (σ s)
      ((S.frameV (σ s)).symm (S.frameV (σ s) (deriv σ s))))‖ = ‖S.frameV (σ s) (deriv σ s)‖ at hi
    rw [ContinuousLinearEquiv.symm_apply_apply, ← hderiv s] at hi
    exact (norm_le_frameCLM (τ s) (deriv τ s)).trans hi.le
  have hcont : Continuous fun s => ‖S.frameV (σ s) (deriv σ s)‖ :=
    (((contDiff_frameV (S := S) (n := 0)).continuous.comp hσ.continuous).clm_apply
      hσ.continuous_deriv_one).norm
  have hFTC := intervalIntegral.integral_deriv_eq_sub
    (f := τ) (a := (0 : ℝ)) (b := 1)
    (fun s _ => hτ.differentiable one_ne_zero s) (hτ.continuous_deriv_one.intervalIntegrable 0 1)
  calc
    S.distV (σ 0) (σ 1) = S.distV (τ 0) (τ 1) := (distV_smul g (σ 0) (σ 1)).symm
    _ = ‖τ 1 - τ 0‖ := by
      rw [hτ0, sub_zero]
      exact S.chart.dist_zero_left (τ 1)
    _ ≤ ∫ s in (0 : ℝ)..1, ‖deriv τ s‖ := by
      rw [← hFTC]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ S.chartPathLength σ := intervalIntegral.integral_mono_on zero_le_one
      (hτ.continuous_deriv_one.norm.intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1) (fun s _ => hspeed s)

theorem chartPathLength_geodV (A B : S.V) :
    S.chartPathLength (fun t => S.geodV A t B) = S.distV A B := by
  simp only [chartPathLength, ← fderiv_apply_one_eq_deriv, norm_frameV_deriv_geodV]
  rw [intervalIntegral.integral_const, sub_zero, one_smul]

private theorem contDiff_chartGeodesic (A B : S.V) : ContDiff ℝ 1 (fun t : ℝ => S.geodV A t B) := by
  have hp : ContDiff ℝ 1 (fun t : ℝ => (A, t, B)) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have h : ContDiff ℝ 1 ((fun p : S.V × ℝ × S.V => S.geodV p.1 p.2.1 p.2.2) ∘
      fun t : ℝ => (A, t, B)) := contDiff_geodV.comp hp
  exact h

private theorem chartGeodesic_zero (A B : S.V) : S.geodV A 0 B = A := by
  apply ext_valL
  rw [valL_geodV, geod, zero_smul]
  exact act_exp_zero (valL_symm A)

theorem isLeast_chartPathLength (A B : S.V) :
    IsLeast {L : ℝ | ∃ σ : ℝ → S.V, ContDiff ℝ 1 σ ∧ σ 0 = A ∧ σ 1 = B ∧ S.chartPathLength σ = L}
      (S.distV A B) := by
  have h1 : S.geodV A 1 B = B := by rw [geodV_symm, sub_self, chartGeodesic_zero S B A]
  refine ⟨⟨fun t => S.geodV A t B, contDiff_chartGeodesic S A B, chartGeodesic_zero S A B, h1,
    S.chartPathLength_geodV A B⟩, ?_⟩
  intro L hL
  obtain ⟨σ, hσ, hA, hB, hlength⟩ := hL
  calc
    S.distV A B = S.distV (σ 0) (σ 1) := by rw [hA, hB]
    _ ≤ S.chartPathLength σ := S.distV_le_chartPathLength hσ
    _ = L := hlength

end Bost.Lafforgue.SymGroup
