module

public import Bost.Amenable.Mean
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

noncomputable section
open scoped Pointwise NNReal ENNReal
open Filter Set MeasureTheory MeasureTheory.Measure Topology Bost.Analytic DomMulAct

namespace Bost.Amenable

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure G) [IsHaarMeasure μ]

def IsDensity (ψ : G → ℝ) : Prop :=
  Continuous ψ ∧ HasCompactSupport ψ ∧ 0 ≤ ψ ∧ ∫ k, ψ k ∂μ = 1

variable {μ} in
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem IsDensity.integrable {ψ : G → ℝ} (h : IsDensity μ ψ) : Integrable ψ μ :=
  h.1.integrable_of_hasCompactSupport h.2.1

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem isDensity_translate {ψ : G → ℝ} (h : IsDensity μ ψ) (g : G) :
    IsDensity μ fun k => ψ (g * k) :=
  ⟨h.1.comp (continuous_const_mul g), h.2.1.comp_homeomorph (Homeomorph.mulLeft g),
    fun k => by simpa using h.2.2.1 (g * k), by
      rw [integral_mul_left_eq_self (fun k => ψ k) g]; exact h.2.2.2⟩

omit [T2Space G] [SecondCountableTopology G] in
theorem exists_isDensity : ∃ ψ : G → ℝ, IsDensity μ ψ := by
  obtain ⟨u, hu, hus, hu0, hu1, -⟩ := exists_density_support μ univ univ_mem
  exact ⟨u, hu, hus, hu0, hu1⟩

instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

def leftRegularL1 (g : G) : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  (DistribSMul.toLinearMap ℝ (Lp ℝ 1 μ) (mk g⁻¹)).mkContinuous 1 fun f => by
    rw [one_mul]
    exact (DomMulAct.norm_smul_Lp _ _).le

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem leftRegularL1_apply (g : G) (f : Lp ℝ 1 μ) : leftRegularL1 μ g f = mk g⁻¹ • f := rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem norm_leftRegularL1 (g : G) (f : Lp ℝ 1 μ) : ‖leftRegularL1 μ g f‖ = ‖f‖ := DomMulAct.norm_smul_Lp _ _

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem leftRegularL1_mul (g h : G) (f : Lp ℝ 1 μ) : leftRegularL1 μ (g * h) f = leftRegularL1 μ g (leftRegularL1 μ h f) := by
  rw [leftRegularL1_apply, leftRegularL1_apply, leftRegularL1_apply, mul_inv_rev, mk_mul]
  exact SemigroupAction.mul_smul
    (self := (inferInstance : MulAction Gᵈᵐᵃ (Lp ℝ 1 μ)).toSemigroupAction) _ _ f

omit [T2Space G] in
theorem continuous_leftRegularL1 (f : Lp ℝ 1 μ) : Continuous fun g : G => leftRegularL1 μ g f :=
  Continuous.smul (f := fun g : G => mk g⁻¹) (g := fun _ : G => f)
    (continuous_mk.comp continuous_inv) continuous_const

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem leftRegularL1_toL1 (g : G) {ψ : G → ℝ} (hψ : Integrable ψ μ) :
    leftRegularL1 μ g (hψ.toL1 ψ) = (hψ.comp_mul_left g⁻¹).toL1 (fun x => ψ (g⁻¹ * x)) := rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsHaarMeasure μ] in
theorem norm_toL1_eq {ψ : G → ℝ} (hψ : Integrable ψ μ) : ‖hψ.toL1 ψ‖ = ∫ x, |ψ x| ∂μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (hψ.coeFn_toL1.mono fun x hx => by simp only [hx, Real.norm_eq_abs])

def conv (φ : G → ℝ) (f : Lp ℝ 1 μ) : Lp ℝ 1 μ := ∫ k, φ k • leftRegularL1 μ k f ∂μ

omit [T2Space G] in
theorem integrable_conv_integrand {φ : G → ℝ} (hφ : Integrable φ μ) (f : Lp ℝ 1 μ) :
    Integrable (fun k => φ k • leftRegularL1 μ k f) μ :=
  Integrable.mono' (hφ.norm.mul_const ‖f‖)
    (hφ.aestronglyMeasurable.smul (continuous_leftRegularL1 μ f).aestronglyMeasurable)
    (ae_of_all _ fun k => by rw [norm_smul, norm_leftRegularL1])

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem norm_conv_le {φ : G → ℝ} (hφ : Integrable φ μ) (f : Lp ℝ 1 μ) :
    ‖conv μ φ f‖ ≤ (∫ k, |φ k| ∂μ) * ‖f‖ := by
  have h := norm_integral_le_of_norm_le (hφ.abs.mul_const ‖f‖)
    (ae_of_all μ fun k => (show ‖φ k • leftRegularL1 μ k f‖ ≤ |φ k| * ‖f‖ by
      rw [norm_smul, norm_leftRegularL1, Real.norm_eq_abs]))
  rwa [integral_mul_const] at h

omit [T2Space G] in
theorem conv_sub_conv {φ φ' : G → ℝ} (hφ : Integrable φ μ) (hφ' : Integrable φ' μ)
    (f : Lp ℝ 1 μ) : conv μ φ f - conv μ φ' f = conv μ (fun k => φ k - φ' k) f := by
  rw [conv, conv, conv, ← integral_sub (integrable_conv_integrand μ hφ f)
    (integrable_conv_integrand μ hφ' f)]
  simp only [sub_smul]

omit [T2Space G] in
theorem conv_add {φ : G → ℝ} (hφ : Integrable φ μ) (f f' : Lp ℝ 1 μ) :
    conv μ φ (f + f') = conv μ φ f + conv μ φ f' := by
  rw [conv, conv, conv, ← integral_add (integrable_conv_integrand μ hφ f)
    (integrable_conv_integrand μ hφ f')]
  simp only [map_add, smul_add]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem conv_smul (φ : G → ℝ) (c : ℝ) (f : Lp ℝ 1 μ) : conv μ φ (c • f) = c • conv μ φ f := by
  rw [conv, conv, ← integral_smul]
  simp only [map_smul, smul_comm (φ _) c]

omit [T2Space G] in
theorem leftRegularL1_conv (g : G) {φ : G → ℝ} (hφ : Integrable φ μ) (f : Lp ℝ 1 μ) :
    leftRegularL1 μ g (conv μ φ f) = conv μ (fun k => φ (g⁻¹ * k)) f := by
  rw [conv, ← (leftRegularL1 μ g).integral_comp_comm (integrable_conv_integrand μ hφ f)]
  simp only [map_smul, ← leftRegularL1_mul]
  rw [conv]
  have h := integral_mul_left_eq_self (μ := μ) (fun k => φ (g⁻¹ * k) • leftRegularL1 μ k f) g
  simp only [inv_mul_cancel_left] at h
  exact h

omit [T2Space G] in
theorem clm_conv (Λ : Lp ℝ 1 μ →L[ℝ] ℝ) {φ : G → ℝ} (hφ : Integrable φ μ) (f : Lp ℝ 1 μ) :
    Λ (conv μ φ f) = ∫ k, φ k * Λ (leftRegularL1 μ k f) ∂μ := by
  rw [conv, ← Λ.integral_comp_comm (integrable_conv_integrand μ hφ f)]
  simp only [map_smul, smul_eq_mul]

def densities : Set (Lp ℝ 1 μ) :=
  {f | ∃ ψ : G → ℝ, ∃ h : IsDensity μ ψ, f = h.integrable.toL1 ψ}

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem convex_densities : Convex ℝ (densities μ) := by
  rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨ψ', hψ', rfl⟩ a b ha hb hab
  have hd : IsDensity μ (fun k => a * ψ k + b * ψ' k) :=
    ⟨(continuous_const.mul hψ.1).add (continuous_const.mul hψ'.1),
      (hψ.2.1.mul_left).add hψ'.2.1.mul_left,
      fun k => add_nonneg (mul_nonneg ha (hψ.2.2.1 k)) (mul_nonneg hb (hψ'.2.2.1 k)), by
        rw [integral_add (hψ.integrable.const_mul a) (hψ'.integrable.const_mul b),
          integral_const_mul, integral_const_mul, hψ.2.2.2, hψ'.2.2.2, mul_one, mul_one, hab]⟩
  refine ⟨_, hd, ?_⟩
  rw [← Integrable.toL1_smul', ← Integrable.toL1_smul', ← Integrable.toL1_add]
  rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem leftRegularL1_mem_densities (g : G) {f : Lp ℝ 1 μ} (hf : f ∈ densities μ) :
    leftRegularL1 μ g f ∈ densities μ := by
  obtain ⟨ψ, hψ, rfl⟩ := hf
  exact ⟨_, isDensity_translate μ hψ g⁻¹, leftRegularL1_toL1 μ g hψ.integrable⟩

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem norm_density {f : Lp ℝ 1 μ} (hf : f ∈ densities μ) : ‖f‖ = 1 := by
  obtain ⟨ψ, hψ, rfl⟩ := hf
  rw [norm_toL1_eq]
  simp_rw [abs_of_nonneg (hψ.2.2.1 _)]
  exact hψ.2.2.2

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem eval_finset_sum (m : InvariantRUCMean G) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → G → ℝ) (hf : ∀ i ∈ s, BoundedRightUniform (f i)) :
    BoundedRightUniform (fun x => ∑ i ∈ s, f i x) ∧
      m.eval (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m.eval (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨BoundedRightUniform.const 0, m.const 0⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨hfa.add h1, by rw [m.add hfa h1, h2]⟩

theorem reiter_finite [μ.InnerRegular] (m : InvariantRUCMean G) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (φ : ι → G → ℝ) (hφ : ∀ i, IsDensity μ (φ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ densities μ, ∀ i, ‖conv μ (φ i) f - f‖ ≤ ε := by
  by_contra H
  push Not at H
  let T : Lp ℝ 1 μ → (ι → Lp ℝ 1 μ) := fun f i => conv μ (φ i) f - f
  have hconv : Convex ℝ (T '' densities μ) := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ a b ha hb hab
    refine ⟨a • f + b • f', convex_densities μ hf hf' ha hb hab, ?_⟩
    funext i
    simp only [T, conv_add μ (hφ i).integrable, conv_smul, Pi.add_apply, Pi.smul_apply, smul_sub]
    abel
  have h0 : (0 : ι → Lp ℝ 1 μ) ∉ closure (T '' densities μ) := by
    have hsub : closure (T '' densities μ) ⊆ {t | ε ≤ ‖t‖} :=
      closure_minimal (by
        rintro _ ⟨f, hf, rfl⟩
        obtain ⟨i, hi⟩ := H f hf
        exact hi.le.trans (norm_le_pi_norm (T f) i))
        (isClosed_le continuous_const continuous_norm)
    intro h
    have h' : ε ≤ ‖(0 : ι → Lp ℝ 1 μ)‖ := hsub h
    rw [norm_zero] at h'
    linarith
  obtain ⟨Φ, u, hΦ, hu⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure h0
  rw [map_zero] at hu
  let Λ : ι → Lp ℝ 1 μ →L[ℝ] ℝ := fun i =>
    Φ.comp (ContinuousLinearMap.single ℝ (fun _ : ι => Lp ℝ 1 μ) i)
  obtain ⟨ψ0, hψ0⟩ := exists_isDensity μ
  let f0 := hψ0.integrable.toL1 ψ0
  have hf0 : f0 ∈ densities μ := ⟨ψ0, hψ0, rfl⟩
  let F : ι → G → ℝ := fun i x => Λ i (leftRegularL1 μ x f0)
  have hFc : ∀ i, Continuous (F i) := fun i => (Λ i).continuous.comp (continuous_leftRegularL1 μ f0)
  have hFb : ∀ i x, |F i x| ≤ ‖Λ i‖ * ‖f0‖ := fun i x => by
    rw [← Real.norm_eq_abs, ← norm_leftRegularL1 μ x f0]
    exact (Λ i).le_opNorm _
  have hineq : ∀ x, ∑ i, (leftAvg μ (φ i) (F i) x - F i x) < u := by
    intro x
    have hx := hΦ (T (leftRegularL1 μ x f0)) (subset_closure ⟨_, leftRegularL1_mem_densities μ x hf0, rfl⟩)
    rw [← ContinuousLinearMap.sum_comp_single (L := Φ) (v := T (leftRegularL1 μ x f0))] at hx
    convert hx using 2 with i
    simp only [T, Λ, F, map_sub, clm_conv μ _ (hφ i).integrable, leftAvg, leftRegularL1_mul]
  have hAc : ∀ i, Continuous (leftAvg μ (φ i) (F i)) := fun i =>
    (bru_leftAvg μ (hφ i).1 (hφ i).2.1 (hFc i) (hFb i)).continuous
  have hAb : ∀ i x, |leftAvg μ (φ i) (F i) x| ≤ (‖Λ i‖ * ‖f0‖) * ∫ k, |φ i k| ∂μ :=
    fun i => abs_leftAvg_le μ (hφ i).1 (hφ i).2.1 (hFb i)
  let a : ι → G → ℝ := fun i x =>
    leftAvg μ ψ0 (leftAvg μ (φ i) (F i)) x + (-1) * leftAvg μ ψ0 (F i) x
  have ha : ∀ i, BoundedRightUniform (a i) := fun i =>
    (bru_leftAvg μ hψ0.1 hψ0.2.1 (hAc i) (hAb i)).add
      ((bru_leftAvg μ hψ0.1 hψ0.2.1 (hFc i) (hFb i)).smul (-1))
  have hmean : ∀ i, m.eval (a i) = 0 := fun i => by
    rw [m.add (bru_leftAvg μ hψ0.1 hψ0.2.1 (hAc i) (hAb i))
      ((bru_leftAvg μ hψ0.1 hψ0.2.1 (hFc i) (hFb i)).smul (-1)),
      m.smul (-1) (bru_leftAvg μ hψ0.1 hψ0.2.1 (hFc i) (hFb i)),
      mean_leftAvg μ m hψ0.1 hψ0.2.1 hψ0.2.2.2 (bru_leftAvg μ (hφ i).1 (hφ i).2.1 (hFc i) (hFb i)),
      mean_leftAvg_eq μ m (hφ i).1 (hφ i).2.1 (hφ i).2.2.2 hψ0.1 hψ0.2.1 hψ0.2.2.2 (hFc i) (hFb i)]
    ring
  have hle : ∀ x, ∑ i, a i x ≤ u := by
    intro x
    have hint : ∀ i, Integrable (fun k => ψ0 k * (leftAvg μ (φ i) (F i) (k * x) - F i (k * x))) μ :=
      fun i => integrable_mul_comp μ hψ0.1 hψ0.2.1 ((hAc i).sub (hFc i)) x
    have hsum : ∑ i, a i x = ∫ k, ψ0 k * ∑ i, (leftAvg μ (φ i) (F i) (k * x) - F i (k * x)) ∂μ := by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => hint i]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : leftAvg μ ψ0 (leftAvg μ (φ i) (F i)) x =
          ∫ k, ψ0 k * leftAvg μ (φ i) (F i) (k * x) ∂μ := rfl
      have e2 : leftAvg μ ψ0 (F i) x = ∫ k, ψ0 k * F i (k * x) ∂μ := rfl
      simp only [a, e1, e2, mul_sub]
      rw [integral_sub (integrable_mul_comp μ hψ0.1 hψ0.2.1 (hAc i) x)
        (integrable_mul_comp μ hψ0.1 hψ0.2.1 (hFc i) x)]
      ring
    rw [hsum]
    calc ∫ k, ψ0 k * ∑ i, (leftAvg μ (φ i) (F i) (k * x) - F i (k * x)) ∂μ
        ≤ ∫ k, ψ0 k * u ∂μ := by
          refine integral_mono (integrable_mul_comp μ hψ0.1 hψ0.2.1
            (continuous_finsetSum _ fun i _ => (hAc i).sub (hFc i)) x)
            (hψ0.integrable.mul_const u) fun k => ?_
          exact mul_le_mul_of_nonneg_left (hineq (k * x)).le (hψ0.2.2.1 k)
      _ = u := by rw [integral_mul_const, hψ0.2.2.2, one_mul]
  obtain ⟨hsb, hse⟩ := eval_finset_sum m Finset.univ a fun i _ => ha i
  have hm := m.mono hsb (BoundedRightUniform.const u) hle
  rw [hse, m.const] at hm
  simp only [hmean, Finset.sum_const_zero] at hm
  linarith

theorem reiter [μ.InnerRegular] (m : InvariantRUCMean G) {K : Set G} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ ψ : G → ℝ, IsDensity μ ψ ∧ ∀ g ∈ K, ∫ x, |ψ (g⁻¹ * x) - ψ x| ∂μ ≤ ε := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isDensity μ
  have hε3 : 0 < ε / 3 := by linarith
  have hV := (tendsto_translate_integral μ hφ.1 hφ.2.1).eventually (gt_mem_nhds hε3)
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover (fun g => g • {v | ∫ j, |φ (v⁻¹ * j) - φ j| ∂μ < ε / 3})
    (fun g _ => by simpa using (smul_mem_nhds_smul_iff g (a := (1 : G))).2 hV)
  let φ' : Option t → G → ℝ := fun o => o.elim φ fun g k => φ ((g : G)⁻¹ * k)
  have hφ' : ∀ o, IsDensity μ (φ' o) := by
    rintro (_ | g)
    · exact hφ
    · exact isDensity_translate μ hφ _
  obtain ⟨f, hf, hfε⟩ := reiter_finite μ m φ' hφ' hε3
  have hf1 := norm_density μ hf
  obtain ⟨ψ, hψ, rfl⟩ := hf
  refine ⟨ψ, hψ, fun g hg => ?_⟩
  obtain ⟨g₀, hg₀t, hgV⟩ := mem_iUnion₂.1 (hcover hg)
  obtain ⟨v, hv, rfl⟩ := hgV
  set f := hψ.integrable.toL1 ψ with hfdef
  have hconvg : ∀ g' : G, Integrable (fun k => φ (g'⁻¹ * k)) μ := fun g' =>
    (isDensity_translate μ hφ g'⁻¹).integrable
  have h1 : ‖leftRegularL1 μ (g₀ • v) f - leftRegularL1 μ (g₀ • v) (conv μ φ f)‖ ≤ ε / 3 := by
    rw [← map_sub, norm_leftRegularL1, norm_sub_rev]
    exact hfε none
  have h2 : ‖leftRegularL1 μ (g₀ • v) (conv μ φ f) - conv μ (fun k => φ (g₀⁻¹ * k)) f‖ ≤ ε / 3 := by
    rw [leftRegularL1_conv μ _ hφ.integrable, conv_sub_conv μ (hconvg _) (hconvg _)]
    refine (norm_conv_le μ ((hconvg _).sub (hconvg _)) f).trans ?_
    rw [hf1, mul_one]
    have hsub := integral_mul_left_eq_self (μ := μ)
      (fun k => |φ ((g₀ • v)⁻¹ * k) - φ (g₀⁻¹ * k)|) g₀
    simp only [smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hsub
    simp only [Pi.sub_apply, smul_eq_mul, mul_inv_rev, mul_assoc]
    rw [← hsub]
    exact hv.le
  have h3 : ‖conv μ (fun k => φ (g₀⁻¹ * k)) f - f‖ ≤ ε / 3 := hfε (some ⟨g₀, hg₀t⟩)
  have htot : ‖leftRegularL1 μ (g₀ • v) f - f‖ ≤ ε := by
    have e1 := norm_sub_le_norm_sub_add_norm_sub (leftRegularL1 μ (g₀ • v) f)
      (leftRegularL1 μ (g₀ • v) (conv μ φ f)) f
    have e2 := norm_sub_le_norm_sub_add_norm_sub (leftRegularL1 μ (g₀ • v) (conv μ φ f))
      (conv μ (fun k => φ (g₀⁻¹ * k)) f) f
    linarith
  rw [hfdef, leftRegularL1_toL1, ← Integrable.toL1_sub, norm_toL1_eq] at htot
  exact htot

end Bost.Amenable
