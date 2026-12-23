module

public import Bost.KK.Excision.SectionAverage

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ZeroAtInfty ComplexOrder

namespace Bost.KK.Excision

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Y Z : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] (μ : Measure G) [IsHaarMeasure μ]
  (i : C(Z, Y)) (hi : ∀ (g : G) (z : Z), i (g • z) = g • i z) (D : AverageData μ i)

local notation "τ" => zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Z) (A := ℂ)
local notation "τY" => zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ)

def averageBounded : C₀(Z, ℂ) →L[ℂ] BoundedContinuousFunction Y ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y => ∫ g, integrand μ i D f y g ∂μ) (continuous_average μ i D f) ‖f‖
        (norm_average_le μ i D f)
      map_add' := fun f f' => BoundedContinuousFunction.ext fun y => average_add μ i D f f' y
      map_smul' := fun r f => BoundedContinuousFunction.ext fun y => average_smul μ i D r f y }
    1 fun f => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (norm_average_le μ i D f)

theorem averageBounded_apply (f : C₀(Z, ℂ)) (y : Y) :
    averageBounded μ i D f y = ∫ g, integrand μ i D f y g ∂μ := rfl

theorem exists_compactSupport_near (f : C₀(Z, ℂ)) {e : ℝ} (he : 0 < e) :
    ∃ h : C₀(Z, ℂ), ‖h - f‖ ≤ e ∧ ∃ K : Set Z, IsCompact K ∧ ∀ z ∉ K, h z = 0 := by
  let w : Z → ℝ := fun z => max (‖f z‖ - e) 0 / max ‖f z‖ e
  have hd (z : Z) : 0 < max ‖f z‖ e := lt_of_lt_of_le he (le_max_right _ _)
  have hw : Continuous w :=
    ((f.continuous.norm.sub continuous_const).max continuous_const).div
      (f.continuous.norm.max continuous_const) fun z => (hd z).ne'
  have hw0 (z : Z) : 0 ≤ w z := div_nonneg (le_max_right _ _) (hd z).le
  have hw1 (z : Z) : w z ≤ 1 := by
    refine (div_le_one (hd z)).mpr (max_le ?_ (hd z).le)
    exact (sub_le_self _ he.le).trans (le_max_left _ _)
  have hnorm (z : Z) : ‖(w z : ℂ) * f z‖ ≤ ‖f z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 z)
  let h : C₀(Z, ℂ) := ⟨⟨fun z => (w z : ℂ) * f z,
    (Complex.continuous_ofReal.comp hw).mul f.continuous⟩,
    squeeze_zero_norm hnorm (tendsto_norm_zero.comp
      (ZeroAtInftyContinuousMapClass.zero_at_infty f))⟩
  have hdiff (z : Z) : ‖(w z : ℂ) * f z - f z‖ ≤ e := by
    have h1 : (w z : ℂ) * f z - f z = ((w z - 1 : ℝ) : ℂ) * f z := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hw1 z)), neg_sub]
    rcases le_total ‖f z‖ e with hz | hz
    · have h2 : w z = 0 := by
        change max (‖f z‖ - e) 0 / max ‖f z‖ e = 0
        rw [max_eq_right (sub_nonpos.mpr hz), zero_div]
      rw [h2, sub_zero, one_mul]
      exact hz
    · have h2 : w z = (‖f z‖ - e) / ‖f z‖ := by
        change max (‖f z‖ - e) 0 / max ‖f z‖ e = (‖f z‖ - e) / ‖f z‖
        rw [max_eq_left (sub_nonneg.mpr hz), max_eq_left hz]
      have h3 : ‖f z‖ ≠ 0 := (lt_of_lt_of_le he hz).ne'
      rw [h2, one_sub_div h3, sub_sub_cancel, div_mul_cancel₀ e h3]
  refine ⟨h, ?_, {z | e ≤ ‖f z‖}, ?_, fun z hz => ?_⟩
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le he.le).mpr hdiff
  · have h1 : {z | ‖f z‖ < e} ∈ cocompact Z := by
      have h2 := (ZeroAtInftyContinuousMapClass.zero_at_infty f).eventually
        (Metric.ball_mem_nhds (0 : ℂ) he)
      exact h2.mono fun z hz => by simpa only [Metric.mem_ball, dist_zero_right] using hz
    obtain ⟨L, hL, hsub⟩ := mem_cocompact.mp h1
    refine hL.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) fun z hz => ?_
    by_contra hzL
    have h3 : ‖f z‖ < e := hsub hzL
    exact absurd hz (not_le.mpr h3)
  · change (w z : ℂ) * f z = 0
    have h2 : ‖f z‖ - e ≤ 0 := sub_nonpos.mpr (le_of_lt (not_le.mp hz))
    have h3 : w z = 0 := by
      change max (‖f z‖ - e) 0 / max ‖f z‖ e = 0
      rw [max_eq_right h2, zero_div]
    rw [h3, Complex.ofReal_zero, zero_mul]

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem average_zeroAtInfty_of_compact (hi : ∀ (g : G) (z : Z), i (g • z) = g • i z)
    (f : C₀(Z, ℂ)) (K : Set Z) (hK : IsCompact K) (hf : ∀ z ∉ K, f z = 0) :
    Tendsto (fun y => ∫ g, integrand μ i D f y g ∂μ) (cocompact Y) (𝓝 0) := by
  obtain ⟨L, hL, hp⟩ := D.proper (i '' K) (hK.image i.continuous)
  let S : Set G := {g : G | ∃ x ∈ i '' K, g⁻¹ • x ∈ L}
  have hS : IsCompact S :=
    Bost.Amenable.HigsonKasparov.ProperExtension.isCompact_inverse_transporter (G := G)
      (hK.image i.continuous) hL
  have hz (g : G) (hg : g ∉ S) : piece μ i D g f = 0 := by
    have h : cutMul μ i D (τ g⁻¹ f) = 0 := by
      refine ZeroAtInftyContinuousMap.ext fun z => ?_
      change (D.c' (i z) : ℂ) * f ((g⁻¹)⁻¹ • z) = 0
      rw [inv_inv]
      by_cases h1 : D.c' (i z) = 0
      · rw [h1, Complex.ofReal_zero, zero_mul]
      by_cases h2 : g • z ∈ K
      · have h3 : D.c' (g⁻¹ • i (g • z)) ≠ 0 := by rwa [hi, inv_smul_smul]
        exact absurd ⟨i (g • z), mem_image_of_mem i h2,
          hp g⁻¹ _ (mem_image_of_mem i h2) h3⟩ hg
      · rw [hf _ h2, mul_zero]
    rw [piece, h, map_zero]
  have htb : TotallyBounded ((fun g => piece μ i D g f) '' S) :=
    (hS.image (continuous_piece μ i D f)).totallyBounded
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp htb (e / 4) (by positivity)
  have hM : ∀ᶠ x in cocompact Y, ∀ h ∈ t, ‖h x‖ < e / 4 := by
    refine (ht.eventually_all).mpr fun h _ => ?_
    have h2 := (ZeroAtInftyContinuousMapClass.zero_at_infty h).eventually
      (Metric.ball_mem_nhds (0 : ℂ) (show 0 < e / 4 by positivity))
    exact h2.mono fun x hx => by simpa only [Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨M, hMc, hMs⟩ := mem_cocompact.mp hM
  have hSM : IsCompact ((fun p : G × Y => p.1 • p.2) '' (S ×ˢ M)) :=
    (hS.prod hMc).image continuous_smul
  refine mem_of_superset hSM.compl_mem_cocompact fun y hy => ?_
  have hb (g : G) : ‖integrand μ i D f y g‖ ≤ D.c (g⁻¹ • y) * (e / 2) := by
    rw [integrand, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.c_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (D.c_nonneg _)
    by_cases hg : g ∈ S
    · have hM' : g⁻¹ • y ∉ M := fun h =>
        hy ⟨(g, g⁻¹ • y), ⟨hg, h⟩, smul_inv_smul g y⟩
      obtain ⟨h, hh⟩ := mem_iUnion.mp (hcover (mem_image_of_mem _ hg))
      obtain ⟨hht, hdist⟩ := mem_iUnion.mp hh
      have h1 : ‖h (g⁻¹ • y)‖ < e / 4 := hMs hM' h hht
      have h2 : ‖piece μ i D g f (g⁻¹ • y) - h (g⁻¹ • y)‖ ≤ ‖piece μ i D g f - h‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (piece μ i D g f - h).toBCF _
      have h3 : ‖piece μ i D g f - h‖ < e / 4 := by
        rw [← dist_eq_norm]
        exact hdist
      have h4 := norm_le_norm_add_norm_sub' (piece μ i D g f (g⁻¹ • y)) (h (g⁻¹ • y))
      linarith
    · rw [hz g hg, ZeroAtInftyContinuousMap.zero_apply, norm_zero]
      positivity
  change dist (∫ g, integrand μ i D f y g ∂μ) 0 < e
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((integrable_c μ i D y).mul_const (e / 2))
    (Eventually.of_forall hb)) ?_
  rw [integral_mul_const, D.integral_c, one_mul]
  exact half_lt_self he

theorem average_zeroAtInfty (hi : ∀ (g : G) (z : Z), i (g • z) = g • i z) (f : C₀(Z, ℂ)) :
    Tendsto (averageBounded μ i D f) (cocompact Y) (𝓝 0) := by
  have hc : IsClosed (range (ZeroAtInftyContinuousMap.toBCF : C₀(Y, ℂ) → _)) :=
    ZeroAtInftyContinuousMap.isClosed_range_toBCF
  have h : averageBounded μ i D f ∈
      range (ZeroAtInftyContinuousMap.toBCF : C₀(Y, ℂ) → _) := by
    have h1 : f ∈ closure
        {h : C₀(Z, ℂ) | averageBounded μ i D h ∈
          range (ZeroAtInftyContinuousMap.toBCF : C₀(Y, ℂ) → _)} := by
      refine Metric.mem_closure_iff.mpr fun e he => ?_
      obtain ⟨h, hh, K, hK, hz⟩ := exists_compactSupport_near f (half_pos he)
      refine ⟨h, ⟨⟨⟨averageBounded μ i D h, (averageBounded μ i D h).continuous⟩,
        average_zeroAtInfty_of_compact μ i D hi h K hK hz⟩, rfl⟩, ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact lt_of_le_of_lt hh (half_lt_self he)
    have h2 := (hc.preimage (averageBounded μ i D).continuous).closure_eq
    exact h2.le h1
  obtain ⟨F, hF⟩ := h
  rw [← hF]
  exact ZeroAtInftyContinuousMapClass.zero_at_infty F

def average (hi : ∀ (g : G) (z : Z), i (g • z) = g • i z) : C₀(Z, ℂ) →L[ℂ] C₀(Y, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨⟨averageBounded μ i D f, (averageBounded μ i D f).continuous⟩,
        average_zeroAtInfty μ i D hi f⟩
      map_add' := fun f f' => ZeroAtInftyContinuousMap.ext fun y => average_add μ i D f f' y
      map_smul' := fun r f => ZeroAtInftyContinuousMap.ext fun y => average_smul μ i D r f y }
    1 fun f => by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (norm_average_le μ i D f)

theorem average_apply (f : C₀(Z, ℂ)) (y : Y) :
    average μ i D hi f y = ∫ g, integrand μ i D f y g ∂μ := rfl

theorem norm_average (f : C₀(Z, ℂ)) : ‖average μ i D hi f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (norm_average_le μ i D f)

theorem average_section (f : C₀(Z, ℂ)) (z : Z) : average μ i D hi f (i z) = f z := by
  have h (g : G) : integrand μ i D f (i z) g = (D.c (g⁻¹ • i z) : ℂ) * f z := by
    have h1 : g⁻¹ • i z = i (g⁻¹ • z) := (hi _ _).symm
    have h2 : piece μ i D g f (i (g⁻¹ • z)) = (D.c' (i (g⁻¹ • z)) : ℂ) * f z := by
      rw [piece, D.lift_section]
      change (D.c' (i (g⁻¹ • z)) : ℂ) * f ((g⁻¹)⁻¹ • g⁻¹ • z) = _
      rw [inv_smul_smul]
    rw [integrand, h1, h2]
    by_cases h3 : D.c (i (g⁻¹ • z)) = 0
    · rw [h3, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [D.c_c' _ h3, Complex.ofReal_one, one_mul]
  rw [average_apply]
  simp only [h]
  rw [integral_mul_const, integral_complex_ofReal, D.integral_c, Complex.ofReal_one, one_mul]

theorem average_action (k : G) (f : C₀(Z, ℂ)) :
    average μ i D hi (τ k f) = τY k (average μ i D hi f) := by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  change average μ i D hi (τ k f) y = average μ i D hi f (k⁻¹ • y)
  rw [average_apply, average_apply,
    ← integral_mul_left_eq_self (fun g => integrand μ i D f (k⁻¹ • y) g) k⁻¹]
  refine congrArg _ (funext fun g => ?_)
  have h : τ g⁻¹ (τ k f) = τ (k⁻¹ * g)⁻¹ f := by
    refine ZeroAtInftyContinuousMap.ext fun z => ?_
    change f (k⁻¹ • (g⁻¹)⁻¹ • z) = f (((k⁻¹ * g)⁻¹)⁻¹ • z)
    rw [inv_inv, inv_inv, mul_smul]
  have h1 : (k⁻¹ * g)⁻¹ • k⁻¹ • y = g⁻¹ • y := by
    rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  rw [integrand, integrand, piece, piece, h, h1]

theorem average_positive (f : C₀(Z, ℂ)) (hf : ∀ z, 0 ≤ f z) (y : Y) :
    0 ≤ average μ i D hi f y := by
  have h (g : G) : integrand μ i D f y g =
      ((D.c (g⁻¹ • y) * (piece μ i D g f (g⁻¹ • y)).re : ℝ) : ℂ) ∧
        0 ≤ D.c (g⁻¹ • y) * (piece μ i D g f (g⁻¹ • y)).re := by
    have h1 : 0 ≤ piece μ i D g f (g⁻¹ • y) := by
      refine D.lift_positive _ (fun z => ?_) _
      change 0 ≤ (D.c' (i z) : ℂ) * f ((g⁻¹)⁻¹ • z)
      exact mul_nonneg (Complex.zero_le_real.mpr (D.c'_nonneg _)) (hf _)
    have h2 := Complex.nonneg_iff.mp h1
    refine ⟨?_, mul_nonneg (D.c_nonneg _) h2.1⟩
    rw [integrand, Complex.ofReal_mul]
    exact congrArg _ (Complex.ext rfl h2.2.symm)
  rw [average_apply]
  simp only [fun g => (h g).1]
  rw [integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun g => (h g).2)

end Bost.KK.Excision
