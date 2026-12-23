module

public import Bost.Amenable.HigsonKasparovCutoffFunction

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Topology Set

namespace Bost.KK.Excision

open Bost.Amenable.HigsonKasparov.ProperExtension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y] [ProperSMul G Y]
  (μ : Measure G) [IsHaarMeasure μ]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [LocallyCompactSpace G] [ContinuousSMul G Y] in
theorem orbit_support {b : C(Y, ℝ)}
    (hb : ∀ K : Set Y, IsCompact K → ∃ L : Set Y, IsCompact L ∧
      ∀ (g : G), ∀ x ∈ K, b (g • x) ≠ 0 → g • x ∈ L) (K : Set Y) (hK : IsCompact K) :
    ∃ S : Set G, IsCompact S ∧ ∀ h : Y → ℝ, (∀ y, h y ≠ 0 → b y ≠ 0) →
      ∀ x ∈ K, ∀ g ∉ S, h (g⁻¹ • x) = 0 := by
  obtain ⟨L, hL, h'⟩ := hb K hK
  refine ⟨{g : G | ∃ x ∈ K, g⁻¹ • x ∈ L}, isCompact_inverse_transporter hK hL,
    fun h hh x hx g hg => ?_⟩
  by_contra hne
  exact hg ⟨x, hx, h' g⁻¹ x hx (hh _ hne)⟩

omit [T2Space G] in
theorem continuous_orbitIntegral {b : C(Y, ℝ)}
    (hb : ∀ K : Set Y, IsCompact K → ∃ L : Set Y, IsCompact L ∧
      ∀ (g : G), ∀ x ∈ K, b (g • x) ≠ 0 → g • x ∈ L) (h : C(Y, ℝ))
    (hh : ∀ y, h y ≠ 0 → b y ≠ 0) : Continuous fun y => ∫ g, h (g⁻¹ • y) ∂μ := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  obtain ⟨V, hV, hyV⟩ := exists_compact_mem_nhds y₀
  obtain ⟨S, hS, hz⟩ := orbit_support hb V hV
  have he : Continuous fun y => ∫ g in S, h (g⁻¹ • y) ∂μ :=
    continuous_parametric_integral_of_continuous
      (f := fun (y : Y) (g : G) => h (g⁻¹ • y))
      (h.continuous.comp ((continuous_inv.comp continuous_snd).smul continuous_fst)) hS
  refine he.continuousAt.congr ?_
  filter_upwards [hyV] with y hy
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => hz h hh y hy g hg

omit [T2Space G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [ContinuousSMul G Y] [ProperSMul G Y] [TopologicalSpace Y] [LocallyCompactSpace G]
  [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [IsHaarMeasure μ] in
theorem orbitIntegral_invariant [MeasurableMul G] [μ.IsMulLeftInvariant] (h : Y → ℝ) (k : G)
    (y : Y) : ∫ g, h (g⁻¹ • k • y) ∂μ = ∫ g, h (g⁻¹ • y) ∂μ := by
  rw [← integral_mul_left_eq_self (fun g => h (g⁻¹ • k • y)) k]
  congr 1
  funext g
  rw [mul_inv_rev, mul_smul, inv_smul_smul]

omit [T2Space G] in
theorem exists_sectionWeights : ∃ c c' : C(Y, ℝ), (∀ y, 0 ≤ c y) ∧
    (∀ y, 0 ≤ c' y ∧ c' y ≤ 1) ∧ (∀ y, c y ≠ 0 → c' y = 1) ∧
    (∀ K : Set Y, IsCompact K → ∃ L : Set Y, IsCompact L ∧
      ∀ (g : G), ∀ x ∈ K, c' (g • x) ≠ 0 → g • x ∈ L) ∧
    ∀ y, ∫ g, c (g⁻¹ • y) ∂μ = 1 := by
  obtain ⟨b, hb0, hbp, hb1⟩ := exists_properCutoff (X := Y) μ
  have hc (y : Y) : Continuous fun g : G => b (g⁻¹ • y) :=
    b.continuous.comp (continuous_inv.smul continuous_const)
  have hcs (h : C(Y, ℝ)) (hh : ∀ y, h y ≠ 0 → b y ≠ 0) (y : Y) :
      HasCompactSupport fun g : G => h (g⁻¹ • y) := by
    obtain ⟨S, hS, hz⟩ := orbit_support hbp {y} isCompact_singleton
    exact HasCompactSupport.intro hS fun g hg => hz h hh y (mem_singleton y) g hg
  let b2 : C(Y, ℝ) := ⟨fun y => b y ^ 2, b.continuous.pow 2⟩
  have hb2 (y : Y) (hy : b2 y ≠ 0) : b y ≠ 0 := fun h => hy (by
    change b y ^ 2 = 0
    rw [h, zero_pow two_ne_zero])
  let τ : C(Y, ℝ) := ⟨fun y => (∫ g, b2 (g⁻¹ • y) ∂μ) / 2,
    (continuous_orbitIntegral μ hbp b2 hb2).div_const 2⟩
  have hτi (k : G) (y : Y) : τ (k • y) = τ y :=
    congrArg (· / 2) (orbitIntegral_invariant μ b2 k y)
  have hex (y : Y) : ∃ g : G, b (g⁻¹ • y) ≠ 0 := by
    by_contra h
    have h0 : ∫ g, b (g⁻¹ • y) ∂μ = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun g => not_not.mp (not_exists.mp h g))
    rw [hb1] at h0
    exact one_ne_zero h0
  have hτpos (y : Y) : 0 < τ y := by
    obtain ⟨g, hg⟩ := hex y
    refine div_pos ?_ two_pos
    refine (b2.continuous.comp (continuous_inv.smul continuous_const)
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := g) (hcs b2 hb2 y)
      (fun _ => sq_nonneg _) ?_
    exact pow_ne_zero 2 hg
  let c₁ : C(Y, ℝ) := ⟨fun y => max (b y - τ y) 0,
    (b.continuous.sub τ.continuous).max continuous_const⟩
  have hc₁ (y : Y) (hy : c₁ y ≠ 0) : τ y < b y := by
    by_contra h
    exact hy (max_eq_right (by linarith [not_lt.mp h]))
  have hc₁b (y : Y) (hy : c₁ y ≠ 0) : b y ≠ 0 := ((hτpos y).trans (hc₁ y hy)).ne'
  have hex₁ (y : Y) : ∃ g : G, c₁ (g⁻¹ • y) ≠ 0 := by
    by_contra h
    have hle (g : G) : b (g⁻¹ • y) ≤ τ y := by
      have h1 : c₁ (g⁻¹ • y) = 0 := not_not.mp (not_exists.mp h g)
      have h2 : b (g⁻¹ • y) - τ (g⁻¹ • y) ≤ 0 := (le_max_left _ _).trans h1.le
      rw [hτi] at h2
      linarith
    have h1 : ∫ g, b2 (g⁻¹ • y) ∂μ ≤ ∫ g, τ y * b (g⁻¹ • y) ∂μ := by
      refine integral_mono ((b2.continuous.comp (continuous_inv.smul continuous_const)
        ).integrable_of_hasCompactSupport (hcs b2 hb2 y))
        (((hc y).integrable_of_hasCompactSupport (hcs b (fun _ h => h) y)).const_mul _)
        fun g => ?_
      change b (g⁻¹ • y) ^ 2 ≤ τ y * b (g⁻¹ • y)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hle g) (hb0 _)
    rw [integral_const_mul, hb1, mul_one] at h1
    have h2 : τ y = (∫ g, b2 (g⁻¹ • y) ∂μ) / 2 := rfl
    have := hτpos y
    linarith
  let H : C(Y, ℝ) := ⟨fun y => ∫ g, c₁ (g⁻¹ • y) ∂μ,
    continuous_orbitIntegral μ hbp c₁ hc₁b⟩
  have hHpos (y : Y) : 0 < H y := by
    obtain ⟨g, hg⟩ := hex₁ y
    refine (c₁.continuous.comp (continuous_inv.smul continuous_const)
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := g) (hcs c₁ hc₁b y)
      (fun _ => le_max_right _ _) hg
  have hHi (k : G) (y : Y) : H (k • y) = H y := orbitIntegral_invariant μ c₁ k y
  let c : C(Y, ℝ) := ⟨fun y => c₁ y / H y, c₁.continuous.div H.continuous fun y => (hHpos y).ne'⟩
  let c' : C(Y, ℝ) := ⟨fun y => min 1 (b y / τ y),
    continuous_const.min (b.continuous.div τ.continuous fun y => (hτpos y).ne')⟩
  refine ⟨c, c', fun y => div_nonneg (le_max_right _ _) (hHpos y).le,
    fun y => ⟨le_min zero_le_one (div_nonneg (hb0 y) (hτpos y).le), min_le_left _ _⟩,
    fun y hy => ?_, fun K hK => ?_, fun y => ?_⟩
  · have h : c₁ y ≠ 0 := (div_ne_zero_iff.mp hy).1
    exact min_eq_left ((one_le_div (hτpos y)).mpr (hc₁ y h).le)
  · obtain ⟨L, hL, h⟩ := hbp K hK
    refine ⟨L, hL, fun g x hx hg => h g x hx fun h0 => hg ?_⟩
    change min 1 (b (g • x) / τ (g • x)) = 0
    rw [h0, zero_div, min_eq_right zero_le_one]
  · change ∫ g, c₁ (g⁻¹ • y) / H (g⁻¹ • y) ∂μ = 1
    simp only [hHi]
    rw [integral_div]
    exact div_self (hHpos y).ne'

end Bost.KK.Excision
