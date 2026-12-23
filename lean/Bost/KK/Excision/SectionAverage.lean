module

public import Definitions.Analytic.CutoffProjection
public import Definitions.LocallyCompact.C0Action
public import Bost.Amenable.HigsonKasparovCutoffFunction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic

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
  [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] (μ : Measure G) [IsHaarMeasure μ]
  (i : C(Z, Y)) (hi : ∀ (g : G) (z : Z), i (g • z) = g • i z)

local notation "τ" => zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Z) (A := ℂ)
local notation "τY" => zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Y) (A := ℂ)

structure AverageData where
  lift : C₀(Z, ℂ) →L[ℂ] C₀(Y, ℂ)
  lift_norm (f) : ‖lift f‖ ≤ ‖f‖
  lift_section (f) (z : Z) : lift f (i z) = f z
  lift_positive (f) : (∀ z, 0 ≤ f z) → ∀ y, 0 ≤ lift f y
  c : C(Y, ℝ)
  c' : C(Y, ℝ)
  c_nonneg (y) : 0 ≤ c y
  c'_nonneg (y) : 0 ≤ c' y
  c'_le (y) : c' y ≤ 1
  c_c' (y) : c y ≠ 0 → c' y = 1
  proper (K : Set Y) : IsCompact K → ∃ L : Set Y, IsCompact L ∧
    ∀ (g : G), ∀ x ∈ K, c' (g • x) ≠ 0 → g • x ∈ L
  integral_c (y) : ∫ g, c (g⁻¹ • y) ∂μ = 1

variable (D : AverageData μ i)

def cutMul : C₀(Z, ℂ) →L[ℂ] C₀(Z, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨⟨fun z => (D.c' (i z) : ℂ) * f z,
        (Complex.continuous_ofReal.comp (D.c'.continuous.comp i.continuous)).mul f.continuous⟩, by
        refine squeeze_zero_norm (fun z => ?_) (tendsto_norm_zero.comp
          (ZeroAtInftyContinuousMapClass.zero_at_infty f))
        change ‖(D.c' (i z) : ℂ) * f z‖ ≤ ‖f z‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.c'_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (D.c'_le _)⟩
      map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => mul_left_comm _ _ _ }
    1 fun f => by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z => ?_
      change ‖(D.c' (i z) : ℂ) * f z‖ ≤ ‖f‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.c'_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (D.c'_le _)).trans ?_
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF z

def piece (g : G) (f : C₀(Z, ℂ)) : C₀(Y, ℂ) := D.lift (cutMul μ i D (τ g⁻¹ f))

omit [BorelSpace G] [ProperSMul G Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [ContinuousSMul G Y] [IsHaarMeasure μ] in
theorem continuous_piece (f : C₀(Z, ℂ)) : Continuous fun g => piece μ i D g f :=
  D.lift.continuous.comp ((cutMul μ i D).continuous.comp
    ((IsometricAction.StronglyContinuous.continuous_orbit (α := τ) f).comp continuous_inv))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] [ProperSMul G Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y] [IsHaarMeasure μ] in
theorem norm_piece_le (g : G) (f : C₀(Z, ℂ)) : ‖piece μ i D g f‖ ≤ ‖f‖ := by
  refine (D.lift_norm _).trans ?_
  have h : ‖cutMul μ i D (τ g⁻¹ f)‖ ≤ ‖τ g⁻¹ f‖ :=
    ((cutMul μ i D).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) _).trans_eq
      (one_mul _)
  exact h.trans_eq ((τ).norm_toMonoidHom g⁻¹ f)

def integrand (f : C₀(Z, ℂ)) (y : Y) (g : G) : ℂ :=
  (D.c (g⁻¹ • y) : ℂ) * piece μ i D g f (g⁻¹ • y)

omit [BorelSpace G] [ProperSMul G Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [IsHaarMeasure μ] in
theorem continuous_integrand (f : C₀(Z, ℂ)) :
    Continuous fun x : Y × G => integrand μ i D f x.1 x.2 := by
  have h1 : Continuous fun x : Y × G => x.2⁻¹ • x.1 :=
    (continuous_inv.comp continuous_snd).smul continuous_fst
  have he : Continuous fun q : C₀(Y, ℂ) × Y => q.1 q.2 := by
    have h : Continuous fun q : BoundedContinuousFunction Y ℂ × Y => q.1 q.2 :=
      continuous_eval
    exact h.comp ((ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_fst).prodMk
      continuous_snd)
  exact (Complex.continuous_ofReal.comp (D.c.continuous.comp h1)).mul
    (he.comp (((continuous_piece μ i D f).comp continuous_snd).prodMk h1))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] [ProperSMul G Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y] [IsHaarMeasure μ] in
theorem norm_integrand_le (f : C₀(Z, ℂ)) (y : Y) (g : G) :
    ‖integrand μ i D f y g‖ ≤ D.c (g⁻¹ • y) * ‖f‖ := by
  rw [integrand, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.c_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (D.c_nonneg _)
  exact (BoundedContinuousFunction.norm_coe_le_norm (piece μ i D g f).toBCF _).trans
    (norm_piece_le μ i D g f)

omit [LocallyCompactSpace G] [BorelSpace G] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [ContinuousSMul G Y] [MulAction G Z] [ContinuousSMul G Z]
  [IsHaarMeasure μ] in
theorem exists_orbit_support (K : Set Y) (hK : IsCompact K) : ∃ S : Set G, IsCompact S ∧
    ∀ y ∈ K, ∀ g ∉ S, D.c (g⁻¹ • y) = 0 := by
  obtain ⟨L, hL, h⟩ := D.proper K hK
  refine ⟨_, Bost.Amenable.HigsonKasparov.ProperExtension.isCompact_inverse_transporter
    (G := G) hK hL, fun y hy g hg => ?_⟩
  by_contra hne
  have h1 : D.c' (g⁻¹ • y) ≠ 0 := by
    rw [D.c_c' _ hne]
    exact one_ne_zero
  exact hg ⟨y, hy, h g⁻¹ y hy h1⟩

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem integrable_integrand (f : C₀(Z, ℂ)) (y : Y) : Integrable (integrand μ i D f y) μ := by
  obtain ⟨S, hS, hz⟩ := exists_orbit_support μ i D {y} isCompact_singleton
  refine ((continuous_integrand μ i D f).comp (continuous_const.prodMk continuous_id)
    ).integrable_of_hasCompactSupport (HasCompactSupport.intro hS fun g hg => ?_)
  change integrand μ i D f y g = 0
  rw [integrand, hz y (mem_singleton y) g hg, Complex.ofReal_zero, zero_mul]

theorem continuous_average (f : C₀(Z, ℂ)) :
    Continuous fun y => ∫ g, integrand μ i D f y g ∂μ := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  obtain ⟨V, hV, hyV⟩ := exists_compact_mem_nhds y₀
  obtain ⟨S, hS, hz⟩ := exists_orbit_support μ i D V hV
  have he : Continuous fun y => ∫ g in S, integrand μ i D f y g ∂μ :=
    continuous_parametric_integral_of_continuous (continuous_integrand μ i D f) hS
  refine he.continuousAt.congr ?_
  filter_upwards [hyV] with y hy
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_
  rw [integrand, hz y hy g hg, Complex.ofReal_zero, zero_mul]

omit [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [MulAction G Z] [ContinuousSMul G Z] in
theorem integrable_c (y : Y) : Integrable (fun g => D.c (g⁻¹ • y)) μ := by
  obtain ⟨S, hS, hz⟩ := exists_orbit_support μ i D {y} isCompact_singleton
  refine (D.c.continuous.comp (continuous_inv.smul continuous_const)
    ).integrable_of_hasCompactSupport (HasCompactSupport.intro hS fun g hg => ?_)
  exact hz y (mem_singleton y) g hg

omit [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem norm_average_le (f : C₀(Z, ℂ)) (y : Y) :
    ‖∫ g, integrand μ i D f y g ∂μ‖ ≤ ‖f‖ := by
  refine (norm_integral_le_of_norm_le ((integrable_c μ i D y).mul_const ‖f‖)
    (Eventually.of_forall fun g => norm_integrand_le μ i D f y g)).trans_eq ?_
  rw [integral_mul_const, D.integral_c, one_mul]

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem average_add (f f' : C₀(Z, ℂ)) (y : Y) :
    ∫ g, integrand μ i D (f + f') y g ∂μ =
      (∫ g, integrand μ i D f y g ∂μ) + ∫ g, integrand μ i D f' y g ∂μ := by
  rw [← integral_add (integrable_integrand μ i D f y) (integrable_integrand μ i D f' y)]
  refine congrArg _ (funext fun g => ?_)
  have h : piece μ i D g (f + f') = piece μ i D g f + piece μ i D g f' := by
    have h1 : τ g⁻¹ (f + f') = τ g⁻¹ f + τ g⁻¹ f' := map_add (τ g⁻¹) f f'
    rw [piece, h1, map_add, map_add]
    rfl
  rw [integrand, h, ZeroAtInftyContinuousMap.add_apply, mul_add]
  rfl

omit [LocallyCompactSpace G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
  [ProperSMul G Y] [IsHaarMeasure μ] [IsTopologicalGroup G] [BorelSpace G]
  [ContinuousSMul G Y] in
theorem average_smul (r : ℂ) (f : C₀(Z, ℂ)) (y : Y) :
    ∫ g, integrand μ i D (r • f) y g ∂μ = r * ∫ g, integrand μ i D f y g ∂μ := by
  rw [← integral_const_mul]
  refine congrArg _ (funext fun g => ?_)
  have h : piece μ i D g (r • f) = r • piece μ i D g f := by
    have h1 : τ g⁻¹ (r • f) = r • τ g⁻¹ f := (τ).smul_toMonoidHom g⁻¹ r f
    rw [piece, h1, map_smul, map_smul]
    rfl
  rw [integrand, h, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, mul_left_comm]
  rfl

end Bost.KK.Excision
