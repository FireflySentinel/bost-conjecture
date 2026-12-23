module

public import Bost.Amenable.HigsonKasparovContinuousOperator
public import Bost.Amenable.HigsonKasparovAverageProperties

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped CStarAlgebra ComplexOrder Pointwise

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {A B : Bost.KK.Obj.{u} ℂ G} (c : OddCycle A B)
  (hs : star c.operator = c.operator)
  (h : G → ℝ) (hhc : Continuous h) (hhs : HasCompactSupport h) (h0 : ∀ g, 0 ≤ h g)
  (h1 : ∫ g, h g ∂μ = 1)

local notation "V" => c.target.module.hilbert.V

local instance mollifiedOrder : PartialOrder B.alg.carrier := CStarAlgebra.spectralOrder _
local instance mollifiedStarOrder : StarOrderedRing B.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def translated (g : G) (x : V) : V := (c.target.module.translate g c.operator).val x

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_translated (x : V) : Continuous fun g => translated c g x := by
  have := c.target.continuous
  have h1 : Continuous fun g : G => c.operator.val (c.target.module.act g⁻¹ x) :=
    c.operator.val.continuous.comp
      ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit
        (E := c.target.module) x).comp continuous_inv)
  refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  set y := fun g : G => c.operator.val (c.target.module.act g⁻¹ x) with hy
  have h2 : Tendsto (fun g => ‖y g - y g₀‖ +
      ‖c.target.module.act g (y g₀) - c.target.module.act g₀ (y g₀)‖) (𝓝 g₀) (𝓝 0) := by
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp (h1.tendsto g₀)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp
        ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit
          (E := c.target.module) (y g₀)).tendsto g₀))
    rwa [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h2
  change ‖c.target.module.act g (y g) - c.target.module.act g₀ (y g₀)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c.target.module.act g (y g₀)) _).trans
    (add_le_add (le_of_eq ?_) le_rfl)
  rw [← map_sub, (c.target.module.act g).norm_map]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem norm_translated_le (g : G) (x : V) : ‖translated c g x‖ ≤ ‖c.operator.val‖ * ‖x‖ := by
  change ‖c.target.module.act g (c.operator.val (c.target.module.act g⁻¹ x))‖ ≤ _
  rw [(c.target.module.act g).norm_map]
  exact (c.operator.val.le_opNorm _).trans_eq
    (congrArg (‖c.operator.val‖ * ·) ((c.target.module.act g⁻¹).norm_map x))

include hhc hhs in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsHaarMeasure μ] in
theorem integrable_translated [IsFiniteMeasureOnCompacts μ] (x : V) :
    Integrable (fun g => h g • translated c g x) μ :=
  (hhc.smul (continuous_translated c x)).integrable_of_hasCompactSupport hhs.smul_right

def mollifiedOperator : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ g, h g • translated c g x ∂μ
      map_add' := fun x y => by
        rw [← integral_add (integrable_translated μ c h hhc hhs x)
          (integrable_translated μ c h hhc hhs y)]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        change h g • (c.target.module.translate g c.operator).val (x + y) = _
        rw [map_add, smul_add]
        rfl
      map_smul' := fun z x => by
        change ∫ g, h g • translated c g (z • x) ∂μ = z • ∫ g, h g • translated c g x ∂μ
        rw [← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        change h g • (c.target.module.translate g c.operator).val (z • x) = _
        rw [map_smul, smul_comm]
        rfl }
    ‖c.operator.val‖ fun x => by
      change ‖∫ g, h g • translated c g x ∂μ‖ ≤ ‖c.operator.val‖ * ‖x‖
      have hi : Integrable (fun g => h g * (‖c.operator.val‖ * ‖x‖)) μ :=
        (hhc.integrable_of_hasCompactSupport hhs).mul_const _
      refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun g => ?_)).trans_eq ?_
      · rw [norm_smul, Real.norm_of_nonneg (h0 g)]
        exact mul_le_mul_of_nonneg_left (norm_translated_le c g x) (h0 g)
      · rw [integral_mul_const, h1, one_mul]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem mollifiedOperator_apply (x : V) :
    mollifiedOperator μ c h hhc hhs h0 h1 x = ∫ g, h g • translated c g x ∂μ := rfl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem inner_mollified (y x : V) :
    c.target.module.hilbert.inner y (mollifiedOperator μ c h hhc hhs h0 h1 x) =
      ∫ g, h g • c.target.module.hilbert.inner y (translated c g x) ∂μ := by
  let L := (c.target.module.hilbert.innerCLM y).restrictScalars ℝ
  have h2 := L.integral_comp_comm (integrable_translated μ c h hhc hhs x)
  refine Eq.trans h2.symm (integral_congr_ae (ae_of_all _ fun g => ?_))
  exact map_smul L (h g) (translated c g x)

include hs in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem mollifiedOperator_isAdjoint :
    c.target.module.hilbert.IsAdjoint (mollifiedOperator μ c h hhc hhs h0 h1)
      (mollifiedOperator μ c h hhc hhs h0 h1) := by
  intro x y
  have hself (g : G) (a b : V) : c.target.module.hilbert.inner (translated c g a) b =
      c.target.module.hilbert.inner a (translated c g b) := by
    have h2 := c.target.module.hilbert.isAdjoint_star
      (c.target.module.translate g c.operator) a b
    have h3 : star (c.target.module.translate g c.operator) =
        c.target.module.translate g c.operator := by
      have h4 : multiplierAction c.target.module g (star c.operator) =
          star (multiplierAction c.target.module g c.operator) :=
        IsometricAction.PreservesStar.map_star (α := multiplierAction c.target.module) g
          c.operator
      rw [hs] at h4
      exact h4.symm
    rwa [h3] at h2
  have hstar (f : G → B.alg.carrier) : star (∫ g, f g ∂μ) = ∫ g, star (f g) ∂μ :=
    ((starL' ℝ : B.alg.carrier ≃L[ℝ] B.alg.carrier).integral_comp_comm f).symm
  change c.target.module.hilbert.inner (mollifiedOperator μ c h hhc hhs h0 h1 x) y =
    c.target.module.hilbert.inner x (mollifiedOperator μ c h hhc hhs h0 h1 y)
  rw [← c.target.module.hilbert.inner_star, inner_mollified μ c h hhc hhs h0 h1,
    inner_mollified μ c h hhc hhs h0 h1, hstar]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  change star (h g • c.target.module.hilbert.inner y (translated c g x)) =
    h g • c.target.module.hilbert.inner x (translated c g y)
  rw [star_smul, star_trivial, c.target.module.hilbert.inner_star, hself]

def mollified : c.target.module.hilbert.adjointable :=
  ⟨mollifiedOperator μ c h hhc hhs h0 h1, mollifiedOperator μ c h hhc hhs h0 h1,
    mollifiedOperator_isAdjoint μ c hs h hhc hhs h0 h1⟩

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem mollified_selfAdjoint :
    star (mollified μ c hs h hhc hhs h0 h1) = mollified μ c hs h hhc hhs h0 h1 :=
  Subtype.ext ((c.target.module.hilbert.isAdjoint_star
    (mollified μ c hs h hhc hhs h0 h1)).unique
      (mollifiedOperator_isAdjoint μ c hs h hhc hhs h0 h1))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem translate_mollified (k : G) (x : V) :
    (c.target.module.translate k (mollified μ c hs h hhc hhs h0 h1)).val x =
      ∫ g, h (k⁻¹ * g) • translated c g x ∂μ := by
  let L := (c.target.module.act k).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  set y := c.target.module.act k⁻¹ x with hy
  have h2 := L.integral_comp_comm (integrable_translated μ c h hhc hhs y)
  change L (∫ g, h g • translated c g y ∂μ) = _
  rw [← h2]
  have h3 (g : G) : L (h g • translated c g y) = h (k⁻¹ * (k * g)) • translated c (k * g) x := by
    rw [map_smul, inv_mul_cancel_left]
    refine congrArg (h g • ·) ?_
    change c.target.module.act k (c.target.module.act g
        (c.operator.val (c.target.module.act g⁻¹ y))) =
      c.target.module.act (k * g) (c.operator.val (c.target.module.act (k * g)⁻¹ x))
    rw [mul_inv_rev, c.target.module.act_mul, c.target.module.act_mul, hy]
  refine (integral_congr_ae (ae_of_all _ h3)).trans ?_
  exact integral_mul_left_eq_self (fun g => h (k⁻¹ * g) • translated c g x) k

include hhc hhs in
theorem tendsto_translation_defect :
    Tendsto (fun k : G => ∫ g, ‖h (k⁻¹ * g) - h g‖ ∂μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨K, hK, h1K⟩ := exists_compact_mem_nhds (1 : G)
  let S := K * tsupport h ∪ tsupport h
  have hS : IsCompact S := (hK.mul hhs).union hhs
  have hc : Continuous fun k : G => ∫ g in S, ‖h (k⁻¹ * g) - h g‖ ∂μ := by
    refine continuous_parametric_integral_of_continuous ?_ hS
    exact ((hhc.comp ((continuous_fst.inv).mul continuous_snd)).sub
      (hhc.comp continuous_snd)).norm
  have h1 : ∫ g in S, ‖h ((1 : G)⁻¹ * g) - h g‖ ∂μ = 0 := by
    simp only [inv_one, one_mul, sub_self, norm_zero, integral_zero]
  have h2 := hc.tendsto 1
  rw [h1] at h2
  refine h2.congr' ?_
  filter_upwards [h1K] with k hk
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_
  have h3 : h g = 0 := image_eq_zero_of_notMem_tsupport fun h => hg (Or.inr h)
  have h4 : h (k⁻¹ * g) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    refine hg (Or.inl ?_)
    have h5 := Set.mul_mem_mul hk h
    rwa [mul_inv_cancel_left] at h5
  rw [h3, h4, sub_self, norm_zero]

theorem continuous_translate_mollified :
    Continuous fun k : G => multiplierAction c.target.module k
      (mollified μ c hs h hhc hhs h0 h1) := by
  set Q := mollified μ c hs h hhc hhs h0 h1 with hQ
  have hb (k : G) : ‖multiplierAction c.target.module k Q - Q‖ ≤
      ‖c.operator.val‖ * ∫ g, ‖h (k⁻¹ * g) - h g‖ ∂μ := by
    have hi1 (x : V) : Integrable (fun g => h (k⁻¹ * g) • translated c g x) μ :=
      ((hhc.comp (continuous_const.mul continuous_id)).smul
        (continuous_translated c x)).integrable_of_hasCompactSupport
          (hhs.comp_homeomorph (Homeomorph.mulLeft k⁻¹)).smul_right
    have hn : 0 ≤ ‖c.operator.val‖ * ∫ g, ‖h (k⁻¹ * g) - h g‖ ∂μ :=
      mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hn fun x => ?_
    change ‖(c.target.module.translate k Q).val x - mollifiedOperator μ c h hhc hhs h0 h1 x‖ ≤ _
    rw [hQ, translate_mollified, mollifiedOperator_apply,
      ← integral_sub (hi1 x) (integrable_translated μ c h hhc hhs x)]
    have hi2 : Integrable (fun g => ‖h (k⁻¹ * g) - h g‖ * (‖c.operator.val‖ * ‖x‖)) μ :=
      (((hhc.comp (continuous_const.mul continuous_id)).sub
        hhc).norm.integrable_of_hasCompactSupport
          ((hhs.comp_homeomorph (Homeomorph.mulLeft k⁻¹)).sub hhs).norm).mul_const _
    refine (norm_integral_le_of_norm_le hi2 (ae_of_all _ fun g => ?_)).trans_eq ?_
    · rw [← sub_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_translated_le c g x) (norm_nonneg _)
    · rw [integral_mul_const]
      ring
  have h2 : Tendsto (fun k : G => multiplierAction c.target.module k Q) (𝓝 1) (𝓝 Q) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hb ?_)
    have h := (tendsto_translation_defect μ h hhc hhs).const_mul ‖c.operator.val‖
    rwa [mul_zero] at h
  refine continuous_iff_continuousAt.mpr fun k₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h3 : Tendsto (fun k : G => k₀⁻¹ * k) (𝓝 k₀) (𝓝 1) := by
    have h4 := (continuous_const_mul k₀⁻¹).tendsto k₀
    rwa [inv_mul_cancel] at h4
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (h2.comp h3)).congr fun k => ?_
  have h5 : multiplierAction c.target.module k Q =
      multiplierAction c.target.module k₀
        (multiplierAction c.target.module (k₀⁻¹ * k) Q) := by
    rw [← (multiplierAction c.target.module).mul_apply, mul_inv_cancel_left]
  change ‖multiplierAction c.target.module (k₀⁻¹ * k) Q - Q‖ = _
  rw [h5, ← map_sub, (multiplierAction c.target.module).norm_apply]

include hs h1 in
omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem mollified_compact (a : A.alg.carrier) :
    (c.representation a * (mollified μ c hs h hhc hhs h0 h1 - c.operator)).val ∈
      c.target.module.hilbert.compactOperators := by
  let T (g : G) : c.target.module.hilbert.adjointable :=
    c.representation a * (c.target.module.translate g c.operator - c.operator)
  have hT : Continuous fun g => (T g).val :=
    continuous_subtype_val.comp (c.continuous_translate a)
  have hi : Integrable (fun g => h g • (T g).val) μ :=
    (hhc.smul hT).integrable_of_hasCompactSupport hhs.smul_right
  have h2 : (c.representation a * (mollified μ c hs h hhc hhs h0 h1 - c.operator)).val =
      ∫ g, h g • (T g).val ∂μ := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.integral_apply hi]
    change (c.representation a).val (mollifiedOperator μ c h hhc hhs h0 h1 x - c.operator.val x) =
      ∫ g, h g • (c.representation a).val (translated c g x - c.operator.val x) ∂μ
    have h3 : mollifiedOperator μ c h hhc hhs h0 h1 x - c.operator.val x =
        ∫ g, h g • (translated c g x - c.operator.val x) ∂μ := by
      have h4 : ∫ g, h g • c.operator.val x ∂μ = c.operator.val x := by
        rw [integral_smul_const, h1, one_smul]
      have h5 : Integrable (fun g => h g • c.operator.val x) μ :=
        (hhc.integrable_of_hasCompactSupport hhs).smul_const _
      simp only [smul_sub]
      rw [integral_sub (integrable_translated μ c h hhc hhs x) h5, h4,
        mollifiedOperator_apply]
    have h6 : Integrable (fun g => h g • (translated c g x - c.operator.val x)) μ :=
      (hhc.smul ((continuous_translated c x).sub
        continuous_const)).integrable_of_hasCompactSupport hhs.smul_right
    rw [h3]
    let L := (c.representation a).val.restrictScalars ℝ
    refine (L.integral_comp_comm h6).symm.trans (integral_congr_ae (ae_of_all _ fun g => ?_))
    exact map_smul L (h g) _
  rw [h2]
  have : CompleteSpace (c.target.module.hilbert.V →L[ℂ] c.target.module.hilbert.V) :=
    inferInstance
  refine integral_mem_of_closed c.target.module.hilbert.compactOperators
    c.target.module.hilbert.isClosed_compactOperators hi fun g => ?_
  exact c.target.module.hilbert.compactOperators.smul_of_tower_mem (h g)
    (c.compact_translate g a)

end Bost.Amenable.HigsonKasparov.ProperExtension
