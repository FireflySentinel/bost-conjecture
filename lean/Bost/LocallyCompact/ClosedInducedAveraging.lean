module

public import Bost.LocallyCompact.HaarCutoffExistence
public import Bost.LocallyCompact.HaarConvolution
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

noncomputable section
open scoped Pointwise ZeroAtInfty
open Set Filter Topology MeasureTheory MeasureTheory.Measure

namespace Bost.Analytic

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
    {J : Subgroup G} [MeasurableSpace J] [BorelSpace J]
    (β : Bost.IsometricAction 𝕜 J A) [β.StronglyContinuous] (μ : Measure J) [IsHaarMeasure μ]

def closedInducedAverageValue (f : C(G, A)) (x : G) : A :=
  ∫ k : J, β k (f (x * (k : G))) ∂μ

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [NormedSpace ℝ A]
    [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [MeasurableSpace ↥J] [BorelSpace ↥J] in
private theorem continuous_inducedAverageIntegrand (f : C(G, A)) :
    Continuous fun p : G × J => β p.2 (f (p.1 * (p.2 : G))) :=
  β.continuous_uncurry.comp (continuous_snd.prodMk
    (f.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace ↥J] [BorelSpace ↥J] in
private theorem isClosedEmbedding_closedSubgroup (hJ : IsClosed (J : Set G)) :
    IsClosedEmbedding (Subtype.val : J → G) := IsClosedEmbedding.subtypeVal (p := fun g : G => g ∈ J) hJ

omit [LocallyCompactSpace G] [SecondCountableTopology G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [CompleteSpace A] in
private theorem integrable_closedInducedAverage (hJ : IsClosed (J : Set G))
    (f : C(G, A)) (hf : HasCompactSupport f) (x : G) :
    Integrable (fun k : J => β k (f (x * (k : G)))) μ := by
  let S : Set G := {x⁻¹} * tsupport f
  let D : Set J := Subtype.val ⁻¹' S
  have hS : IsCompact S := isCompact_singleton.mul hf
  have hD : IsCompact D := (isClosedEmbedding_closedSubgroup hJ).isCompact_preimage hS
  apply ((continuous_inducedAverageIntegrand β f).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply hD.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hD.isClosed
  intro k hk
  have hs : x * (k : G) ∈ tsupport f := by
    by_contra hn
    apply hk
    change β k (f (x * (k : G))) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero]
  exact ⟨x⁻¹, mem_singleton _, x * (k : G), hs, inv_mul_cancel_left _ _⟩

omit [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] in
theorem continuous_closedInducedAverage (hJ : IsClosed (J : Set G))
    (f : C(G, A)) (hf : HasCompactSupport f) : Continuous (closedInducedAverageValue β μ f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  let D : Set J := Subtype.val ⁻¹' (K⁻¹ * tsupport f)
  have hD : IsCompact D := (isClosedEmbedding_closedSubgroup hJ).isCompact_preimage (hK.inv.mul hf)
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuous f.continuous
  apply continuousAt_of_dominated (bound := D.indicator fun _ => max 0 C)
  · exact Eventually.of_forall fun y => (integrable_closedInducedAverage β μ hJ f hf y).1
  · filter_upwards [hxK] with y hy
    apply ae_of_all
    intro k
    rw [β.norm_apply]
    by_cases hk : k ∈ D
    · rw [indicator_of_mem hk]
      exact (hC _).trans (le_max_right _ _)
    · rw [indicator_of_notMem hk]
      have hs : y * (k : G) ∉ tsupport f := fun h =>
        hk ⟨y⁻¹, Set.mem_inv.mpr (by simpa using hy), y * (k : G), h, inv_mul_cancel_left _ _⟩
      rw [image_eq_zero_of_notMem_tsupport hs, norm_zero]
  · exact (integrableOn_const (C := max 0 C) (hD.measure_lt_top (μ := μ)).ne).integrable_indicator
      hD.isClosed.measurableSet
  · exact ae_of_all μ fun k =>
      ((continuous_inducedAverageIntegrand β f).comp (continuous_id.prodMk continuous_const)).continuousAt

def closedInducedAverage (hJ : IsClosed (J : Set G)) (f : C(G, A)) (hf : HasCompactSupport f) : C(G, A) :=
  ⟨closedInducedAverageValue β μ f, continuous_closedInducedAverage β μ hJ f hf⟩

omit [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] in
@[simp] theorem closedInducedAverage_apply (hJ : IsClosed (J : Set G)) (f : C(G, A))
    (hf : HasCompactSupport f) (x : G) :
    closedInducedAverage β μ hJ f hf x = ∫ k : J, β k (f (x * (k : G))) ∂μ := rfl

theorem closedInducedAverage_equivariant (hJ : IsClosed (J : Set G)) (f : C(G, A))
    (hf : HasCompactSupport f) (x : G) (k : J) :
    closedInducedAverage β μ hJ f hf (x * (k : G)) = β k⁻¹ (closedInducedAverage β μ hJ f hf x) := by
  let T := (β.toContinuousLinearMap k⁻¹).restrictScalars ℝ
  simp only [closedInducedAverage_apply]
  calc
    _ = ∫ l : J, β (k⁻¹ * l) (f ((x * (k : G)) * ((k⁻¹ * l : J) : G))) ∂μ :=
      (integral_mul_left_eq_self (fun l : J => β l (f (x * (k : G) * (l : G)))) k⁻¹).symm
    _ = ∫ l : J, T (β l (f (x * (l : G)))) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro l
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left, β.mul_apply]
      rfl
    _ = _ := T.integral_comp_comm (integrable_closedInducedAverage β μ hJ f hf x)

omit [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] in
theorem closedInducedAverage_eq_zero_off_quotientSupport (hJ : IsClosed (J : Set G)) (f : C(G, A))
    (hf : HasCompactSupport f) {x : G} (hx : (QuotientGroup.mk x : G ⧸ J) ∉ QuotientGroup.mk '' tsupport f) :
    closedInducedAverage β μ hJ f hf x = 0 := by
  rw [closedInducedAverage_apply]
  have h₀ (k : J) : β k (f (x * (k : G))) = 0 := by
    have hnot : x * (k : G) ∉ tsupport f := fun h =>
      hx ⟨x * k, h, QuotientGroup.mk_mul_of_mem x k.property⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, map_zero]
  simp [h₀]

omit [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] in
theorem closedInducedAverage_vanishes (hJ : IsClosed (J : Set G)) (f : C(G, A))
    (hf : HasCompactSupport f) :
    ∀ᶠ q : G ⧸ J in cocompact _, ∀ x : G, QuotientGroup.mk x = q →
      closedInducedAverage β μ hJ f hf x = 0 := by
  have hK := hf.image (QuotientGroup.continuous_mk (N := J))
  filter_upwards [hK.compl_mem_cocompact] with q hq x hx
  exact closedInducedAverage_eq_zero_off_quotientSupport β μ hJ f hf (hx ▸ hq)

def closedInducedAverageNorm (hJ : IsClosed (J : Set G)) (f : C(G, A)) (hf : HasCompactSupport f) :
    C₀(G ⧸ J, ℝ) := by
  let u : G ⧸ J → ℝ := Quotient.lift (fun x => ‖closedInducedAverage β μ hJ f hf x‖) fun x y h => by
    let k : J := ⟨x⁻¹ * y, (QuotientGroup.eq (s := J)).mp (Quotient.sound h)⟩
    have he : y = x * (k : G) := (mul_inv_cancel_left x y).symm
    rw [he, closedInducedAverage_equivariant, β.norm_apply]
  refine ⟨⟨u, (QuotientGroup.isQuotientMap_mk J).continuous_iff.mpr
    (closedInducedAverage β μ hJ f hf).continuous.norm⟩, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [closedInducedAverage_vanishes β μ hJ f hf] with q hq
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  change 0 = ‖closedInducedAverage β μ hJ f hf x‖
  rw [hq x rfl, norm_zero]

@[simp] theorem closedInducedAverageNorm_apply (hJ : IsClosed (J : Set G)) (f : C(G, A))
    (hf : HasCompactSupport f) (x : G) :
    closedInducedAverageNorm β μ hJ f hf (QuotientGroup.mk x) = ‖closedInducedAverage β μ hJ f hf x‖ := rfl

theorem exists_closedInducedAverage_base_close (hJ : IsClosed (J : Set G)) (a : A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : C(G, A)) (hf : HasCompactSupport f), ‖closedInducedAverage β μ hJ f hf 1 - a‖ < ε := by
  let W : Set J := {k | ‖β k a - a‖ < ε / 2}
  have hW : IsOpen W := isOpen_lt
    ((IsometricAction.StronglyContinuous.continuous_orbit (α := β) a).sub continuous_const).norm continuous_const
  obtain ⟨U,hU,hWU⟩ := IsInducing.subtypeVal.isOpen_iff.mp hW
  have h1 : (1 : J) ∈ W := by
    change ‖β 1 a - a‖ < ε / 2
    rw [β.one_apply, sub_self, norm_zero]
    exact half_pos hε
  have h1U : (1 : G) ∈ U := by
    change (1 : J) ∈ Subtype.val ⁻¹' U
    exact hWU.symm ▸ h1
  obtain ⟨ψ,hψ1,hψ0,hψK,hψNN⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) hU.isClosed_compl
    (disjoint_singleton_left.mpr (by simpa using h1U))
  have hψJ : HasCompactSupport (fun k : J => ψ (k : G)) := by
    apply ((isClosedEmbedding_closedSubgroup hJ).isCompact_preimage hψK).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun _ h => subset_closure h) (isClosed_closure.preimage continuous_subtype_val)
  let m : ℝ := ∫ k : J, ψ (k : G) ∂μ
  have hm : 0 < m := (ψ.continuous.comp continuous_subtype_val).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hψJ (fun k => (hψNN k).1) (x := (1 : J)) (by
      change ψ 1 ≠ 0
      rw [hψ1 (mem_singleton 1)]
      exact one_ne_zero)
  let f : C(G, A) := ⟨fun x => (ψ x / m) • a, (ψ.continuous.div_const m).smul continuous_const⟩
  have hf : HasCompactSupport f := hψK.comp_left (g := fun r : ℝ => (r / m) • a) (by simp)
  refine ⟨f,hf,?_⟩
  have hψI : Integrable (fun k : J => ψ (k : G) / m) μ :=
    ((ψ.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport hψJ).div_const m
  have hone : (∫ k : J, ψ (k : G) / m ∂μ) = 1 := by rw [integral_div, div_self hm.ne']
  have ha : (∫ k : J, (ψ (k : G) / m) • a ∂μ) = a := by rw [integral_smul_const, hone, one_smul]
  have hpoint (k : J) : β k (f (1 * (k : G))) - (ψ (k : G) / m) • a =
      (ψ (k : G) / m) • (β k a - a) := by
    rw [one_mul, smul_sub]
    exact congrArg (· - (ψ (k : G) / m) • a)
      (((β.toContinuousLinearMap k).restrictScalars ℝ).map_smul (ψ (k : G) / m) a)
  have hb := integrable_closedInducedAverage β μ hJ f hf 1
  have hEq : closedInducedAverage β μ hJ f hf 1 - a =
      ∫ k : J, (ψ (k : G) / m) • (β k a - a) ∂μ := calc
    _ = (∫ k : J, β k (f (1 * (k : G))) ∂μ) - (∫ k : J, (ψ (k : G) / m) • a ∂μ) :=
      congrArg₂ (· - ·) (closedInducedAverage_apply β μ hJ f hf 1) ha.symm
    _ = ∫ k : J, β k (f (1 * (k : G))) - (ψ (k : G) / m) • a ∂μ := (integral_sub hb (hψI.smul_const a)).symm
    _ = _ := integral_congr_ae (ae_of_all μ hpoint)
  have hInt : Integrable (fun k : J => (ψ (k : G) / m) • (β k a - a)) μ :=
    (hb.sub (hψI.smul_const a)).congr (ae_of_all μ hpoint)
  have hbound (k : J) : ‖(ψ (k : G) / m) • (β k a - a)‖ ≤ (ψ (k : G) / m) * (ε / 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hψNN k).1 hm.le)]
    by_cases hk : (k : G) ∈ U
    · have hw : k ∈ W := hWU ▸ (show k ∈ Subtype.val ⁻¹' U from hk)
      exact mul_le_mul_of_nonneg_left (show ‖β k a - a‖ ≤ ε / 2 from (show ‖β k a - a‖ < ε / 2 from hw).le)
        (div_nonneg (hψNN k).1 hm.le)
    · simp [hψ0 hk]
  calc
    _ = ‖∫ k : J, (ψ (k : G) / m) • (β k a - a) ∂μ‖ := congrArg norm hEq
    _ ≤ ∫ k : J, ‖(ψ (k : G) / m) • (β k a - a)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ k : J, (ψ (k : G) / m) * (ε / 2) ∂μ := integral_mono_ae hInt.norm (hψI.mul_const _)
      (ae_of_all μ hbound)
    _ = ε / 2 := by rw [integral_mul_const, hone, one_mul]
    _ < ε := half_lt_self hε

end Bost.Analytic
