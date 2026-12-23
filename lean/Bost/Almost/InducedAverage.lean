module

public import Bost.Almost.InducedSections
public import Bost.LocallyCompact.ClosedInducedAveraging

@[expose] public section

noncomputable section
open scoped Pointwise BoundedContinuousFunction ZeroAtInfty
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {B : Type*} [NonUnitalCStarAlgebra B] {J : Subgroup G} [MeasurableSpace J] [BorelSpace J]
    {β : IsometricAction ℂ J B} (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    (μ : Measure J) [IsHaarMeasure μ]

def closedSectionAverageValue (f : C(G, E.hilbert.V)) (x : G) : E.hilbert.V :=
  ∫ k : J, E.act k (f (x * (k : G))) ∂μ

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace ↥J]
    [BorelSpace ↥J] in
private theorem continuous_sectionAverageIntegrand (f : C(G, E.hilbert.V)) :
    Continuous fun p : G × J => E.act p.2 (f (p.1 * (p.2 : G))) :=
  E.continuous_act.comp (continuous_snd.prodMk
    (f.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace ↥J] [BorelSpace ↥J] in
private theorem isClosedEmbedding_sectionSubgroup (hJ : IsClosed (J : Set G)) :
    IsClosedEmbedding (Subtype.val : J → G) := IsClosedEmbedding.subtypeVal (p := fun g : G => g ∈ J) hJ

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
private theorem integrable_closedSectionAverage (hJ : IsClosed (J : Set G))
    (f : C(G, E.hilbert.V)) (hf : HasCompactSupport f) (x : G) :
    Integrable (fun k : J => E.act k (f (x * (k : G)))) μ := by
  let S : Set G := {x⁻¹} * tsupport f
  let D : Set J := Subtype.val ⁻¹' S
  have hS : IsCompact S := isCompact_singleton.mul hf
  have hD : IsCompact D := (isClosedEmbedding_sectionSubgroup hJ).isCompact_preimage hS
  apply ((continuous_sectionAverageIntegrand E f).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply hD.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hD.isClosed
  intro k hk
  have hs : x * (k : G) ∈ tsupport f := by
    by_contra hn
    apply hk
    change E.act k (f (x * (k : G))) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero]
  exact ⟨x⁻¹, mem_singleton _, x * (k : G), hs, inv_mul_cancel_left _ _⟩

theorem continuous_closedSectionAverage (hJ : IsClosed (J : Set G))
    (f : C(G, E.hilbert.V)) (hf : HasCompactSupport f) : Continuous (closedSectionAverageValue E μ f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  let D : Set J := Subtype.val ⁻¹' (K⁻¹ * tsupport f)
  have hD : IsCompact D := (isClosedEmbedding_sectionSubgroup hJ).isCompact_preimage (hK.inv.mul hf)
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuous f.continuous
  apply continuousAt_of_dominated (bound := D.indicator fun _ => max 0 C)
  · exact Eventually.of_forall fun y => (integrable_closedSectionAverage E μ hJ f hf y).1
  · filter_upwards [hxK] with y hy
    apply ae_of_all
    intro k
    rw [LinearIsometryEquiv.norm_map]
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
      ((continuous_sectionAverageIntegrand E f).comp (continuous_id.prodMk continuous_const)).continuousAt

def closedSectionAverage (hJ : IsClosed (J : Set G)) (f : C(G, E.hilbert.V)) (hf : HasCompactSupport f) : C(G, E.hilbert.V) :=
  ⟨closedSectionAverageValue E μ f, continuous_closedSectionAverage E μ hJ f hf⟩

@[simp] theorem closedSectionAverage_apply (hJ : IsClosed (J : Set G)) (f : C(G, E.hilbert.V))
    (hf : HasCompactSupport f) (x : G) :
    closedSectionAverage E μ hJ f hf x = ∫ k : J, E.act k (f (x * (k : G))) ∂μ := rfl

theorem closedSectionAverage_equivariant (hJ : IsClosed (J : Set G)) (f : C(G, E.hilbert.V))
    (hf : HasCompactSupport f) (x : G) (k : J) :
    closedSectionAverage E μ hJ f hf (x * (k : G)) = E.act k⁻¹ (closedSectionAverage E μ hJ f hf x) := by
  let T := ((E.act k⁻¹).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  simp only [closedSectionAverage_apply]
  calc
    _ = ∫ l : J, E.act (k⁻¹ * l) (f ((x * (k : G)) * ((k⁻¹ * l : J) : G))) ∂μ :=
      (integral_mul_left_eq_self (fun l : J => E.act l (f (x * (k : G) * (l : G)))) k⁻¹).symm
    _ = ∫ l : J, T (E.act l (f (x * (l : G)))) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro l
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left, E.act_mul]
      rfl
    _ = _ := T.integral_comp_comm (integrable_closedSectionAverage E μ hJ f hf x)

theorem closedSectionAverage_eq_zero_off_quotientSupport (hJ : IsClosed (J : Set G)) (f : C(G, E.hilbert.V))
    (hf : HasCompactSupport f) {x : G} (hx : (QuotientGroup.mk x : G ⧸ J) ∉ QuotientGroup.mk '' tsupport f) :
    closedSectionAverage E μ hJ f hf x = 0 := by
  rw [closedSectionAverage_apply]
  have h₀ (k : J) : E.act k (f (x * (k : G))) = 0 := by
    have hnot : x * (k : G) ∉ tsupport f := fun h =>
      hx ⟨x * k, h, QuotientGroup.mk_mul_of_mem x k.property⟩
    rw [image_eq_zero_of_notMem_tsupport hnot, map_zero]
  simp [h₀]


theorem closedSectionAverage_bound (hJ : IsClosed (J : Set G)) (f : C(G,E.hilbert.V)) (hf : HasCompactSupport f) :
    ∃ C ≥ 0, ∀ g : G, ‖closedSectionAverage E μ hJ f hf g‖ ≤ C := by
  let K : Set (G ⧸ J) := QuotientGroup.mk '' tsupport f
  have hK : IsCompact K := hf.image QuotientGroup.continuous_mk
  obtain ⟨D,hD,hKD⟩ := exists_isCompact_image_superset J hK
  obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn (closedSectionAverage E μ hJ f hf).continuous.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun g => ?_⟩
  by_cases hg : (g : G ⧸ J) ∈ K
  · obtain ⟨d,hd,hdg⟩ := hKD hg
    let k : J := ⟨d⁻¹*g,QuotientGroup.eq.1 hdg⟩
    have he : g = d*(k:G) := (mul_inv_cancel_left d g).symm
    rw [he,closedSectionAverage_equivariant,LinearIsometryEquiv.norm_map]
    exact (hC d hd).trans (le_max_right _ _)
  · rw [closedSectionAverage_eq_zero_off_quotientSupport E μ hJ f hf hg,norm_zero]
    exact le_max_left _ _

def inducedAverageSection (hJ : IsClosed (J : Set G)) (f : C(G,E.hilbert.V)) (hf : HasCompactSupport f) : InducedSections J E := by
  let C := (closedSectionAverage_bound E μ hJ f hf).choose
  have h := (closedSectionAverage_bound E μ hJ f hf).choose_spec.2
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (closedSectionAverage E μ hJ f hf) (closedSectionAverage E μ hJ f hf).continuous C h,⟨?_,?_⟩⟩
  · exact closedSectionAverage_equivariant E μ hJ f hf
  · intro ε hε
    exact ⟨QuotientGroup.mk '' tsupport f,hf.image QuotientGroup.continuous_mk,fun g hg => by change ‖closedSectionAverage E μ hJ f hf g‖ < ε; rw [closedSectionAverage_eq_zero_off_quotientSupport E μ hJ f hf hg,norm_zero]; exact hε⟩

@[simp] theorem inducedAverageSection_apply (hJ : IsClosed (J : Set G)) (f : C(G,E.hilbert.V)) (hf : HasCompactSupport f) (g : G) :
    (inducedAverageSection E μ hJ f hf).val g = closedSectionAverage E μ hJ f hf g := rfl

theorem exists_closedSectionAverage_base_close (hJ : IsClosed (J : Set G)) (a : E.hilbert.V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : C(G, E.hilbert.V)) (hf : HasCompactSupport f), ‖closedSectionAverage E μ hJ f hf 1 - a‖ < ε := by
  let W : Set J := {k | ‖E.act k a - a‖ < ε / 2}
  have hW : IsOpen W := isOpen_lt
    ((EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) a).sub continuous_const).norm continuous_const
  obtain ⟨U,hU,hWU⟩ := IsInducing.subtypeVal.isOpen_iff.mp hW
  have h1 : (1 : J) ∈ W := by
    change ‖E.act 1 a - a‖ < ε / 2
    rw [E.act_one, sub_self, norm_zero]
    exact half_pos hε
  have h1U : (1 : G) ∈ U := by
    change (1 : J) ∈ Subtype.val ⁻¹' U
    exact hWU.symm ▸ h1
  obtain ⟨ψ,hψ1,hψ0,hψK,hψNN⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) hU.isClosed_compl
    (disjoint_singleton_left.mpr (by simpa using h1U))
  have hψJ : HasCompactSupport (fun k : J => ψ (k : G)) := by
    apply ((isClosedEmbedding_sectionSubgroup hJ).isCompact_preimage hψK).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun _ h => subset_closure h) (isClosed_closure.preimage continuous_subtype_val)
  let m : ℝ := ∫ k : J, ψ (k : G) ∂μ
  have hm : 0 < m := (ψ.continuous.comp continuous_subtype_val).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hψJ (fun k => (hψNN k).1) (x := (1 : J)) (by
      change ψ 1 ≠ 0
      rw [hψ1 (mem_singleton 1)]
      exact one_ne_zero)
  let f : C(G, E.hilbert.V) := ⟨fun x => (ψ x / m) • a, (ψ.continuous.div_const m).smul continuous_const⟩
  have hf : HasCompactSupport f := hψK.comp_left (g := fun r : ℝ => (r / m) • a) (by simp)
  refine ⟨f,hf,?_⟩
  have hψI : Integrable (fun k : J => ψ (k : G) / m) μ :=
    ((ψ.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport hψJ).div_const m
  have hone : (∫ k : J, ψ (k : G) / m ∂μ) = 1 := by rw [integral_div, div_self hm.ne']
  have ha : (∫ k : J, (ψ (k : G) / m) • a ∂μ) = a := by rw [integral_smul_const, hone, one_smul]
  have hpoint (k : J) : E.act k (f (1 * (k : G))) - (ψ (k : G) / m) • a =
      (ψ (k : G) / m) • (E.act k a - a) := by
    rw [one_mul, smul_sub]
    exact congrArg (· - (ψ (k : G) / m) • a)
      ((((E.act k).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ).map_smul (ψ (k : G) / m) a)
  have hb := integrable_closedSectionAverage E μ hJ f hf 1
  have hEq : closedSectionAverage E μ hJ f hf 1 - a =
      ∫ k : J, (ψ (k : G) / m) • (E.act k a - a) ∂μ := calc
    _ = (∫ k : J, E.act k (f (1 * (k : G))) ∂μ) - (∫ k : J, (ψ (k : G) / m) • a ∂μ) :=
      congrArg₂ (· - ·) (closedSectionAverage_apply E μ hJ f hf 1) ha.symm
    _ = ∫ k : J, E.act k (f (1 * (k : G))) - (ψ (k : G) / m) • a ∂μ := (integral_sub hb (hψI.smul_const a)).symm
    _ = _ := integral_congr_ae (ae_of_all μ hpoint)
  have hInt : Integrable (fun k : J => (ψ (k : G) / m) • (E.act k a - a)) μ :=
    (hb.sub (hψI.smul_const a)).congr (ae_of_all μ hpoint)
  have hbound (k : J) : ‖(ψ (k : G) / m) • (E.act k a - a)‖ ≤ (ψ (k : G) / m) * (ε / 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hψNN k).1 hm.le)]
    by_cases hk : (k : G) ∈ U
    · have hw : k ∈ W := hWU ▸ (show k ∈ Subtype.val ⁻¹' U from hk)
      exact mul_le_mul_of_nonneg_left (show ‖E.act k a - a‖ ≤ ε / 2 from (show ‖E.act k a - a‖ < ε / 2 from hw).le)
        (div_nonneg (hψNN k).1 hm.le)
    · simp [hψ0 hk]
  calc
    _ = ‖∫ k : J, (ψ (k : G) / m) • (E.act k a - a) ∂μ‖ := congrArg norm hEq
    _ ≤ ∫ k : J, ‖(ψ (k : G) / m) • (E.act k a - a)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ k : J, (ψ (k : G) / m) * (ε / 2) ∂μ := integral_mono_ae hInt.norm (hψI.mul_const _)
      (ae_of_all μ hbound)
    _ = ε / 2 := by rw [integral_mul_const, hone, one_mul]
    _ < ε := half_lt_self hε

end Bost.Lafforgue.Dirac
