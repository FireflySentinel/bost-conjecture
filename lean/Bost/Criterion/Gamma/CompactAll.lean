module

public import Bost.Criterion.Gamma.CompactDense

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [ProperSMul G Y] (θ : CentralAction D Y)

local notation "B" => D.alg.carrier

local instance compactAllCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

theorem continuous_representation_val :
    Continuous fun x : reducedCarrier μ D => (representation μ D x).val := by
  have h : Continuous fun x : reducedCarrier μ D => representation μ D x :=
    AddMonoidHomClass.continuous_of_bound (representation μ D) 1 fun x => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le (representation μ D) x
  exact continuous_subtype_val.comp h

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space Y]
    [LocallyCompactSpace Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem continuous_multiply_val :
    Continuous fun f : C₀(Y,ℂ) => (multiplyRepresentation μ D (θ.hom f)).val := by
  have h₁ : Continuous fun f : C₀(Y,ℂ) => θ.hom f :=
    AddMonoidHomClass.continuous_of_bound θ.hom 1 fun x => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le θ.hom x
  have h₂ : Continuous fun m : 𝓜(ℂ, B) => multiplyRepresentation μ D m :=
    AddMonoidHomClass.continuous_of_bound (multiplyRepresentation μ D) 1 fun x => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le (multiplyRepresentation μ D) x
  exact continuous_subtype_val.comp (h₂.comp h₁)

omit [T2Space Y] [LocallyCompactSpace Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem continuous_operatorOfL1 (f : C₀(Y,ℂ)) :
    Continuous fun c : Lp B 1 μ => operatorOfL1 μ D θ f c := by
  have h₁ : Continuous fun c : Lp B 1 μ => universalRegularHaarComparison D.alg.action μ
      (show HaarCrossedProduct D.alg.action μ from c) :=
    AddMonoidHomClass.continuous_of_bound (universalRegularHaarComparison D.alg.action μ) 1
      fun x => by
        rw [one_mul]
        exact norm_universalRegularHaarComparison_le D.alg.action μ x
  exact continuous_const.clm_comp ((continuous_representation_val μ D).comp h₁)

def compactSubmodule : Submodule ℂ (Space μ D →L[ℂ] Space μ D) :=
  (coeffModule μ D).compactOperators

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem isClosed_compactSubmodule :
    IsClosed (compactSubmodule μ D : Set (Space μ D →L[ℂ] Space μ D)) :=
  (Submodule.isClosed_topologicalClosure
    (Submodule.span ℂ (Set.range fun p : (coeffModule μ D).V × (coeffModule μ D).V =>
      (coeffModule μ D).rankOne p.1 p.2)) :)

omit [T2Space Y] [LocallyCompactSpace Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem val_operatorOfL1 (f : C₀(Y,ℂ)) (c : Lp B 1 μ) (S : Space μ D) :
    operatorOfL1 μ D θ f c S = multiplyOp μ D (θ.hom f) (leftOp μ D
      (universalRegularHaarComparison D.alg.action μ
        (show HaarCrossedProduct D.alg.action μ from c)) S) := rfl

omit [T2Space Y] [LocallyCompactSpace Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem val_leftOp_comparison (c : Lp B 1 μ) (S : Space μ D) :
    val μ D (leftOp μ D (universalRegularHaarComparison D.alg.action μ
      (show HaarCrossedProduct D.alg.action μ from c)) S) =
      ((regularPair μ D).integratedHaar μ c).comp (val μ D S) := by
  rw [val_leftOp, val_comparison]

def operatorOfL1Linear (f : C₀(Y,ℂ)) : Lp B 1 μ →ₗ[ℂ] (Space μ D →L[ℂ] Space μ D) where
  toFun := operatorOfL1 μ D θ f
  map_add' a b := by
    refine ContinuousLinearMap.ext fun S => ?_
    rw [_root_.add_apply, val_operatorOfL1, val_operatorOfL1, val_operatorOfL1, ← map_add]
    refine congrArg (multiplyOp μ D (θ.hom f)) (val_injective μ D ?_)
    rw [val_add, val_leftOp_comparison, val_leftOp_comparison, val_leftOp_comparison, map_add,
      ContinuousLinearMap.add_comp]
  map_smul' r a := by
    refine ContinuousLinearMap.ext fun S => ?_
    rw [RingHom.id_apply, _root_.smul_apply, val_operatorOfL1, val_operatorOfL1, ← map_smul]
    refine congrArg (multiplyOp μ D (θ.hom f)) (val_injective μ D ?_)
    rw [val_smul, val_leftOp_comparison, val_leftOp_comparison, map_smul,
      ContinuousLinearMap.smul_comp]

def compactL1 : Submodule ℂ (Lp B 1 μ) :=
  ⨅ (f : C₀(Y,ℂ)) (_ : HasCompactSupport f),
    Submodule.comap (operatorOfL1Linear μ D θ f) (compactSubmodule μ D)

omit [T2Space Y] [LocallyCompactSpace Y] [ContinuousSMul G Y] [ProperSMul G Y] in
theorem mem_compactL1 (c : Lp B 1 μ) : c ∈ compactL1 μ D θ ↔
    ∀ f : C₀(Y,ℂ), HasCompactSupport f → operatorOfL1 μ D θ f c ∈ compactSubmodule μ D := by
  simp only [compactL1, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

omit [ContinuousSMul G Y] [ProperSMul G Y] [T2Space Y] [LocallyCompactSpace Y] in
theorem isClosed_compactL1 : IsClosed (compactL1 μ D θ : Set (Lp B 1 μ)) := by
  have h : (compactL1 μ D θ : Set (Lp B 1 μ)) =
      ⋂ (f : C₀(Y,ℂ)) (_ : HasCompactSupport f),
        (fun c => operatorOfL1 μ D θ f c) ⁻¹' (compactSubmodule μ D :
          Set (Space μ D →L[ℂ] Space μ D)) := by
    ext c
    simp only [SetLike.mem_coe, mem_compactL1, mem_iInter, mem_preimage]
  rw [h]
  have hK := isClosed_compactSubmodule μ D
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    hK.preimage (continuous_operatorOfL1 μ D θ f)

theorem tensorL1_mem_compactL1 (u : G → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) (b : B) :
    tensorL1 μ D u hu huc b ∈ compactL1 μ D θ := by
  let N : Submodule ℂ B :=
    { carrier := {b | tensorL1 μ D u hu huc b ∈ compactL1 μ D θ}
      add_mem' := fun {a b} ha hb => by
        change tensorL1 μ D u hu huc (a+b) ∈ compactL1 μ D θ
        rw [tensorL1_add]
        exact (compactL1 μ D θ).add_mem ha hb
      zero_mem' := by
        change tensorL1 μ D u hu huc 0 ∈ compactL1 μ D θ
        rw [show (0:B) = (0:ℂ) • (0:B) by rw [smul_zero], tensorL1_smul, zero_smul]
        exact (compactL1 μ D θ).zero_mem
      smul_mem' := fun c a ha => by
        change tensorL1 μ D u hu huc (c • a) ∈ compactL1 μ D θ
        rw [tensorL1_smul]
        exact (compactL1 μ D θ).smul_mem c ha }
  have hN : IsClosed (N : Set B) :=
    (isClosed_compactL1 μ D θ).preimage (continuous_tensorL1 μ D u hu huc)
  have h : Submodule.span ℂ {b : B | ∃ h : C₀(Y,ℂ), HasCompactSupport h ∧ ∃ d, (θ.hom h).fst d = b}
      ≤ N := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, hh, d, rfl⟩
    exact (mem_compactL1 μ D θ _).mpr fun f hf =>
      operatorOfL1_tensor_compact μ D θ f h hf hh u hu huc d
  exact closure_minimal h hN (dense_span_compact_action D θ b)

theorem compactL1_eq_top (c : Lp B 1 μ) : c ∈ compactL1 μ D θ := by
  refine Lp.induction (p := 1) ENNReal.one_ne_top (motive := fun c => c ∈ compactL1 μ D θ)
    (fun b s hs hμs => ?_) (fun f g _ _ _ hf hg => (compactL1 μ D θ).add_mem hf hg)
    (isClosed_compactL1 μ D θ) c
  rw [Lp.simpleFunc.coe_indicatorConst]
  apply (isClosed_compactL1 μ D θ).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have h₁ : MemLp (s.indicator fun _ => (1:ℂ)) 1 μ :=
    memLp_indicator_const 1 hs.nullMeasurableSet 1 (Or.inr hμs.ne)
  let δ := ε / (‖b‖ + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨u, huc, hu, hucont, hum⟩ := h₁.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.one_ne_top (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨tensorL1 μ D u hucont huc b, tensorL1_mem_compactL1 μ D θ u hucont huc b, ?_⟩
  have hi : Integrable (fun g => s.indicator (fun _ => (1:ℂ)) g - u g) μ :=
    memLp_one_iff_integrable.mp (h₁.sub hum)
  have hn : (∫ g, ‖s.indicator (fun _ => (1:ℂ)) g - u g‖ ∂μ) ≤ δ := by
    rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact hu
    exact hi.aestronglyMeasurable
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have he : (∫ g, ‖(indicatorConstLp 1 hs hμs.ne b - tensorL1 μ D u hucont huc b : Lp B 1 μ) g‖ ∂μ) =
      (∫ g, ‖s.indicator (fun _ => (1:ℂ)) g - u g‖ ∂μ) * ‖b‖ := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := b),
      tensorL1_ae μ D u hucont huc b,
      Lp.coeFn_sub (indicatorConstLp 1 hs hμs.ne b) (tensorL1 μ D u hucont huc b)] with g ha hb hc
    rw [hc, Pi.sub_apply, ha, hb, ← norm_smul, sub_smul]
    by_cases hg : g ∈ s
    · rw [indicator_of_mem hg, indicator_of_mem hg, one_smul]
    · rw [indicator_of_notMem hg, indicator_of_notMem hg, zero_smul]
  rw [he]
  refine (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_lt ?_
  have h : δ * (‖b‖ + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [norm_nonneg b]

theorem compact_multiply_leftOp (f : C₀(Y,ℂ)) (x : reducedCarrier μ D) :
    (multiplyOp μ D (θ.hom f)).comp (leftOp μ D x) ∈ compactSubmodule μ D := by
  have hK := isClosed_compactSubmodule μ D
  have hc (g : C₀(Y,ℂ)) (hg : HasCompactSupport g) :
      (multiplyOp μ D (θ.hom g)).comp (leftOp μ D x) ∈ compactSubmodule μ D := by
    have hx : Continuous fun y : reducedCarrier μ D =>
        (multiplyOp μ D (θ.hom g)).comp (leftOp μ D y) :=
      continuous_const.clm_comp (continuous_representation_val μ D)
    refine (denseRange_universalRegularHaarComparison D.alg.action μ).induction_on
      (p := fun y => (multiplyOp μ D (θ.hom g)).comp (leftOp μ D y) ∈
        compactSubmodule μ D) x (hK.preimage hx) fun c => ?_
    exact (mem_compactL1 μ D θ (show Lp B 1 μ from c)).mp (compactL1_eq_top μ D θ _) g hg
  have hf : Continuous fun g : C₀(Y,ℂ) => (multiplyOp μ D (θ.hom g)).comp (leftOp μ D x) :=
    (continuous_multiply_val μ D θ).clm_comp continuous_const
  exact (compactlySupported_dense_c0 (Y := Y)).induction
    (P := fun g => (multiplyOp μ D (θ.hom g)).comp (leftOp μ D x) ∈
      compactSubmodule μ D) (fun g hg => hc g hg) (hK.preimage hf) f

end Bost.Criterion.Gamma.Regular
