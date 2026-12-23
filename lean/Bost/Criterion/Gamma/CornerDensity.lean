module

public import Bost.Criterion.Gamma.DescentData
public import Bost.Criterion.Gamma.CornerEssential
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Topology ContinuousLinearMap
open scoped ENNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  (D : Obj.{u} ℂ G)

omit [InnerRegular μ] in
theorem dense_compactlySupported_lp_one :
    Dense {F : Lp ℂ 1 μ | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      (F : G → ℂ) =ᵐ[μ] f} := by
  intro F
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨f, hs, he, hc, hm⟩ := (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  refine ⟨hm.toLp f, ⟨f, hc, hs, hm.coeFn_toLp⟩, ?_⟩
  rw [dist_comm, Lp.dist_def]
  refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le ?_) (half_lt_self hε)
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) ((eLpNorm_sub_comm _ _ _ _).trans_le he)
  exact hm.coeFn_toLp.sub (EventuallyEq.refl _ _)

omit [InnerRegular μ] in
theorem mem_of_elementary {Y : Type w} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MulAction G Y] (θ : CentralAction D Y) (Z : Submodule ℂ (Lp D.alg.carrier 1 μ))
    (hZ : IsClosed (Z : Set (Lp D.alg.carrier 1 μ)))
    (h : ∀ φ : G → ℂ, Continuous φ → HasCompactSupport φ → ∀ e : C₀(Y,ℂ), HasCompactSupport e →
      ∀ (d : D.alg.carrier) (f : Lp D.alg.carrier 1 μ),
        (f : G → D.alg.carrier) =ᵐ[μ] (fun g => φ g • (θ.hom e).fst d) → f ∈ Z)
    (f : Lp D.alg.carrier 1 μ) : f ∈ Z := by
  have : Fact ((1:ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  refine Lp.induction (p := 1) ENNReal.one_ne_top (fun f => f ∈ Z) ?_
    (fun _ _ _ _ _ a b => Z.add_mem a b) hZ f
  intro c s hs hμs
  rw [Lp.simpleFunc.coe_indicatorConst]
  let M (d : D.alg.carrier) : Lp ℂ 1 μ →L[ℂ] Lp D.alg.carrier 1 μ :=
    (toSpanSingleton ℂ d).compLpL 1 μ
  have hM (d : D.alg.carrier) (u : Lp ℂ 1 μ) :
      (M d u : G → D.alg.carrier) =ᵐ[μ] fun g => u g • d :=
    (toSpanSingleton ℂ d).coeFn_compLpL u
  have h₁ (e : C₀(Y,ℂ)) (he : HasCompactSupport e) (d : D.alg.carrier) (u : Lp ℂ 1 μ) :
      M ((θ.hom e).fst d) u ∈ Z := by
    refine isClosed_property
      (e := fun a : {F : Lp ℂ 1 μ | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
        (F : G → ℂ) =ᵐ[μ] f} => (a : Lp ℂ 1 μ))
      (dense_compactlySupported_lp_one μ).denseRange_val
      (hZ.preimage (M ((θ.hom e).fst d)).continuous) (fun a => ?_) u
    obtain ⟨φ, hφ, hφc, ha⟩ := a.2
    refine h φ hφ hφc e he d _ ?_
    filter_upwards [hM ((θ.hom e).fst d) a.1, ha] with g k₁ k₂
    rw [k₁, k₂]
  let E (u : Lp ℂ 1 μ) : D.alg.carrier →L[ℂ] Lp D.alg.carrier 1 μ :=
    LinearMap.mkContinuous
      { toFun := fun d => M d u
        map_add' := fun a b => by
          refine Lp.ext ?_
          filter_upwards [hM (a + b) u, hM a u, hM b u, Lp.coeFn_add (M a u) (M b u)]
            with g k₁ k₂ k₃ k₄
          rw [k₁, k₄, Pi.add_apply, k₂, k₃, smul_add]
        map_smul' := fun r a => by
          refine Lp.ext ?_
          filter_upwards [hM (r • a) u, hM a u, Lp.coeFn_smul r (M a u)] with g k₁ k₂ k₃
          rw [k₁, RingHom.id_apply, k₃, Pi.smul_apply, k₂, smul_comm] }
      ‖u‖ fun d => by
        change ‖M d u‖ ≤ ‖u‖ * ‖d‖
        rw [mul_comm]
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [hM d u] with g k
        rw [k, norm_smul, mul_comm]
  have h₂ (u : Lp ℂ 1 μ) (d : D.alg.carrier) : E u d ∈ Z := by
    let W : Submodule ℂ D.alg.carrier := Z.comap (E u : D.alg.carrier →ₗ[ℂ] Lp D.alg.carrier 1 μ)
    have hW : IsClosed (W : Set D.alg.carrier) := hZ.preimage (E u).continuous
    let S : Set D.alg.carrier := {x | ∃ e : C₀(Y,ℂ), HasCompactSupport e ∧ ∃ d, (θ.hom e).fst d = x}
    have hSW : (Submodule.span ℂ S).topologicalClosure ≤ W :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
        rintro _ ⟨e, he, d, rfl⟩
        exact h₁ e he d u)) hW
    have h₃ (e : C₀(Y,ℂ)) (d : D.alg.carrier) :
        (θ.hom e).fst d ∈ (Submodule.span ℂ S).topologicalClosure := by
      have hc : Continuous fun e : C₀(Y,ℂ) => (θ.hom e).fst d := by
        let L : C₀(Y,ℂ) →ₗ[ℂ] D.alg.carrier :=
          { toFun := fun e => (θ.hom e).fst d
            map_add' := fun a b => by rw [map_add]; rfl
            map_smul' := fun r a => by rw [map_smul]; rfl }
        refine AddMonoidHomClass.continuous_of_bound L ‖d‖ fun e => ?_
        refine ((θ.hom e).fst.le_opNorm d).trans ?_
        rw [DoubleCentralizer.norm_fst, mul_comm]
        exact mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le θ.hom e)
          (norm_nonneg _)
      exact isClosed_property (e := fun a : {h : C₀(Y,ℂ) | HasCompactSupport h} => (a : C₀(Y,ℂ)))
        dense_hasCompactSupport_zeroAtInfty.denseRange_val
        ((Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)).preimage hc)
        (fun a => Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨a.1, a.2, d, rfl⟩)) e
    have h₄ : Submodule.span ℂ {x | ∃ e d, (θ.hom e).fst d = x} ≤
        (Submodule.span ℂ S).topologicalClosure := Submodule.span_le.mpr (by
      rintro _ ⟨e, d, rfl⟩
      exact h₃ e d)
    exact hSW (closure_minimal h₄ (Submodule.isClosed_topologicalClosure _) (θ.nondegenerate d))
  have he : indicatorConstLp 1 hs hμs.ne c =
      E (indicatorConstLp 1 hs hμs.ne (1:ℂ)) c := by
    refine Lp.ext ?_
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := c),
      indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := (1:ℂ)),
      hM c (indicatorConstLp 1 hs hμs.ne (1:ℂ))] with g k₁ k₂ k₃
    change _ = (M c (indicatorConstLp 1 hs hμs.ne (1:ℂ)) : G → D.alg.carrier) g
    rw [k₁, k₃, k₂]
    by_cases hg : g ∈ s
    · rw [indicator_of_mem hg, indicator_of_mem hg, one_smul]
    · rw [indicator_of_notMem hg, indicator_of_notMem hg, zero_smul]
  rw [he]
  exact h₂ _ c

end Bost.Criterion.Gamma
