module

public import Bost.Criterion.GammaLift.PointProjection

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Haar TopSide Criterion.Haar Criterion.Gamma
  Criterion.Gamma.Regular

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {L : CocompactSubspace G S} (c : Cutoff μ L)

local notation "D" => spaceObj (G := G) ℂ L

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar
  Bost.LocallyCompact.faithfulCoefficientRepresentation

theorem leftOp_pointVector (d : C₀(L, ℂ)) :
    leftOp μ D (pointProjection μ c) (pointVector c d) = pointVector c d := by
  refine val_injective μ D ?_
  rw [val_leftOp, val_pointVector, val_pointProjection]
  refine ContinuousLinearMap.ext fun h => ?_
  exact congrArg (cutoffIsometry c (pointRep (G := G) (L := L)))
    (adjoint_cutoffIsometry_pointRep c d h)

theorem isClosed_range_pointVector : IsClosed (Set.range (pointVector c (μ := μ))) :=
  (AddMonoidHomClass.isometry_of_norm (pointVectorCLM c (μ := μ))
    (norm_pointVector c)).isClosedEmbedding.isClosed_range

omit [InnerRegular μ] in
theorem dense_compactSupport_lp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Dense {F : Lp E 2 μ | ∃ f : G → E, Continuous f ∧ HasCompactSupport f ∧ (F : G → E) =ᵐ[μ] f} := by
  intro F
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨f, hs, he, hc, hm⟩ := (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 2)) (by positivity)
  refine ⟨hm.toLp f, ⟨f, hc, hs, hm.coeFn_toLp⟩, ?_⟩
  rw [dist_comm, Lp.dist_def]
  refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le ?_) (half_lt_self hε)
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) ((eLpNorm_sub_comm _ _ _ _).trans_le he)
  exact hm.coeFn_toLp.sub (EventuallyEq.refl _ _)

theorem leftOp_mem_range (y : Regular.Space μ D) :
    leftOp μ D (pointProjection μ c) y ∈ Set.range (pointVector c (μ := μ)) := by
  have hc : IsClosed {y : Regular.Space μ D |
      leftOp μ D (pointProjection μ c) y ∈ Set.range (pointVector c (μ := μ))} :=
    (isClosed_range_pointVector μ c).preimage (leftOp μ D (pointProjection μ c)).continuous
  refine isClosed_property (denseRange_columnIn μ D) hc (fun ζ => ?_) y
  have hz : IsClosed {ζ : Lp (D).alg.carrier 2 μ |
      leftOp μ D (pointProjection μ c) (columnIn μ D ζ) ∈ Set.range (pointVector c (μ := μ))} :=
    hc.preimage (columnIn μ D).continuous
  refine closure_minimal (s := {ζ : Lp (D).alg.carrier 2 μ |
    ∃ a : G → (D).alg.carrier, Continuous a ∧ HasCompactSupport a ∧ (ζ : G → _) =ᵐ[μ] a})
    ?_ hz (dense_compactSupport_lp μ (D).alg.carrier ζ)
  rintro ζ ⟨a, ha, has, hζ⟩
  let b : G → C₀(L, ℂ) := a
  have hb : Continuous b := ha
  let f : G → C₀(L, ℂ) := fun x => (modularWeight x : ℂ) • (cutoffRootAt c x * b x)
  have hf : Continuous f := (Complex.continuous_ofReal.comp continuous_modularWeight).smul
    ((continuous_cutoffRootAt c).mul hb)
  have hfs : HasCompactSupport f := by
    refine has.mono fun x hx h => hx ?_
    change (modularWeight x : ℂ) • (cutoffRootAt c x * b x) = 0
    rw [show b x = 0 from h, mul_zero, smul_zero]
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport hfs
  refine ⟨∫ x, f x ∂μ, val_injective μ D ?_⟩
  rw [val_leftOp, val_pointVector, val_pointProjection, val_columnIn]
  refine ContinuousLinearMap.ext fun h => ?_
  refine congrArg (cutoffIsometry c (pointRep (G := G) (L := L))) ?_
  let E : C₀(L, ℂ) →L[ℂ] faithfulCoefficientHilbert (D).alg.carrier :=
    (ContinuousLinearMap.apply ℂ (faithfulCoefficientHilbert (D).alg.carrier) h).comp
      (representationCLM (pointRep (G := G) (L := L)))
  let φ : G → faithfulCoefficientHilbert (D).alg.carrier :=
    fun x => pointRep (G := G) (L := L) (b x) h
  have hφ : Continuous φ :=
    ((ContinuousLinearMap.apply ℂ (faithfulCoefficientHilbert (D).alg.carrier) h).comp
      (representationCLM (pointRep (G := G) (L := L)))).continuous.comp hb
  have hφs : HasCompactSupport φ := by
    refine has.mono fun x hx h' => hx ?_
    change pointRep (G := G) (L := L) (b x) h = 0
    rw [show b x = 0 from h', map_zero]
    rfl
  have hv : (column μ D ζ h : G → faithfulCoefficientHilbert (D).alg.carrier) =ᵐ[μ] φ := by
    filter_upwards [value_ae μ D ζ h, hζ] with x h₁ h₂
    exact h₁.trans (congrArg (fun z => faithfulCoefficientRepresentation (D).alg.carrier z h) h₂)
  refine Eq.trans (show E (∫ x, f x ∂μ) = _ from ?_)
    (adjoint_cutoffIsometry_apply c (pointRep (G := G) (L := L)) hφ hφs _ hv).symm
  rw [← E.integral_comp_comm hfi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change pointRep (G := G) (L := L) ((modularWeight x : ℂ) • (cutoffRootAt c x * b x)) h =
    (modularWeight x : ℂ) • pointRep (G := G) (L := L) (cutoffRootAt c x)
      (pointRep (G := G) (L := L) (b x) h)
  rw [map_smul, map_mul]
  rfl

end Bost.Criterion.GammaLift
