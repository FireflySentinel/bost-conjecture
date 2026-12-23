module

public import Bost.Criterion.Gamma.CornerAssemblyFacts
public import Bost.Criterion.Gamma.CornerKernelFormula

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace Pointwise CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar Bost.TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

attribute [local instance] cornerCoefficientCStar cornerOrder cornerStarOrder cornerCrossedCStar

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.LocallyCompact.faithfulCoefficientHilbert
  Bost.LocallyCompact.faithfulCoefficientRepresentation

theorem corner_integrated_elementary {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
    [ProperSMul G S] (Y : CocompactSubspace G S) (θ : CentralAction D Y) (c : Cutoff μ Y)
    (K : Obj.{max u v} ℂ G)
    (σ' : K.alg.carrier →⋆ₙₐ[ℂ] (cornerHilbert.{max u v,v} μ D →L[ℂ] cornerHilbert.{max u v,v} μ D))
    (t : Regular.Space.{max u v,v} μ D →L[ℂ] K.alg.carrier)
    (ht : ∀ (ζ : Lp D.alg.carrier 2 μ) (w : cornerHilbert.{max u v,v} μ D),
      σ' (t (Regular.columnIn.{max u v,v} μ D ζ)) w =
        cornerFirst.{max u v,v} μ D (columnValue μ D (adjoint (cornerSecond.{max u v,v} μ D) w) ζ))
    (hte : ∀ (g : G) (x : Regular.Space.{max u v,v} μ D),
      K.alg.action g (t x) = t (Regular.actCLM μ D g x))
    (φ : G → ℂ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (e : C₀(Y,ℂ))
    (he : HasCompactSupport e) (d : D.alg.carrier) (f' : Lp D.alg.carrier 1 μ)
    (hf' : (f' : G → D.alg.carrier) =ᵐ[μ] fun g => φ g • (θ.hom e).fst d) :
    ∃ T : Lp K.alg.carrier 1 μ,
      (haarRegularCovariant K.alg.action μ σ'.toNonUnitalAlgHom
          (NonUnitalStarAlgHom.norm_apply_le σ')).integratedHaar μ T =
        ((cutoffIsometry c (cornerCentral.{max u v,v} μ D θ)).comp (cornerFirst.{max u v,v} μ D)).comp
          (((haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
              (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).integratedHaar μ f').comp
            (sourceCoisometry.{max u v,v} μ D)) := by
  let b (g : G) : D.alg.carrier := φ g • (θ.hom e).fst d
  have hb : Continuous b := hφ.smul continuous_const
  have hbc : HasCompactSupport b := hφc.smul_right
  let C := {g : G | (g • tsupport c.function ∩ tsupport e).Nonempty}
  have hC : IsCompact C := ProperSMul.isCompact_setOfPred_inter_nonempty c.compactSupport he
  have hbC : ∀ s ∉ C, ∀ g, (θ.hom (cutoffRoot c)).fst (D.alg.action s⁻¹ (b g)) = 0 :=
    fun s hs g => kernelCondition μ D θ c e d s hs (φ g)
  let τ (g : G) : K.alg.carrier :=
    t (Regular.columnIn.{max u v,v} μ D (kernelVector.{max u v,v} μ D θ c b hb hbc g))
  have hτ : Continuous τ :=
    t.continuous.comp ((Regular.columnIn.{max u v,v} μ D).continuous.comp
      (continuous_kernelVector μ D θ c b hb hbc))
  have hτc : HasCompactSupport τ :=
    (compactSupport_kernelVector μ D θ c b hb hbc C hC hbC).comp_left
      (g := fun ζ => t (Regular.columnIn.{max u v,v} μ D ζ)) (by rw [map_zero, map_zero])
  have hτm : MemLp τ 1 μ := hτ.memLp_of_hasCompactSupport hτc
  let T : Lp K.alg.carrier 1 μ := hτm.toLp τ
  refine ⟨T,(kernel_integratedHaar μ D θ c b hb hbc C hC hbC K σ' t ht hte f' hf' T
    hτm.coeFn_toLp).trans ?_⟩
  exact congrArg (fun y => ((cutoffIsometry c (cornerCentral.{max u v,v} μ D θ)).comp
      (cornerFirst.{max u v,v} μ D)).comp (y.comp (sourceCoisometry.{max u v,v} μ D)))
    (cornerRegular_comparison μ D (show HaarCrossedProduct D.alg.action μ from f'))

end Bost.Criterion.Gamma
