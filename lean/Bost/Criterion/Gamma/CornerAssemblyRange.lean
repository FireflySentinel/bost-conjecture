module

public import Bost.Criterion.Gamma.CornerAssemblyFacts
public import Bost.Criterion.Gamma.CornerElementary
public import Bost.Criterion.Gamma.CornerDensity
public import Bost.Criterion.Gamma.CornerInjective
public import Bost.LocallyCompact.UniversalReducedComparisonK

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


theorem integratedHaar_mem_reducedHaarStarSubalgebra {Γ A H : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [T2Space Γ] [LocallyCompactSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ Γ A)
    [α.StronglyContinuous] [α.PreservesStar] (ν : Measure Γ) [IsHaarMeasure ν] [InnerRegular ν]
    [SFinite ν] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H] (σ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (T : Lp A 1 ν) :
    (haarRegularCovariant α ν σ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ)).integratedHaar
        ν T ∈
      reducedHaarStarSubalgebra α ν σ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ)
        (map_star σ) :=
  subset_closure ⟨(show HaarCrossedProduct α ν from T),rfl⟩

theorem haarReducedRegularComparison_surjective {Γ A H K : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [SecondCountableTopology Γ] [T2Space Γ] [LocallyCompactSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (α : IsometricAction ℂ Γ A) [α.StronglyContinuous] [α.PreservesStar]
    (ν : Measure Γ) [IsHaarMeasure ν] [InnerRegular ν] [SFinite ν]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hρ : Function.Injective ρ)
    (hσ : Function.Injective σ) :
    Function.Surjective (haarReducedRegularComparison α ν ρ σ hρ) := by
  let F := haarReducedRegularComparison α ν ρ σ hρ
  let I := haarReducedRegularComparison α ν σ ρ hσ
  have h : ∀ y, F (I y) = y := by
    intro y
    refine isClosed_property (denseRegularComparison α ν σ)
      (isClosed_eq ((continuous_haarReducedRegularComparison α ν ρ σ hρ).comp
        (continuous_haarReducedRegularComparison α ν σ ρ hσ)) continuous_id)
      (fun a => ?_) y
    exact (congrArg F (haarReducedRegularComparison_onDense α ν σ ρ hσ a)).trans
      (haarReducedRegularComparison_onDense α ν ρ σ hρ a)
  exact fun y => ⟨I y,h y⟩

theorem corner_sandwich_mem_range {S : Type (max u v)} [TopologicalSpace S] [T2Space S]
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
    (hσ : Function.Injective σ') (r : reducedCarrier μ D) :
    ∃ x : reducedCarrier μ K,
      (haarReducedRegularComparison K.alg.action μ (faithfulCoefficientRepresentation K.alg.carrier) σ'
          (faithfulCoefficientRepresentation_injective K.alg.carrier) x).val =
        ((cutoffIsometry c (cornerCentral.{max u v,v} μ D θ)).comp (cornerFirst.{max u v,v} μ D)).comp
          ((cornerRegular.{max u v,v} μ D r).comp (sourceCoisometry.{max u v,v} μ D)) := by
  let : NormedSpace ℝ D.alg.carrier := NormedSpace.complexToReal
  let : NormedSpace ℝ K.alg.carrier := NormedSpace.complexToReal
  let β : Lp (essentialHilbert D) 2 μ →L[ℂ] Lp (cornerHilbert.{max u v,v} μ D) 2 μ :=
    (cutoffIsometry c (cornerCentral.{max u v,v} μ D θ)).comp (cornerFirst.{max u v,v} μ D)
  let S := reducedHaarStarSubalgebra K.alg.action μ σ'.toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le σ') (map_star σ')
  have hS : IsClosed (S : Set (Lp (cornerHilbert.{max u v,v} μ D) 2 μ →L[ℂ]
      Lp (cornerHilbert.{max u v,v} μ D) 2 μ)) := isClosed_closure
  let L : Lp D.alg.carrier 1 μ →L[ℂ]
      (Lp (cornerHilbert.{max u v,v} μ D) 2 μ →L[ℂ] Lp (cornerHilbert.{max u v,v} μ D) 2 μ) :=
    (compL ℂ _ _ _ β).comp (((compL ℂ _ _ _).flip (sourceCoisometry.{max u v,v} μ D)).comp
      ((haarRegularCovariant D.alg.action μ (essentialCoefficient D).toNonUnitalAlgHom
        (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).integratedHaar μ))
  suffices h : ∀ f, L f ∈ S by
    have hsub : closure (range ((haarRegularCovariant D.alg.action μ
          (essentialCoefficient D).toNonUnitalAlgHom
          (NonUnitalStarAlgHom.norm_apply_le (essentialCoefficient D))).integratedHaarAlgHom μ)) ⊆
        (fun x => β.comp (x.comp (sourceCoisometry.{max u v,v} μ D))) ⁻¹' S :=
      closure_minimal (range_subset_iff.mpr fun a => h (show Lp D.alg.carrier 1 μ from a))
        (hS.preimage (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)))
    have hr : β.comp ((cornerRegular.{max u v,v} μ D r).comp (sourceCoisometry.{max u v,v} μ D)) ∈ S :=
      hsub (haarReducedRegularComparison D.alg.action μ
        (faithfulCoefficientRepresentation D.alg.carrier) (essentialCoefficient D)
        (faithfulCoefficientRepresentation_injective D.alg.carrier) r).2
    obtain ⟨x,hx⟩ := haarReducedRegularComparison_surjective K.alg.action μ
      (faithfulCoefficientRepresentation K.alg.carrier) σ'
      (faithfulCoefficientRepresentation_injective K.alg.carrier) hσ ⟨_,hr⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  intro f
  refine mem_of_elementary μ D θ (S.toNonUnitalSubalgebra.toSubmodule.comap L.toLinearMap)
    (hS.preimage L.continuous) (fun φ hφ hφc e he d f' hf' => ?_) f
  obtain ⟨T,hT⟩ := corner_integrated_elementary.{u,v} μ D Y θ c K σ' t ht hte φ hφ hφc e he d f' hf'
  exact (congrArg (· ∈ S) hT).mp
    (integratedHaar_mem_reducedHaarStarSubalgebra K.alg.action μ σ' T)

end Bost.Criterion.Gamma
