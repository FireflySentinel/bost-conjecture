module

public import Bost.Criterion.Haar.HaarScalarIntertwining
public import Bost.Criterion.Haar.HaarComplexificationInclude
public import Bost.Criterion.Haar.RealReducedRepresentations

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Criterion.Haar

open LocallyCompact KK.Existence KK.Complexify RealHilbertComplexification


universe u

variable {G : Type*} {A B : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℝ A] [CompleteSpace A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℝ G A} {β : IsometricAction ℂ G B}
  [α.StronglyContinuous] [β.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (R : RealForm A B) (hc : IsCompat (asData R) α β)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (σ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

local notation "J" => ContinuousLinearMap.id ℝ H
local notation "V" => HaarL2 (H := H) μ
local notation "ρ" => restrictedRep R σ
local notation "ρbound" => fun a : A => le_trans (le_of_eq (restrictedRep_norm R σ a)) (le_trans (NonUnitalStarAlgHom.norm_apply_le σ (R.ι a)) (le_of_eq (R.norm_ι a)))
local notation "P" => haarRegularCovariant α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)) (ρbound)
local notation "Q" => haarRegularCovariant β μ σ.toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le σ)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] [CompleteSpace H] in
private theorem idCompLp_apply (v : V) : ((J).compLpL 2 μ) v = v := by
  apply Lp.ext
  exact (J).coeFn_compLpL (p := 2) (μ := μ) v

omit [InnerRegular μ] in
include hc in
theorem restrictedRegular_apply (a : HaarCrossedProduct α μ) (v : V) :
    (P).integratedHaarAlgHom μ a v = (Q).integratedHaarAlgHom μ (haarRealInclude (β := β) μ R a) v := by
  have h := haarScalarIntertwine_integrated (α := α) (β := β) μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρ)) σ.toNonUnitalAlgHom (ρbound)
    (NonUnitalStarAlgHom.norm_apply_le σ) R.ι (fun g a => (hc g a).symm) J (fun a x => restrictedRep_intertwine R σ a x)
    a (haarRealInclude (β := β) μ R a) (haarRealInclude_ae μ R a) v
  rw [idCompLp_apply,idCompLp_apply] at h
  exact h

omit [InnerRegular μ] in
include hc in
theorem restrictedRegular_norm (a : HaarCrossedProduct α μ) :
    ‖(P).integratedHaarAlgHom μ a‖ = ‖(Q).integratedHaarAlgHom μ (haarRealInclude (β := β) μ R a)‖ := by
  apply le_antisymm <;> apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) <;> intro v
  · rw [restrictedRegular_apply μ R hc σ a v]
    exact ContinuousLinearMap.le_opNorm _ _
  · rw [← restrictedRegular_apply μ R hc σ a v]
    exact ContinuousLinearMap.le_opNorm _ _

end Bost.Criterion.Haar
