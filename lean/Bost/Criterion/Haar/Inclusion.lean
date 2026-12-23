module

public import Bost.Criterion.Haar.UntwistCorner

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

variable {𝕜 : Type} [RCLike 𝕜]
  {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [NormedSpace ℝ C] [IsScalarTower ℝ 𝕜 C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompleteSpace C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C]
  (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)
  [α.StronglyContinuous] [β.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]



variable (β₀ : IsometricAction 𝕜 G B) [β₀.StronglyContinuous]
  (U : CoefficientUntwisting β β₀) {ι : Type*} (F : MatrixFamily 𝕜 A B ι) (p : ι)
  (he : ∀ i j g a, F.includeEntry i j (α g a) = β₀ g (F.includeEntry i j a))

def entry : HaarCrossedProduct α μ →ₙₐ[𝕜] HaarCrossedProduct β μ :=
  (U.symm.onHaarHom μ).comp ((F.crossedFamily α β₀ μ he).atCorner p)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem continuous_entry : Continuous (entry α β μ β₀ U F p he) :=
  (U.symm.continuous_onHaarHom μ).comp ((F.crossedFamily α β₀ μ he).continuous_atCorner p)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem entry_eval (a : HaarCrossedProduct α μ) :
    entry α β μ β₀ U F p he a =ᵐ[μ]
      fun g => U.symm.transform g (F.includeEntry p p (a g)) := by
  refine (U.symm.coe_onHaar μ ((F.crossedFamily α β₀ μ he).atCorner p a)).trans ?_
  filter_upwards [coe_pointwise α β₀ μ (F.includeEntry p p) a] with g hg
  exact congrArg (U.symm.transform g) hg

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

theorem bijective_entry (hd : F.Spans) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (entry α β μ β₀ U F p he)
      (continuous_entry α β μ β₀ U F p he) j) := by
  let D := F.crossedFamily α β₀ μ he
  have hu := untwist_bijective β₀ μ β U.symm j
  have hf := D.atCorner_bijective p (F.crossed_spans α β₀ μ he hd) j
  unfold entry
  erw [nonUnitalKComparisonMap_comp j _ _ (D.continuous_atCorner p) (U.symm.continuous_onHaarHom μ)]
  exact hu.comp hf

variable (γ γ₀ : IsometricAction 𝕜 G C) [γ.StronglyContinuous] [γ₀.StronglyContinuous]
  (V : CoefficientUntwisting γ γ₀) {κ : Type*} (D : MatrixFamily 𝕜 A C κ) (q : κ)
  (hd : ∀ i j g a, D.includeEntry i j (α g a) = γ₀ g (D.includeEntry i j a))
  (f : B →ₙₐ[𝕜] C) (hf : Continuous f) (hfG : ∀ g a, f (β g a) = γ g (f a))

include he hd in
theorem bijective_inclusion (hF : F.Spans) (hD : D.Spans)
    (h : ∀ g a, f (U.symm.transform g (F.includeEntry p p a)) =
      V.symm.transform g (D.includeEntry q q a)) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap
      (mapCoefficients (μ := μ) f hf hfG) (continuous_mapCoefficients _ _ _) j) := by
  let r := entry α β μ β₀ U F p he
  let s := entry α γ μ γ₀ V D q hd
  let t := mapCoefficients (μ := μ) f hf hfG
  have hr : Continuous r := continuous_entry α β μ β₀ U F p he
  have hs : Continuous s := continuous_entry α γ μ γ₀ V D q hd
  have ht : Continuous t := continuous_mapCoefficients _ _ _
  have hr' := bijective_entry α β μ β₀ U F p he hF j
  have hs' := bijective_entry α γ μ γ₀ V D q hd hD j
  have htr : t.comp r = s := by
    apply NonUnitalAlgHom.ext
    intro x
    apply HaarCrossedProduct.ext
    refine (coe_mapCoefficients (μ := μ) f hf hfG (r x)).trans ?_
    refine Filter.EventuallyEq.trans ?_ (entry_eval α γ μ γ₀ V D q hd x).symm
    filter_upwards [entry_eval α β μ β₀ U F p he x] with g hg
    exact (congrArg f hg).trans (h g (x g))
  have hc := (nonUnitalKComparisonMap_comp j r t hr ht (ht.comp hr)).symm.trans
    (nonUnitalKComparisonMap_congr j htr (ht.comp hr) hs)
  erw [← hc] at hs'
  exact (Function.Bijective.of_comp_iff (nonUnitalKComparisonMap t ht j) hr').mp hs'

end Bost.Criterion.Haar
