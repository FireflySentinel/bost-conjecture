module

public import Bost.Criterion.Haar.CrossedMatrix
public import Bost.LocallyCompact.HaarUntwistingK

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

variable {𝕜 : Type} [RCLike 𝕜]
  {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  (α : IsometricAction 𝕜 G A) (β : IsometricAction 𝕜 G B)
  [α.StronglyContinuous] [β.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]


local notation "L" => HaarCrossedProduct α μ
local notation "N" => HaarCrossedProduct β μ

variable (γ : IsometricAction 𝕜 G B) [γ.StronglyContinuous]
  (U : CoefficientUntwisting β γ) {ι : Type*} (F : MatrixFamily 𝕜 A B ι) (p : ι)
  (he : ∀ i j g a, F.includeEntry i j (α g a) = γ g (F.includeEntry i j a))
  (c : A →ₙₐ[𝕜] B) (hc : Continuous c) (hec : ∀ g a, c (α g a) = β g (c a))
  (hu : ∀ g a, U.transform g (c a) = F.includeEntry p p a)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
include hu in
theorem untwist_corner :
    (U.onHaarHom μ).comp (mapCoefficients c hc hec) = (F.crossedFamily α γ μ he).atCorner p := by
  apply NonUnitalAlgHom.ext
  intro a
  apply HaarCrossedProduct.ext
  refine (U.coe_onHaar μ (mapCoefficients c hc hec a)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (coe_pointwise α γ μ (F.includeEntry p p) a).symm
  filter_upwards [coe_mapCoefficients (μ := μ) c hc hec a] with g hg
  exact (congrArg (U.transform g) hg).trans (hu g (a g))

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)]

theorem bijective_composite {R S T : Type*} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]
    (f : R →+ S) (g : S →+ T) (h : R →+ T) (he : g.comp f = h)
    (hg : Function.Bijective g) (hh : Function.Bijective h) : Function.Bijective f := by
  rw [← he] at hh
  exact (hg.of_comp_iff' f).mp hh

private theorem comparison_bijective_of_inverse {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {X Y : Type*} [NonUnitalNormedRing X] [NormedSpace 𝕜 X] [IsScalarTower 𝕜 X X] [SMulCommClass 𝕜 X X]
    [NonUnitalNormedRing Y] [NormedSpace 𝕜 Y] [IsScalarTower 𝕜 Y Y] [SMulCommClass 𝕜 Y Y]
    (j : ℤ) (f : X →ₙₐ[𝕜] Y) (g : Y →ₙₐ[𝕜] X) (hf : Continuous f) (hg : Continuous g)
    (hgf : g.comp f = NonUnitalAlgHom.id 𝕜 X) (hfg : f.comp g = NonUnitalAlgHom.id 𝕜 Y) :
    Function.Bijective (nonUnitalKComparisonMap f hf j) :=
  (CoefficientUntwisting.nonUnitalK_equiv_of_inverse j f g hf hg hgf hfg).bijective

theorem untwist_bijective (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (U.onHaarHom μ) (U.continuous_onHaarHom μ) j) := by
  exact comparison_bijective_of_inverse j (U.onHaarHom μ) (U.symm.onHaarHom μ)
    (U.continuous_onHaarHom μ) (U.symm.continuous_onHaarHom μ)
    (U.onHaarHom_comp_symm μ) (U.symm.onHaarHom_comp_symm μ)

include hu he in
theorem bijective_untwisted_corner (hd : F.Spans) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap
      (mapCoefficients (μ := μ) c hc hec) (continuous_mapCoefficients _ _ _) j) := by
  let D := F.crossedFamily α γ μ he
  let f := mapCoefficients (μ := μ) c hc hec
  have hf : Continuous f := continuous_mapCoefficients _ _ _
  let g := U.onHaarHom μ
  have hg : Continuous g := U.continuous_onHaarHom μ
  have hgf : g.comp f = D.atCorner p := untwist_corner α β μ γ U F p he c hc hec hu
  have hb := D.atCorner_bijective p (F.crossed_spans α γ μ he hd) j
  have heq := (nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)).symm.trans
    (nonUnitalKComparisonMap_congr j hgf (hg.comp hf) (D.continuous_atCorner p))
  have hz := bijective_composite (nonUnitalKComparisonMap f hf j)
    (nonUnitalKComparisonMap g hg j) (nonUnitalKComparisonMap (D.atCorner p) (D.continuous_atCorner p) j)
    heq (untwist_bijective β μ γ U j) hb
  exact hz

end Bost.Criterion.Haar
