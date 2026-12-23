module

public import Bost.Criterion.Haar.Pointwise
public import Bost.Criterion.Haar.MatrixFamily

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

namespace MatrixFamily

variable {ι : Type*} (F : MatrixFamily 𝕜 A B ι)
    (he : ∀ i j t a, F.includeEntry i j (α t a) = β t (F.includeEntry i j a))

def crossedFamily : MatrixFamily 𝕜 L N ι where
  includeEntry i j := pointwise α β μ (F.includeEntry i j)
  extract i j := pointwise β α μ (F.extract i j)
  mul i j l := pointwise_product α β μ _ _ _ fun t a b => by
    rw [← he,F.mul]
  orthogonal i j k l x y h := by
    have hz := pointwise_product α β μ (F.includeEntry i j) (F.includeEntry k l) 0
      (fun t a b => by rw [← he,F.orthogonal _ _ _ _ _ _ h]; rfl) x y
    rw [hz]
    apply HaarCrossedProduct.ext
    exact (coe_pointwise α β μ 0 (x*y)).trans (Lp.coeFn_zero B 1 μ).symm
  extract_entry i j := pointwise_inverse α β μ _ _ (F.extract_entry i j)
  extract_other i j k l x h :=
    pointwise_zero α β μ _ _ (fun a => F.extract_other i j k l a h) x

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem crossed_spans (hd : F.Spans) : (crossedFamily α β μ F he).Spans := by
  let D := crossedFamily α β μ F he
  let S := Submodule.span 𝕜 D.coordinates
  intro f
  change f ∈ S.topologicalClosure
  refine map_L1_denseSpan_mem F.coordinates hd S.topologicalClosure
    S.isClosed_topologicalClosure (ContinuousLinearMap.id 𝕜 N) ?_ f
  rintro _ ⟨i,j,a,rfl⟩ s hs hfin
  apply S.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨i,j,indicatorConstLp 1 hs hfin a,?_⟩
  apply HaarCrossedProduct.ext
  refine (coe_pointwise α β μ (F.includeEntry i j) _).trans ?_
  filter_upwards [
    indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hfin) (c := a),
    indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hfin) (c := F.includeEntry i j a)] with g hg hk
  change F.includeEntry i j (indicatorConstLp 1 hs hfin a g) =
    indicatorConstLp 1 hs hfin (F.includeEntry i j a) g
  rw [hg,hk]
  by_cases h : g ∈ s <;> simp [h]

end MatrixFamily
end Bost.Criterion.Haar
