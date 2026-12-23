module

public import Bost.Analytic.LinearSplitNonUnitalK
public import Bost.LocallyCompact.HaarSplitExact

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology

namespace Bost.LocallyCompact.HaarCrossedProduct

open Analytic

variable {𝕜 : Type} {G I E Q : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing I] [NormedSpace 𝕜 I] [NormedSpace ℝ I] [IsScalarTower ℝ 𝕜 I]
    [IsScalarTower ℝ I I] [SMulCommClass ℝ I I] [CompleteSpace I]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
    [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q] [NormedSpace ℝ Q] [IsScalarTower ℝ 𝕜 Q]
    [IsScalarTower ℝ Q Q] [SMulCommClass ℝ Q Q] [CompleteSpace Q]
    {αI : IsometricAction 𝕜 G I} {αE : IsometricAction 𝕜 G E} {αQ : IsometricAction 𝕜 G Q}
    [αI.StronglyContinuous] [αE.StronglyContinuous] [αQ.StronglyContinuous]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]
    {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
    [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    (i : I →ₙₐ[𝕜] E) (q : E →ₙₐ[𝕜] Q) (s : Q →ₙₐ[𝕜] E)
    (hi : ∀ a, ‖i a‖ = ‖a‖) (hq : Continuous q) (hs : Continuous s)
    (ci : ∀ g a, i (αI g a) = αE g (i a)) (cq : ∀ g a, q (αE g a) = αQ g (q a))
    (cs : ∀ g a, s (αQ g a) = αE g (s a))

local notation "hᵢ" => continuous_coefficient_of_isometric i hi
local notation "i₁" => mapCoefficients (μ := μ) i (hᵢ) ci
local notation "q₁" => mapCoefficients (μ := μ) q hq cq
local notation "s₁" => mapCoefficients (μ := μ) s hs cs

set_option backward.isDefEq.respectTransparency false

def splitHaarK (hSplit : ∀ a, q (s a) = a) (hZero : ∀ a, q (i a) = 0)
    (hLift : ∀ a, q a = 0 → ∃ b, i b = a) (j : ℤ) :=
  let sL : Q →L[𝕜] E :=
    { toFun := s, map_add' := map_add s, map_smul' := map_smul s, cont := hs }
  splitNonUnitalK (𝕜 := 𝕜) (i₁) (q₁) (s₁) (isometry_mapCoefficients_of_isometry i hi ci (μ := μ)).isEmbedding
    (continuous_mapCoefficients q hq cq) (continuous_mapCoefficients s hs cs)
    (mapCoefficients_split q s hq hs cq cs hSplit)
    (mapCoefficients_split_zero i q hi hq ci cq hZero)
    (exists_mapCoefficients_preimage_of_split i q hi hq ci cq sL hSplit hZero hLift) j

omit [NeZero (BottData.c 𝕜)] in
theorem exists_haarK_preimage_of_linearSplit (sL : Q →L[𝕜] E) (hSplit : ∀ a, q (sL a) = a)
    (hZero : ∀ a, q (i a) = 0) (hLift : ∀ a, q a = 0 → ∃ b, i b = a)
    (j : ℤ) (x : NonUnitalK 𝕜 (I := HaarCrossedProduct αE μ) j)
    (hx : nonUnitalKComparisonMap (𝕜 := 𝕜) (E := HaarCrossedProduct αE μ) (R := HaarCrossedProduct αQ μ)
      (q₁) (continuous_mapCoefficients q hq cq) j x = 0) :
    ∃ y : NonUnitalK 𝕜 (I := HaarCrossedProduct αI μ) j,
      nonUnitalKComparisonMap (𝕜 := 𝕜) (E := HaarCrossedProduct αI μ) (R := HaarCrossedProduct αE μ)
        (i₁) (continuous_mapCoefficients i (hᵢ) ci) j y = x := by
  let I' := HaarCrossedProduct αI μ
  let E' := HaarCrossedProduct αE μ
  let Q' := HaarCrossedProduct αQ μ
  let i' : I' →ₙₐ[𝕜] E' := (i₁)
  let q' : E' →ₙₐ[𝕜] Q' := (q₁)
  let F : Q' →L[𝕜] E' := sL.compLpL 1 μ
  have hi' : IsEmbedding i' := (isometry_mapCoefficients_of_isometry i hi ci (μ := μ)).isEmbedding
  have hZero' (a : I') : q' (i' a) = 0 := mapCoefficients_split_zero i q hi hq ci cq hZero a
  have hLift' (a : E') (ha : q' a = 0) : ∃ b : I', i' b = a :=
    exists_mapCoefficients_preimage_of_split i q hi hq ci cq sL hSplit hZero hLift a ha
  have hSplit' (a : Q') : q' (F a) = a := mapCoefficients_split_linear q hq cq sL hSplit a
  exact exists_nonUnitalK_preimage_of_linearSplit (𝕜 := 𝕜)
    (I := HaarCrossedProduct αI μ) (E := HaarCrossedProduct αE μ) (Q := HaarCrossedProduct αQ μ)
    (i₁) (q₁) hi' (continuous_mapCoefficients q hq cq) hZero' hLift' F F.continuous (map_zero F) hSplit' j hx

end Bost.LocallyCompact.HaarCrossedProduct
