module

public import Bost.LocallyCompact.WeightedBanachDefects
public import Bost.LocallyCompact.HaarCompactOperator
public import Bost.LocallyCompact.HaarKernelCommutator

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.LocallyCompact.WeightedPairedCovariance


variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {L : ContinuousLength G}
    {E : BanachPair 𝕜 B} (P : WeightedPairedCovariance α β L E)

def localizedCoefficient (T : E.Operator)
    (h : ∀ a, composeOperator T (P.sourceOperator a) ∈ E.compactOperators) : A →L[𝕜] E.compactOperators :=
  ((composeOperatorLeft T).comp (P.left.prod P.right.representationCLM)).codRestrict E.compactOperators h

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [α.StronglyContinuous] [β.StronglyContinuous]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right]
    [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

attribute [local instance] compactCoefficientGroup compactCoefficientSpace
  compactHaarSemiNormedGroup compactHaarAddCommMonoid compactHaarAddMonoid

theorem haarLocalizedOperator_eq (M : ContinuousLength G) (T : E.Operator)
    (h : ∀ a, composeOperator T (P.sourceOperator a) ∈ E.compactOperators)
    (a : WeightedHaarCrossedProduct α μ (M.add L)) :
    composeOperator (haarDescendedBanachOperator β μ M E T) (P.haarPairedRepresentation μ M a) =
      haarCompactConvolution P.group μ M (((P.localizedCoefficient T h).compLpL 1 μ).toLinearMap.toFun (a : Lp A 1 μ)) := by
  let C := P.localizedCoefficient T h
  let a' : Lp A 1 μ := a
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · let F := P.haarSourceLeftKernel
    let K := haarCompactLeftKernel P.group
    change F.convolution μ M (T.1.compLpL 1 μ x) a' = K.convolution μ M x ((C.compLpL 1 μ).toLinearMap.toFun a')
    apply HaarBilinearKernel.convolution_map_second
    intro g k b z
    rfl
  · let F := P.right.haarActionKernel
    let K := haarCompactRightKernel P.group
    change T.2.compLpL 1 μ (F.convolution μ M a' x) = K.convolution μ M ((C.compLpL 1 μ).toLinearMap.toFun a') x
    apply HaarBilinearKernel.convolution_map_first
    intro g k b z
    change T.2 ((L.weight g)⁻¹ • P.right.representation b (P.right.action.action g z)) =
      (L.weight g)⁻¹ • T.2 (P.right.representation b (P.group.rightAction.action g z))
    rw [P.right_group, map_smul_of_tower]

theorem haarCommute_of_invariant (M : ContinuousLength G) (T : E.Operator)
    (hπ : ∀ a, composeOperator T (P.sourceOperator a) = composeOperator (P.sourceOperator a) T)
    (hL : ∀ g x, T.1 (P.group.leftAction.action g x) = P.group.leftAction.action g (T.1 x))
    (hR : ∀ g x, T.2 (P.group.rightAction.action g x) = P.group.rightAction.action g (T.2 x))
    (a : WeightedHaarCrossedProduct α μ (M.add L)) :
    composeOperator (haarDescendedBanachOperator β μ M E T) (P.haarPairedRepresentation μ M a) =
      composeOperator (P.haarPairedRepresentation μ M a) (haarDescendedBanachOperator β μ M E T) := by
  let a' : Lp A 1 μ := a
  have hId : (ContinuousLinearMap.id 𝕜 A).compLpL 1 μ a' = a' :=
    Lp.ext ((ContinuousLinearMap.id 𝕜 A).coeFn_compLp' a')
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · let F := P.haarSourceLeftKernel
    change F.convolution μ M (T.1.compLpL 1 μ x) a' = T.1.compLpL 1 μ (F.convolution μ M x a')
    have h (g k : G) (z : E.Left) (c : A) : T.1 (F.action (g,k) z c) =
        F.action (g,k) (T.1 z) (ContinuousLinearMap.id 𝕜 A c) := by
      have he : T.1 (P.left c z) = P.left c (T.1 z) :=
        (congrArg (fun S : E.Operator => S.1 z) (hπ c)).symm
      change T.1 ((L.weight k)⁻¹ • P.group.leftAction.action k⁻¹ (P.left c z)) =
        (L.weight k)⁻¹ • P.group.leftAction.action k⁻¹ (P.left c (T.1 z))
      rw [map_smul_of_tower, hL, he]
    simpa only [hId] using (F.convolution_intertwine μ M T.1 (ContinuousLinearMap.id 𝕜 A) T.1 h x a').symm
  · let F := P.right.haarActionKernel
    change T.2.compLpL 1 μ (F.convolution μ M a' x) = F.convolution μ M a' (T.2.compLpL 1 μ x)
    have h (g k : G) (c : A) (z : E.Right) : T.2 (F.action (g,k) c z) =
        F.action (g,k) (ContinuousLinearMap.id 𝕜 A c) (T.2 z) := by
      have he (v : E.Right) : T.2 (P.right.representation c v) = P.right.representation c (T.2 v) :=
        congrArg (fun S : E.Operator => S.2 v) (hπ c)
      change T.2 ((L.weight g)⁻¹ • P.right.representation c (P.right.action.action g z)) =
        (L.weight g)⁻¹ • P.right.representation c (P.right.action.action g (T.2 z))
      rw [map_smul_of_tower, P.right_group, he, hR]
    simpa only [hId] using F.convolution_intertwine μ M (ContinuousLinearMap.id 𝕜 A) T.2 T.2 h a' x

end Bost.LocallyCompact.WeightedPairedCovariance
