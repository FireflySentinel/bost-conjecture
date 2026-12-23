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


variable {𝕜 G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [CompleteSpace A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [CompleteSpace B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} [α.StronglyContinuous] [β.StronglyContinuous]
    {L : ContinuousLength G} {E : BanachPair 𝕜 B} (P : WeightedPairedCovariance α β L E)
    [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right]
    [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem haarCommutatorLength_le (M : ContinuousLength G) (g : G) :
    M.add L g ≤ M.add (L.scale 3 (by norm_num)) g := by
  change M g + L g ≤ M g + 3 * L g
  linarith [L.nonneg g]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [NormedSpace ℝ B]
    [IsScalarTower ℝ 𝕜 B] [CompleteSpace B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [α.StronglyContinuous] [β.StronglyContinuous]
    [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right] [NormedSpace ℝ E.Left]
    [IsScalarTower ℝ 𝕜 E.Left] in
private theorem twistedCommutator_right_onVector (T : E.Operator) (g : G) (a : A) (x : E.Right) :
    (P.twistedCommutator T g a).2 (P.right.action.action g x) =
      T.2 (P.right.homogeneous g a x) - P.right.homogeneous g a (T.2 x) := by
  have h : P.right.action.action g⁻¹ (P.right.action.action g x) = x := by
    change (P.right.action.action g⁻¹ * P.right.action.action g) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  change T.2 (P.right.homogeneous g a x) -
    P.right.representation a ((P.group.translate g T).2 (P.right.action.action g x)) = _
  rw [WeightedBanachPairAction.translate_right, ← P.right_group, h]
  rfl

omit [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [CompleteSpace B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [β.StronglyContinuous] in
theorem haarRightCommutator_eq (M : ContinuousLength G) {T : E.Operator} (hT : P.HasCompactDefects T)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) (x : Lp E.Right 1 μ) :
    let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
    let R := P.right.haarDescentRepresentation μ M b
    T.2.compLpL 1 μ (R x) - R (T.2.compLpL 1 μ x) =
      (haarCompactConvolution P.group μ M (P.compactCommutatorL1 μ M hT a)).2 x := by
  dsimp only
  let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
  let c := P.compactCommutatorL1 μ M hT a
  let F := P.right.haarActionKernel
  let K := haarCompactRightKernel P.group
  let w := (M.add L).weight
  let f := WeightedHaarCrossedProduct.unweight (M.add (L.scale 3 (by norm_num))) (fun g => a g)
  change T.2.compLpL 1 μ (F.convolution μ M b x) - F.convolution μ M b (T.2.compLpL 1 μ x) =
    K.convolution μ M c x
  apply HaarBilinearKernel.convolution_commutator_left
  filter_upwards [WeightedHaarCrossedProduct.weightInclusion_coe (haarCommutatorLength_le (L := L) M) a,
    P.compactCommutatorL1_ae μ M hT a] with g hb hc
  intro k v
  have he (s : ℝ) (a : A) (v : E.Right) : P.right.homogeneous g (s • a) v = s • P.right.homogeneous g a v := by
    change P.right.representationCLM (s • a) (P.right.action.action g v) =
      s • P.right.representationCLM a (P.right.action.action g v)
    rw [map_smul_of_tower, _root_.smul_apply]
  change b g = w g • f g at hb
  have hd : c g = algebraMap ℝ 𝕜 (w g) •
      (⟨P.twistedCommutator T g (f g), P.twistedCommutator_mem_compact hT g (f g)⟩ : E.compactOperators) := hc
  change T.2 ((L.weight g)⁻¹ • P.right.homogeneous g (b g) v) -
    (L.weight g)⁻¹ • P.right.homogeneous g (b g) (T.2 v) = K.action (g, k) (c g) v
  rw [hb, hd]
  simp only [K, haarCompactRightKernel_apply, _root_.smul_apply,
    algebraMap_smul, ← P.right_group, twistedCommutator_right_onVector, he, map_smul_of_tower, ← smul_sub]
  exact smul_comm _ _ _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [NormedSpace ℝ B]
    [IsScalarTower ℝ 𝕜 B] [CompleteSpace B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [α.StronglyContinuous] [β.StronglyContinuous]
    [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right] [NormedSpace ℝ E.Left]
    [IsScalarTower ℝ 𝕜 E.Left] in
private theorem twistedCommutator_left_onVector (T : E.Operator) (g : G) (a : A) (x : E.Left) :
    P.group.leftAction.action g⁻¹ ((P.twistedCommutator T g a).1 x) =
      P.group.leftAction.action g⁻¹ (P.left a (T.1 x)) - T.1 (P.group.leftAction.action g⁻¹ (P.left a x)) := by
  have h (z : E.Left) : P.group.leftAction.action g⁻¹ (P.group.leftAction.action g z) = z := by
    change (P.group.leftAction.action g⁻¹ * P.group.leftAction.action g) z = z
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  change P.group.leftAction.action g⁻¹
    (P.left a (T.1 x) - (P.group.translate g T).1 (P.left a x)) = _
  rw [map_sub, WeightedBanachPairAction.translate_left, h]

theorem haarLeftCommutator_eq (M : ContinuousLength G) {T : E.Operator} (hT : P.HasCompactDefects T)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) (x : Lp E.Left 1 μ) :
    let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
    let R : Lp E.Left 1 μ →L[𝕜] Lp E.Left 1 μ := (P.haarPairedRepresentation μ M b).1
    R (T.1.compLpL 1 μ x) - T.1.compLpL 1 μ (R x) =
      (haarCompactConvolution P.group μ M (P.compactCommutatorL1 μ M hT a)).1 x := by
  dsimp only
  let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
  let c := P.compactCommutatorL1 μ M hT a
  let F := P.haarSourceLeftKernel
  let K := haarCompactLeftKernel P.group
  let w := (M.add L).weight
  let f := WeightedHaarCrossedProduct.unweight (M.add (L.scale 3 (by norm_num))) (fun g => a g)
  change F.convolution μ M (T.1.compLpL 1 μ x) b - T.1.compLpL 1 μ (F.convolution μ M x b) =
    K.convolution μ M x c
  apply HaarBilinearKernel.convolution_commutator_right
  filter_upwards [WeightedHaarCrossedProduct.weightInclusion_coe (haarCommutatorLength_le (L := L) M) a,
    P.compactCommutatorL1_ae μ M hT a] with k hb hc
  intro g v
  have hs (s : ℝ) (z : E.Left) : P.group.leftAction.action k⁻¹ (s • z) = s • P.group.leftAction.action k⁻¹ z :=
    LinearMapClass.map_smul_of_tower (P.group.leftAction.action k⁻¹).toContinuousLinearMap s z
  change b k = w k • f k at hb
  have hd : c k = algebraMap ℝ 𝕜 (w k) •
      (⟨P.twistedCommutator T k (f k), P.twistedCommutator_mem_compact hT k (f k)⟩ : E.compactOperators) := hc
  change (L.weight k)⁻¹ • P.group.leftAction.action k⁻¹ (P.left (b k) (T.1 v)) -
    T.1 ((L.weight k)⁻¹ • P.group.leftAction.action k⁻¹ (P.left (b k) v)) = K.action (g,k) v (c k)
  rw [hb, hd]
  rw [show K.action (g,k) v _ = _ from haarCompactLeftKernel_apply P.group g k v _]
  rw [Submodule.coe_smul, Prod.smul_fst, _root_.smul_apply, algebraMap_smul, hs,
    P.twistedCommutator_left_onVector]
  simp only [map_smul_of_tower, _root_.smul_apply, hs, smul_sub]

theorem haarPairedCommutator_eq (M : ContinuousLength G) {T : E.Operator} (hT : P.HasCompactDefects T)
    (a : WeightedHaarCrossedProduct α μ (M.add (L.scale 3 (by norm_num)))) :
    let b := WeightedHaarCrossedProduct.weightInclusion (haarCommutatorLength_le (L := L) M) a
    let R := P.haarPairedRepresentation μ M b
    let S := haarDescendedBanachOperator β μ M E T
    composeOperator S R - composeOperator R S =
      haarCompactConvolution P.group μ M (P.compactCommutatorL1 μ M hT a) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x
  · exact P.haarLeftCommutator_eq μ M hT a x
  · exact P.haarRightCommutator_eq μ M hT a x

end Bost.LocallyCompact.WeightedPairedCovariance
