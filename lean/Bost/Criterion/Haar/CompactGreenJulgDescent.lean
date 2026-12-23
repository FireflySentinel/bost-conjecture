module

public import Bost.Criterion.Haar.CompactGreenJulgFixedSections
public import Bost.LocallyCompact.HaarCompactConvolution
public import Bost.LocallyCompact.HaarKasparovLinkingLeft
public import Bost.LocallyCompact.HaarLinkingCanonicalCoefficients

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic Statement LocallyCompact MeasureTheory MeasureTheory.Measure Filter

variable {𝕜 : Type} {G B : Type*} [RCLike 𝕜]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule 𝕜 B] [Fact (IsCStar 𝕜 B)]
  (β : IsometricAction 𝕜 G B) [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

local instance greenDescentBaseReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance greenDescentBaseTower : IsScalarTower ℝ 𝕜 B :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance greenDescentBaseRight : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (r : 𝕜) a b⟩
local instance greenDescentBaseLeft : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (r : 𝕜) a b⟩

variable (E : EquivariantHilbertModule β) [E.StronglyContinuous]

local instance greenDescentModuleReal : NormedSpace ℝ E.hilbert.V :=
  NormedSpace.restrictScalars ℝ 𝕜 E.hilbert.V
local instance greenDescentModuleTower : IsScalarTower ℝ 𝕜 E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def greenFixedL1Vector (x : E.hilbert.V) : Lp E.hilbert.V 1 μ :=
  ContinuousMap.toLp 1 μ 𝕜 (greenFixedSection β E x)

omit [IsTopologicalGroup G] [T2Space G] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [StarModule 𝕜 B] [Fact (IsCStar 𝕜 B)] [β.StronglyContinuous]
  [β.PreservesStar] [IsHaarMeasure μ] in
theorem greenFixedL1Vector_ae (x : E.hilbert.V) :
    (greenFixedL1Vector β μ E x : G → E.hilbert.V) =ᵐ[μ] greenFixedSection β E x :=
  ContinuousMap.coeFn_toLp (p := 1) (μ := μ) (𝕜 := 𝕜) _

omit [T2Space G] [Fact (IsCStar 𝕜 B)] [β.PreservesStar] in
theorem greenFixedL1Vector_pairing (x y : E.hilbert.V) :
    E.haarL1Pairing μ (greenFixedL1Vector β μ E x) (greenFixedL1Vector β μ E y) =
      compactHaarClass β μ (greenFixedCoefficient β E x y) := by
  apply HaarCrossedProduct.ext
  refine (E.haarL1Pairing_ae μ _ _).trans ((E.haarPairing_congr μ
    (greenFixedL1Vector_ae β μ E x) (greenFixedL1Vector_ae β μ E y)).trans ?_)
  rw [greenFixedCoefficient_haarPairing]
  exact (compactHaarClass_ae β μ _).symm

omit [Fact (IsCStar 𝕜 B)] [β.PreservesStar] in
theorem greenFixedL1Vector_right (x : E.hilbert.V) (b : C(G,B)) :
    E.haarL1Right μ (greenFixedL1Vector β μ E x)
      (compactHaarClass β μ (greenCrossedVector β b)) =
        greenFixedL1Vector β μ E (greenTensorValue β E μ x b) := by
  apply Lp.ext
  refine (E.haarL1Right_ae μ _ _).trans ((E.haarRight_congr μ
    (greenFixedL1Vector_ae β μ E x) (compactHaarClass_ae β μ _)).trans ?_)
  filter_upwards [greenFixedL1Vector_ae β μ E (greenTensorValue β E μ x b)] with h hh
  exact (greenFixedSection_haarRight β μ E x b h).trans hh.symm

end Bost.Criterion.Haar
