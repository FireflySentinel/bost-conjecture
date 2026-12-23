module

public import Bost.Analytic.KasparovHomotopy
public import Bost.LocallyCompact.HaarDescentModule
public import Bost.LocallyCompact.HaarL1DenseMap
public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.LocallyCompact.HaarPathCoefficientEvaluation
public import Bost.LocallyCompact.HaarWeightedPath

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped unitInterval

namespace Bost.Analytic.KasparovFiberEvaluation

open LocallyCompact

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} [β.StronglyContinuous]
    {P : KasparovCycle α (sectionAction (J := I) β)} {t : I} {c : KasparovCycle α β}
    (e : KasparovFiberEvaluation P t c) [P.E.StronglyContinuous] [c.E.StronglyContinuous]
    [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "Q" => sectionAction (J := I) β
local notation "φ" => sectionEvaluationStarHom (𝕜 := ℂ) (B := B) t
local notation "φ₀" => NonUnitalStarAlgHom.toNonUnitalAlgHom (φ)
local notation "he" => sectionEvaluationStarHom_equivariant β t
local notation "hφ" => ContinuousLinearMap.continuous (ContinuousMap.evalCLM ℂ (M := B) t)


def haarL1Map : Lp P.E.hilbert.V 1 μ →L[ℂ] Lp c.E.hilbert.V 1 μ :=
  e.map.compLpL 1 μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [BorelSpace G] [β.StronglyContinuous] [P.E.StronglyContinuous]
    [c.E.StronglyContinuous] [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem denseRange_haarL1Map : DenseRange (e.haarL1Map μ) := denseRange_compL1 μ e.map e.dense

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [BorelSpace G] [β.StronglyContinuous] [P.E.StronglyContinuous]
    [c.E.StronglyContinuous] [NormedSpace ℝ P.E.hilbert.V] [IsScalarTower ℝ ℂ P.E.hilbert.V]
    [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem haarL1Map_ae (x : Lp P.E.hilbert.V 1 μ) :
    (e.haarL1Map μ x : G → c.E.hilbert.V) =ᵐ[μ] fun g => e.map (x g) :=
  e.map.coeFn_compLpL x

omit [T2Space
  G] [LocallyCompactSpace
  G] [P.E.StronglyContinuous] [c.E.StronglyContinuous] [NormedSpace ℝ
  P.E.hilbert.V] [IsScalarTower ℝ ℂ
  P.E.hilbert.V] [NormedSpace ℝ c.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] [μ.InnerRegular] in
theorem haarL1Map_pairing (x y : Lp P.E.hilbert.V 1 μ) :
    HaarCrossedProduct.mapCoefficients (φ₀) (hφ) (he) (P.E.haarL1Pairing μ x y) =
      c.E.haarL1Pairing μ (e.haarL1Map μ x) (e.haarL1Map μ y) := by
  apply HaarCrossedProduct.ext
  let M := ContinuousMap.evalCLM ℂ (M := B) t
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients (φ₀) (hφ) (he) (P.E.haarL1Pairing μ x y),
    P.E.haarL1Pairing_ae μ x y, c.E.haarL1Pairing_ae μ (e.haarL1Map μ x) (e.haarL1Map μ y),
    (P.E.integrable_haarPairingKernel μ (L1.integrable_coeFn x) (L1.integrable_coeFn y)).prod_left_ae]
    with h hcoeff hx hy hInt
  rw [hcoeff, hx, hy]
  change M (∫ g, P.E.haarPairingKernel x y (g,h) ∂μ) =
    ∫ g, c.E.haarPairingKernel (e.haarL1Map μ x) (e.haarL1Map μ y) (g,h) ∂μ
  rw [← M.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [e.haarL1Map_ae μ x, (quasiMeasurePreserving_mul_right μ h).ae (e.haarL1Map_ae μ y)]
    with g hg₁ hg₂
  change ((Q) g⁻¹ (P.E.hilbert.inner (x g) (y (g*h)))) t =
    β g⁻¹ (c.E.hilbert.inner (e.haarL1Map μ x g) (e.haarL1Map μ y (g*h)))
  rw [sectionAction_apply, hg₁, hg₂, e.inner]

omit [T2Space
  G] [LocallyCompactSpace
  G] [P.E.StronglyContinuous] [c.E.StronglyContinuous] [IsScalarTower ℝ ℂ
  P.E.hilbert.V] [IsScalarTower ℝ ℂ c.E.hilbert.V] [μ.InnerRegular] in
theorem haarL1Map_right (x : Lp P.E.hilbert.V 1 μ) (b : HaarCrossedProduct (Q) μ) :
    e.haarL1Map μ (P.E.haarL1Right μ x b) =
      c.E.haarL1Right μ (e.haarL1Map μ x) (HaarCrossedProduct.mapCoefficients (φ₀) (hφ) (he) b) := by
  apply Lp.ext
  let b₀ := HaarCrossedProduct.mapCoefficients (φ₀) (hφ) (he) b
  filter_upwards [e.haarL1Map_ae μ (P.E.haarL1Right μ x b), P.E.haarL1Right_ae μ x b,
    c.E.haarL1Right_ae μ (e.haarL1Map μ x) b₀,
    (P.E.integrable_haarRightKernel μ (L1.integrable_coeFn x) b.integrable).prod_left_ae]
    with h heval hx hy hInt
  rw [heval, hx, hy]
  change e.map (∫ g, P.E.haarRightKernel x b (g,h) ∂μ) =
    ∫ g, c.E.haarRightKernel (e.haarL1Map μ x) b₀ (g,h) ∂μ
  rw [← e.map.integral_comp_comm hInt]
  apply integral_congr_ae
  have hb := ((quasiMeasurePreserving_mul_right μ h).comp (quasiMeasurePreserving_inv μ)).ae
    (HaarCrossedProduct.coe_mapCoefficients (φ₀) (hφ) (he) b)
  filter_upwards [e.haarL1Map_ae μ x, hb] with g hg₁ hg₂
  change e.map (P.E.hilbert.right ((Q) g (b (g⁻¹*h))) (x g)) =
    c.E.hilbert.right (β g (b₀ (g⁻¹*h))) (e.haarL1Map μ x g)
  rw [e.right, sectionAction_apply, hg₁]
  exact congrArg (fun b' : B => c.E.hilbert.right (β g b') (e.map (x g))) hg₂.symm

end Bost.Analytic.KasparovFiberEvaluation
