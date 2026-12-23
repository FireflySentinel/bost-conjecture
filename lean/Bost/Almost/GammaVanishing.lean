module

public import Bost.Almost.Compact
public import Bost.Almost.GammaTensor
public import Bost.KK.Induction

@[expose] public noncomputable section

open Bost.Analytic Bost.LocallyCompact Bost.TopK Bost.Lafforgue
open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Almost

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Q : Type w} [Group Q] [TopologicalSpace Q]
    (π : G →* Q) (hπ : Continuous π) (L : ContinuousLength Q)
    (N : KK.Obj.{u} ℂ G)
    (c : ContinuousKasparovCycle.{_, _, _, _, 0} (trivialComplexAction Q) (trivialComplexAction Q))

local instance : ContractiveApproxUnit ℂ := ContractiveApproxUnit.of_isCStar (Statement.isCStar_of_nonUnitalCStarAlgebra ℂ)
local instance : PartialOrder N.alg.carrier := CStarAlgebra.spectralOrder _
local instance : StarOrderedRing N.alg.carrier := CStarAlgebra.spectralOrderedRing _

def gammaProduct : N ⟶ N :=
  Quotient.mk (continuousKasparovHomotopySetoid N.alg.action N.alg.action)
    ((c.pullbackGroupAs π hπ (trivialComplexAction G) (fun _ _ => rfl)).tensor N.alg.action)

theorem iota_gammaProduct
    (h : (iota L c).toKK = (scalarBanachUnit L).toKK) :
    iotaKK (L.pullback π hπ) (gammaProduct π hπ N c) =
      (BanachCycle.unit N.alg.action (L.pullback π hπ) (approxLeft N) (approxRight N)).toKK := by
  exact gamma_tensor_unit π hπ L N.alg.action c h


theorem unit_zero_of_gamma
    (hzero : gammaProduct π hπ N c = 0)
    (h : (iota L c).toKK = (scalarBanachUnit L).toKK) :
    (BanachCycle.unit N.alg.action (L.pullback π hπ) (approxLeft N) (approxRight N)).toKK =
      (BanachCycle.zero N.alg.action N.alg.action (L.pullback π hπ)).toKK := by
  rw [← iota_gammaProduct π hπ L N c h, hzero, iota_kk_zero]

theorem haarK_zero_of_gamma [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ]
    (hzero : gammaProduct π hπ N c = 0)
    (h : ∀ n, (iota (dividedLength L n) c).toKK = (scalarBanachUnit (dividedLength L n)).toKK)
    (j : ℤ) : Subsingleton (NonUnitalK ℂ (I := HaarCrossedProduct N.alg.action μ) j) := by
  apply haarK_zero_of_weighted_unit N.alg.action μ (L.pullback π hπ) (approxLeft N) (approxRight N)
  intro n
  exact unit_zero_of_gamma π hπ (dividedLength L n) N c hzero (h n)

end Bost.Almost
