module

public import Bost.KK.Existence.ComplexifyHom
public import Bost.Analytic.KasparovCompactIdeal
public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Existence Bost.KK.RealCStar Bost.Statement

abbrev cstarNegPart (U : Type*) [CStarAlgebra U] : NegPart U := inferInstance

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (M : HilbertModule 𝕜 B)

local instance calkinRealSpace : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance calkinTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance calkinStar : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
local instance calkinScalarTower : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance calkinScalarComm : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance calkinCStar : Fact (IsCStar ℝ B) := ⟨isCStar_real (Fact.out : IsCStar 𝕜 B)⟩
local instance calkinOrder : PartialOrder (Cx B) := CStarAlgebra.spectralOrder _
local instance calkinStarOrder : StarOrderedRing (Cx B) := CStarAlgebra.spectralOrderedRing _

local notation "D" => HilbertModule.adjointable M
local notation "DC" => HilbertModule.adjointable (complexHilbert M)
local notation "J" => HilbertModule.compactClosedStarIdeal (complexHilbert M)

local instance calkinDReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance calkinDAlgebra : Algebra ℝ D := (calkinDReal M).toAlgebra
local instance calkinDStar : StarModule ℝ D where
  star_smul r S := by change star ((r:𝕜) • S)=(r:𝕜) • star S; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance calkinDCCStar : CStarAlgebra DC := HilbertModule.complexAdjointable (complexHilbert M)
local instance calkinDCReal : NormedAlgebra ℝ DC := NormedAlgebra.restrictScalars ℝ ℂ _
local instance calkinDCAlgebra : Algebra ℝ DC := (calkinDCReal M).toAlgebra
local instance calkinDCSMul : SMul ℝ DC := (calkinDCAlgebra M).toSMul
local instance calkinDCTower : IsScalarTower ℝ ℂ DC := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance calkinDCOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance calkinDCStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _
local instance calkinDCNeg : NegPart DC := cstarNegPart DC
local instance calkinQCStar : CStarAlgebra (J).Quotient := OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (J)
local instance calkinQNeg : NegPart (J).Quotient := cstarNegPart (J).Quotient
local instance calkinQReal : NormedAlgebra ℝ (J).Quotient := NormedAlgebra.restrictScalars ℝ ℂ _
local instance calkinQAlgebra : Algebra ℝ (J).Quotient := (calkinQReal M).toAlgebra
local instance calkinQSMul : SMul ℝ (J).Quotient := (calkinQAlgebra M).toSMul
local instance calkinQTower : IsScalarTower ℝ ℂ (J).Quotient := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance calkinQOrder : PartialOrder (J).Quotient := CStarAlgebra.spectralOrder _
local instance calkinQStarOrder : StarOrderedRing (J).Quotient := CStarAlgebra.spectralOrderedRing _

end Bost.KK.Associativity
