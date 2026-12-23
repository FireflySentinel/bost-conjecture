module

public import Bost.KK.Associativity.RealCalkin

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Existence Bost.KK.RealCStar Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "D" => HilbertModule.adjointable E.hilbert
local notation "Q" => realCalkinHom E

theorem realCalkinHom_mul (x y : D) : (Q) (x*y)=(Q) x*(Q) y := (Q).toAlgHom.toRingHom.map_mul x y

theorem realCalkinHom_add (x y : D) : (Q) (x+y)=(Q) x+(Q) y := (Q).toAlgHom.toRingHom.map_add x y

theorem realCalkinHom_sub (x y : D) : (Q) (x-y)=(Q) x-(Q) y :=
  RingHom.map_sub (Q).toAlgHom.toRingHom x y

theorem realCalkinHom_one : (Q) 1=1 := (Q).toAlgHom.toRingHom.map_one

theorem realCalkinHom_star (x : D) : (Q) (star x)=star ((Q) x) := (Q).map_star' x

end Bost.KK.Associativity
