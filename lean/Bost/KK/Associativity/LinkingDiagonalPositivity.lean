module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingTriple
public import Bost.KK.Existence.BridgePerturbation

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Existence Bost.KK.RealCStar Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D]
  [NormedSpace 𝕜 D] [StarModule 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  [CompleteSpace D] [Fact (IsCStar 𝕜 D)] (M N P : HilbertModule 𝕜 D)

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "H" => sumModule (sumModule M N) P
local notation "MC" => complexHilbert (H)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

theorem diagonalFirst_positive (R : M.adjointable) (hRsa : star R=R)
    (hRPos : ∃ k ∈ M.compactOperators, KasparovCycle.IsPositiveOperator (M := M) (R.val+k)) :
    0 ≤ (q) (complexifyAdjointableHom (H) (diag3 M N P R 0 0)) := by
  apply complexQuotient_positive_of_lift (H)
  · rw [diag3_star,hRsa,star_zero,star_zero]
  · obtain ⟨k,hk,hp⟩ := hRPos
    let kA : M.adjointable := ⟨k,M.compactOperators_le_adjointable hk⟩
    refine ⟨(diag3 M N P kA 0 0).val,diag3_compact M N P hk N.compactOperators.zero_mem P.compactOperators.zero_mem,?_⟩
    intro x
    obtain ⟨u,hu⟩ := hp x.1.1
    refine ⟨u,?_⟩
    change M.inner x.1.1 (R.val x.1.1+k x.1.1)+N.inner x.1.2 ((0:N.V)+0)+P.inner x.2 ((0:P.V)+0)=_
    simp only [add_zero,N.inner_zero_right,P.inner_zero_right]
    exact hu

theorem diagonalSecond_positive (R : N.adjointable) (hRsa : star R=R)
    (hRPos : ∃ k ∈ N.compactOperators, KasparovCycle.IsPositiveOperator (M := N) (R.val+k)) :
    0 ≤ (q) (complexifyAdjointableHom (H) (diag3 M N P 0 R 0)) := by
  apply complexQuotient_positive_of_lift (H)
  · rw [diag3_star,hRsa,star_zero,star_zero]
  · obtain ⟨k,hk,hp⟩ := hRPos
    let kA : N.adjointable := ⟨k,N.compactOperators_le_adjointable hk⟩
    refine ⟨(diag3 M N P 0 kA 0).val,diag3_compact M N P M.compactOperators.zero_mem hk P.compactOperators.zero_mem,?_⟩
    intro x
    obtain ⟨u,hu⟩ := hp x.1.2
    refine ⟨u,?_⟩
    change M.inner x.1.1 ((0:M.V)+0)+N.inner x.1.2 (R.val x.1.2+k x.1.2)+P.inner x.2 ((0:P.V)+0)=_
    simp only [zero_add,add_zero,M.inner_zero_right,P.inner_zero_right]
    exact hu

end Bost.KK.Associativity
