module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingContinuity
public import Bost.KK.Associativity.LinkingRepresentation
public import Bost.KK.Associativity.LinkingIdealMembership

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B C D : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D] [SeparableSpace D]
  [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [Fact (IsCStar 𝕜 D)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous]

universe w

private theorem map_sub_mul_mem {R U F S : Type*} [Ring R] [Ring U] [FunLike F U R] [RingHomClass F U R]
    [SetLike S R] (q : F) {s : S} {x y z t : U} (h : (x-y)*z=t) (ht : q t ∈ s) : (q x-q y)*q z ∈ s := by
  rw [← map_sub,← map_mul,h]
  exact ht

namespace SkandalisLinkingInput

variable {c : Bost.KK.Uniqueness.Cyc.{w} α β} {d : Bost.KK.Uniqueness.Cyc.{w} β γ} {b : Bost.KK.Uniqueness.Cyc.{w} γ δ}
    {v : Bost.KK.Uniqueness.Cyc.{w} α γ} {w : Bost.KK.Uniqueness.Cyc.{w} β δ} {f : Bost.KK.Uniqueness.Cyc.{w} α δ}
  (I : SkandalisLinkingInput c d b v w f)

local notation "M" => f.E.hilbert
local notation "N" => w.E.hilbert
local notation "P" => b.E.hilbert
local notation "H" => sumModule (sumModule M N) P
local notation "diag" => diag3 M N P

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "MC" => complexHilbert (H)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => realCalkinHom I.E

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem X_equiv_defect (g : G) (a : A) :
    ((q) (I.E.translate g I.X)-(q) I.X)*(q) (I.π a) ∈ I.K₀.submodule := by
  have h : (I.E.translate g I.X-I.X)*I.π a=
      diag (I.ampC ((c.E.translate g c.operator-c.operator)*repAdj c.toKasparovCycle a)) 0 0 := by
    rw [I.X_translate]
    unfold X π
    rw [← I.ampC_rep a]
    simp only [diag3_sub,diag3_mul,← map_sub,← map_mul,sub_self,zero_mul]
  exact map_sub_mul_mem (q) h (I.ampC_compact_mem (c.compact_equivariance g a))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Y_equiv_defect (g : G) (a : A) :
    ((q) (I.E.translate g I.Y)-(q) I.Y)*(q) (I.π a) ∈ I.K₁.submodule := by
  have h : (I.E.translate g I.Y-I.Y)*I.π a=
      diag (I.ampV ((v.E.translate g v.operator-v.operator)*repAdj v.toKasparovCycle a)) 0 0 := by
    rw [I.Y_translate]
    unfold Y π
    rw [← I.ampV_rep a]
    simp only [diag3_sub,diag3_mul,← map_sub,← map_mul,sub_self,mul_zero]
  exact map_sub_mul_mem (q) h (I.ampV_compact_mem (v.compact_equivariance g a))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Z_equiv_defect (g : G) (a : A) :
    ((q) (I.E.translate g I.Z)-(q) I.Z)*(q) (I.π a)=0 := by
  rw [← map_sub,← map_mul,I.Z_translate]
  unfold Z π
  simp only [diag3_sub,diag3_mul,mul_zero]
  exact (realCalkin_eq_zero I.E _).mpr (diag3_compact M N P (f.compact_equivariance g a)
    (N).compactOperators.zero_mem (P).compactOperators.zero_mem)

end SkandalisLinkingInput

end Bost.KK.Associativity
