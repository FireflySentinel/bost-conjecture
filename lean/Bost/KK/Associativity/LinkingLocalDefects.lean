module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingIdealMembership
public import Bost.KK.Associativity.RealCalkinMaps
public import Bost.KK.Associativity.LinkingRepresentation
public import Bost.KK.Existence.BridgePerturbation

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

private theorem starAlgHom_commutator {R U V : Type*} [CommSemiring R] [Ring U] [StarRing U] [Algebra R U]
    [Ring V] [StarRing V] [Algebra R V] (g : U →⋆ₐ[R] V) (x y : U) : g x*g y-g y*g x=g (x*y-y*x) := by
  rw [map_sub,map_mul,map_mul]

private theorem starAlgHom_square {R U V : Type*} [CommSemiring R] [Ring U] [StarRing U] [Algebra R U]
    [Ring V] [StarRing V] [Algebra R V] (g : U →⋆ₐ[R] V) (x y : U) : (g x*g x-1)*g y=g ((x*x-1)*y) := by
  rw [map_mul,map_sub,map_mul,map_one]

private theorem diag3_commutator {L : Type*} [NonUnitalNormedRing L] [StarRing L] [CStarRing L]
    [NormedSpace 𝕜 L] [StarModule 𝕜 L] [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] [CompleteSpace L]
    [Fact (IsCStar 𝕜 L)] (M N P : HilbertModule 𝕜 L) (a a' : M.adjointable) (b : N.adjointable)
    (c : P.adjointable) :
    diag3 M N P a b c*diag3 M N P a' 0 0-diag3 M N P a' 0 0*diag3 M N P a b c=
      diag3 M N P (a*a'-a'*a) 0 0 := by
  simp only [diag3_mul,diag3_sub,mul_zero,zero_mul,sub_self]

private theorem diag3_square {L : Type*} [NonUnitalNormedRing L] [StarRing L] [CStarRing L]
    [NormedSpace 𝕜 L] [StarModule 𝕜 L] [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] [CompleteSpace L]
    [Fact (IsCStar 𝕜 L)] (M N P : HilbertModule 𝕜 L) (a r : M.adjointable) (b : N.adjointable)
    (c : P.adjointable) :
    (diag3 M N P a b c*diag3 M N P a b c-1)*diag3 M N P r 0 0=diag3 M N P ((a*a-1)*r) 0 0 := by
  rw [← diag3_one M N P]
  simp only [diag3_mul,diag3_sub,mul_zero]

universe w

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

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
private theorem q_commutator (x y : (H).adjointable) : (q) x*(q) y-(q) y*(q) x=(q) (x*y-y*x) :=
  ((realCalkinHom_sub I.E _ _).trans
    (congrArg₂ (fun z w => z-w) (realCalkinHom_mul I.E x y) (realCalkinHom_mul I.E y x))).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
private theorem q_square (x y : (H).adjointable) : ((q) x*(q) x-1)*(q) y=(q) ((x*x-1)*y) :=
  ((realCalkinHom_mul I.E _ _).trans (congrArg (fun z => z*(q) y)
    ((realCalkinHom_sub I.E _ _).trans
      (congrArg₂ (fun z w => z-w) (realCalkinHom_mul I.E x x) (realCalkinHom_one I.E))))).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem X_comm_mem (a : A) : (q) I.X*(q) (I.π a)-(q) (I.π a)*(q) I.X ∈ I.K₀.submodule := by
  have h : I.X*I.π a-I.π a*I.X=diag (I.ampC (c.operator*repAdj c.toKasparovCycle a-
      repAdj c.toKasparovCycle a*c.operator)) 0 0 := by
    rw [← starAlgHom_commutator,I.ampC_rep a]
    exact diag3_commutator M N P _ _ 0 0
  exact (congrArg (fun z => z ∈ I.K₀.submodule) ((I.q_commutator I.X (I.π a)).trans (congrArg (q) h))).mpr
    (I.ampC_compact_mem (a := c.operator*repAdj c.toKasparovCycle a-repAdj c.toKasparovCycle a*c.operator) (c.compact_commutator a))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Y_comm_mem (a : A) : (q) I.Y*(q) (I.π a)-(q) (I.π a)*(q) I.Y ∈ I.K₁.submodule := by
  have h : I.Y*I.π a-I.π a*I.Y=diag (I.ampV (v.operator*repAdj v.toKasparovCycle a-
      repAdj v.toKasparovCycle a*v.operator)) 0 0 := by
    rw [← starAlgHom_commutator,I.ampV_rep a]
    exact diag3_commutator M N P _ _ _ 0
  exact (congrArg (fun z => z ∈ I.K₁.submodule) ((I.q_commutator I.Y (I.π a)).trans (congrArg (q) h))).mpr
    (I.ampV_compact_mem (a := v.operator*repAdj v.toKasparovCycle a-repAdj v.toKasparovCycle a*v.operator) (v.compact_commutator a))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D]
  [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)]
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Z_comm_eq (a : A) : Commute ((q) I.Z) ((q) (I.π a)) := by
  have h : I.Z*I.π a-I.π a*I.Z=diag (f.operator*repAdj f.toKasparovCycle a-
      repAdj f.toKasparovCycle a*f.operator) 0 0 := diag3_commutator M N P _ _ _ _
  have hk := diag3_compact M N P (a := f.operator*repAdj f.toKasparovCycle a-
      repAdj f.toKasparovCycle a*f.operator) (b := 0) (c := 0) (f.compact_commutator a)
    (N).compactOperators.zero_mem (P).compactOperators.zero_mem
  exact sub_eq_zero.mp ((I.q_commutator I.Z (I.π a)).trans ((realCalkin_eq_zero I.E _).mpr
    ((congrArg (fun z : (H).adjointable => z.val ∈ (H).compactOperators) h).mpr hk)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem X_square_mem (a : A) : ((q) I.X*(q) I.X-1)*((q) (I.π a)) ∈ I.K₀.submodule := by
  have h : (I.X*I.X-1)*I.π a=diag (I.ampC ((c.operator*c.operator-1)*repAdj c.toKasparovCycle a)) 0 0 := by
    rw [← starAlgHom_square,I.ampC_rep a]
    exact diag3_square M N P _ _ 0 0
  exact (congrArg (fun z => z ∈ I.K₀.submodule) ((I.q_square I.X (I.π a)).trans (congrArg (q) h))).mpr
    (I.ampC_compact_mem (a := (c.operator*c.operator-1)*repAdj c.toKasparovCycle a) (c.compact_square a))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Y_square_mem (a : A) : ((q) I.Y*(q) I.Y-1)*((q) (I.π a)) ∈ I.K₁.submodule := by
  have h : (I.Y*I.Y-1)*I.π a=diag (I.ampV ((v.operator*v.operator-1)*repAdj v.toKasparovCycle a)) 0 0 := by
    rw [← starAlgHom_square,I.ampV_rep a]
    exact diag3_square M N P _ _ _ 0
  exact (congrArg (fun z => z ∈ I.K₁.submodule) ((I.q_square I.Y (I.π a)).trans (congrArg (q) h))).mpr
    (I.ampV_compact_mem (a := (v.operator*v.operator-1)*repAdj v.toKasparovCycle a) (v.compact_square a))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D]
  [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)]
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Z_square_eq (a : A) : ((q) I.Z*(q) I.Z-1)*((q) (I.π a))=0 := by
  have h : (I.Z*I.Z-1)*I.π a=diag ((f.operator*f.operator-1)*repAdj f.toKasparovCycle a) 0 0 :=
    diag3_square M N P _ _ _ _
  have hk := diag3_compact M N P (a := (f.operator*f.operator-1)*repAdj f.toKasparovCycle a) (b := 0) (c := 0) (f.compact_square a)
    (N).compactOperators.zero_mem (P).compactOperators.zero_mem
  exact (I.q_square I.Z (I.π a)).trans ((realCalkin_eq_zero I.E _).mpr
    ((congrArg (fun z : (H).adjointable => z.val ∈ (H).compactOperators) h).mpr hk))

end SkandalisLinkingInput

end Bost.KK.Associativity
