module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.RealCalkinMaps
public import Bost.KK.Associativity.LinkingConnectionDefects
public import Bost.KK.Associativity.LinkingGrading
public import Bost.KK.Associativity.LinkingOperatorLift
public import Bost.KK.Associativity.NormalizationCompatibility
public import Bost.KK.Associativity.SkandalisFormula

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

namespace SkandalisLinkingInput

variable {c : Uniqueness.Cyc.{w} α β} {d : Uniqueness.Cyc.{w} β γ} {b : Uniqueness.Cyc.{w} γ δ}
    {v : Uniqueness.Cyc.{w} α γ} {w : Uniqueness.Cyc.{w} β δ} {f : Uniqueness.Cyc.{w} α δ}
  (I : SkandalisLinkingInput c d b v w f)

local notation "MF" => f.E.hilbert
local notation "N" => w.E.hilbert
local notation "P" => b.E.hilbert
local notation "H" => sumModule (sumModule MF N) P
local notation "diag" => diag3 MF N P

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "MC" => complexHilbert (H)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => realCalkinHom I.E

local instance candidateProductHRealStar : StarModule ℝ (H).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance candidateProductMRealStar : StarModule ℝ (MF).adjointable where
  star_smul r a := by change star ((r:𝕜) • a)=(r:𝕜) • star a; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem candidate_connection (F : (MF).adjointable) (Sq : (J).Quotient)
    (hFq : (q) (diag F 0 0)=(q) I.e₀*Sq)
    (hSqT : ∀ x, Sq*(q) (I.T₁ x)=(q) I.Z*(q) (I.T₁ x))
    (x : v.E.hilbert.V) : (I.T x).comp b.operator.val-F.val.comp (I.T (v.grading.val x)) ∈
      (P).mixedCompactOperators (MF) := by
  let y := v.grading.val x
  let R := F.val.comp (I.T y)-(I.T x).comp b.operator.val
  let R' := mixedConnectionAdjoint F b.operator (creationAdjointOfInner I.hI I.hD y) (creationAdjointOfInner I.hI I.hD x)
  have hR := mixedConnection_isAdjoint F b.operator _ _ _ _
    (creationAdjointOfInner_isAdjoint I.hI I.hD y) (creationAdjointOfInner_isAdjoint I.hI I.hD x)
  let L := link13 MF N P R R' hR
  have hL : diag F 0 0*I.T₁ y-I.T₁ x*I.Z=L :=
    link13_defect MF N P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl)
  have hqL : (q) L=0 := by
    rw [← hL,realCalkinHom_sub I.E,realCalkinHom_mul I.E,realCalkinHom_mul I.E,hFq,mul_assoc,hSqT,I.Z_T₁_quotient]
    have hy : v.grading.val y=x := congrArg (fun a : v.E.hilbert.adjointable => a.val x) v.grading_square
    rw [hy,← mul_assoc,← realCalkinHom_mul I.E,I.e₀_T₁,sub_self]
  have hk := (link13_compact_iff MF N P hR).mp ((realCalkin_eq_zero I.E _).mp hqL)
  change ((I.T x).comp b.operator.val-F.val.comp (I.T y)) ∈ _
  rw [← neg_sub]
  exact ((P).mixedCompactOperators (MF)).neg_mem hk

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem candidate_positiveV (F : (MF).adjointable) (Sq : (J).Quotient)
    (hFq : (q) (diag F 0 0)=(q) I.e₀*Sq)
    (hPos : ∀ x, 0 ≤ (q) (I.π x)*((q) I.Y*Sq+Sq*(q) I.Y)*star ((q) (I.π x)))
    (x : A) : ∃ k ∈ (MF).compactOperators, KasparovCycle.IsPositiveOperator (M := MF)
      (f.representation x*((I.ampV v.operator).val*F.val+F.val*(I.ampV v.operator).val)*f.representation (star x)+k) := by
  let Eq := (q) I.e₀
  let Pq := fun a => (q) (I.π a)
  have hPqE (a : A) : Pq a*Eq=Pq a ∧ Eq*Pq a=Pq a := by
    constructor
    · rw [← realCalkinHom_mul I.E,(I.e₀_π_mul a).2]
    · rw [← realCalkinHom_mul I.E,(I.e₀_π_mul a).1]
  apply I.positive_first_lift (repAdj f.toKasparovCycle x*(I.ampV v.operator*F+F*I.ampV v.operator)*repAdj f.toKasparovCycle (star x))
  have he : diag (repAdj f.toKasparovCycle x*(I.ampV v.operator*F+F*I.ampV v.operator)*repAdj f.toKasparovCycle (star x)) 0 0 =
      I.π x*(I.Y*diag F 0 0+diag F 0 0*I.Y)*star (I.π x) := by
    rw [I.π_star]; unfold π Y
    simp only [diag3_mul,diag3_add,mul_zero,zero_mul,zero_add]
  rw [he,realCalkinHom_mul I.E,realCalkinHom_mul I.E,realCalkinHom_add I.E,realCalkinHom_mul I.E,realCalkinHom_mul I.E,realCalkinHom_star I.E,hFq]
  rw [corner_anticommutator_local (I.e₀_Y_commute.map (q)) (hPqE x).1]
  exact hPos x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem candidate_positiveF (F : (MF).adjointable) (Sq : (J).Quotient)
    (hFq : (q) (diag F 0 0)=(q) I.e₀*Sq)
    (hPos : ∀ x, 0 ≤ (q) (I.π x)*((q) I.Z*Sq+Sq*(q) I.Z)*star ((q) (I.π x))) :
    PositiveAnticommutator f f.operator.val F.val := by
  let Eq := (q) I.e₀
  let Pq := fun a => (q) (I.π a)
  have hPqE (a : A) : Pq a*Eq=Pq a ∧ Eq*Pq a=Pq a := by
    constructor
    · rw [← realCalkinHom_mul I.E,(I.e₀_π_mul a).2]
    · rw [← realCalkinHom_mul I.E,(I.e₀_π_mul a).1]
  intro x
  apply I.positive_first_lift (repAdj f.toKasparovCycle x*(f.operator*F+F*f.operator)*repAdj f.toKasparovCycle (star x))
  have he : diag (repAdj f.toKasparovCycle x*(f.operator*F+F*f.operator)*repAdj f.toKasparovCycle (star x)) 0 0 =
      I.π x*(I.Z*diag F 0 0+diag F 0 0*I.Z)*star (I.π x) := by
    rw [I.π_star]; unfold π Z
    simp only [diag3_mul,diag3_add,mul_zero,zero_mul,zero_add]
  rw [he,realCalkinHom_mul I.E,realCalkinHom_mul I.E,realCalkinHom_add I.E,realCalkinHom_mul I.E,realCalkinHom_mul I.E,realCalkinHom_star I.E,hFq]
  rw [corner_anticommutator_local (I.e₀_Z_commute.map (q)) (hPqE x).1]
  exact hPos x

end SkandalisLinkingInput

end Bost.KK.Associativity
