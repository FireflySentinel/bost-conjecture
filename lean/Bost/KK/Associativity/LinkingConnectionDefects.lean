module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingIdealMembership
public import Bost.KK.Associativity.RealCalkinMaps
public import Bost.KK.Associativity.RightIdealSquare

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

section CalkinIntertwining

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
theorem realCalkin_intertwine (z t t' L : D) (h : z*t-t'*z=L) (hL : L.val ∈ E.hilbert.compactOperators) :
    (Q) z*(Q) t=(Q) t'*(Q) z := by
  apply sub_eq_zero.mp
  rw [← realCalkinHom_mul E,← realCalkinHom_mul E,← realCalkinHom_sub E,h]
  exact (realCalkin_eq_zero E _).mpr hL

end CalkinIntertwining

private theorem map_twisted_mem_of_square {R U F V : Type*} [CStarAlgebra R] [Ring U] [StarRing U]
    [FunLike F U R] [RingHomClass F U R] (q : F) (hstar : ∀ x, q (star x)=star (q x)) (K : ClosedRightIdeal R)
    (A : V → U) (S : V → Prop) (hA : ∀ a, S a → q (A a) ∈ K.submodule) (y t t' : U)
    (h : ∃ (L : U) (a : V), S a ∧ y*t-t'*y=L ∧ L*star L=A a) :
    q y*q t-q t'*q y ∈ K.submodule := by
  obtain ⟨L,a,ha,hL,hsq⟩ := h
  rw [← map_mul,← map_mul,← map_sub,hL]
  apply mem_rightIdeal_of_mul_star_mem K
  rw [← hstar,← map_mul,hsq]
  exact hA a ha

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

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
omit [CStarRing A] [StarModule 𝕜 A] in
theorem Z_T₀_quotient (x : c.E.hilbert.V) :
    (q) I.Z*(q) (I.T₀ x)=(q) (I.T₀ (c.grading.val x))*(q) I.Z := by
  let R := f.operator.val.comp (I.Tf x)-(I.Tf (c.grading.val x)).comp w.operator.val
  let R' := mixedConnectionAdjoint f.operator w.operator
    (creationAdjointOfInner I.hf.1 I.hf.2.1 x) (creationAdjointOfInner I.hf.1 I.hf.2.1 (c.grading.val x))
  have hR := mixedConnection_isAdjoint f.operator w.operator _ _ _ _
    (creationAdjointOfInner_isAdjoint I.hf.1 I.hf.2.1 x)
    (creationAdjointOfInner_isAdjoint I.hf.1 I.hf.2.1 (c.grading.val x))
  have hdef : I.Z*I.T₀ x-I.T₀ (c.grading.val x)*I.Z=link12 M N P R R' hR :=
    link12_defect M N P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl)
  have hRcompact : R ∈ (N).mixedCompactOperators (M) := by
    have h := I.hf.2.2.2.2.2.1 (c.grading.val x)
    have hg : c.grading.val (c.grading.val x)=x := congrArg (fun F : c.E.hilbert.adjointable => F.val x) c.grading_square
    rw [hg] at h
    change f.operator.val.comp (I.Tf x)-(I.Tf (c.grading.val x)).comp w.operator.val ∈ _
    rw [← neg_sub]
    exact ((N).mixedCompactOperators (M)).neg_mem h
  exact realCalkin_intertwine I.E _ _ _ _ hdef (link12_compact M N P hR hRcompact)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
omit [CStarRing A] [StarModule 𝕜 A] in
theorem Z_T₁_quotient (x : v.E.hilbert.V) :
    (q) I.Z*(q) (I.T₁ x)=(q) (I.T₁ (v.grading.val x))*(q) I.Z := by
  let R := f.operator.val.comp (I.T x)-(I.T (v.grading.val x)).comp b.operator.val
  let R' := mixedConnectionAdjoint f.operator b.operator
    (creationAdjointOfInner I.hI I.hD x) (creationAdjointOfInner I.hI I.hD (v.grading.val x))
  have hR := mixedConnection_isAdjoint f.operator b.operator _ _ _ _
    (creationAdjointOfInner_isAdjoint I.hI I.hD x)
    (creationAdjointOfInner_isAdjoint I.hI I.hD (v.grading.val x))
  have hdef : I.Z*I.T₁ x-I.T₁ (v.grading.val x)*I.Z=link13 M N P R R' hR :=
    link13_defect M N P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl)
  have hRcompact : R ∈ (P).mixedCompactOperators (M) := by
    have h := I.hConn (v.grading.val x)
    have hg : v.grading.val (v.grading.val x)=x := congrArg (fun F : v.E.hilbert.adjointable => F.val x) v.grading_square
    rw [hg] at h
    change f.operator.val.comp (I.T x)-(I.T (v.grading.val x)).comp b.operator.val ∈ _
    rw [← neg_sub]
    exact ((P).mixedCompactOperators (M)).neg_mem h
  exact realCalkin_intertwine I.E _ _ _ _ hdef (link13_compact M N P hR hRcompact)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Y_T₀_link (x : c.E.hilbert.V) : ∃ (L : (H).adjointable) (a : v.E.hilbert.adjointable),
    a.val ∈ v.E.hilbert.compactOperators ∧ I.Y*I.T₀ x-I.T₀ (c.grading.val x)*I.Y=L ∧
      L*star L=diag (I.ampV a) 0 0 := by
  have hR := amplifiedConnectionDefect_isAdjoint I.hw I.hf I.hI I.hD x
  obtain ⟨a,ha,he⟩ := amplifiedConnectionDefect_square_compact I.hv I.hw I.hf I.hI I.hD I.hT₀ x
  refine ⟨link12 M N P _ _ hR,a,ha,link12_defect M N P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl),?_⟩
  exact link12_square M N P _ _ _ _ hR hR _ (fun z => congrArg (fun a : (M).adjointable => a.val z) he.symm)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Y_T₀_defect (x : c.E.hilbert.V) :
    (q) I.Y*(q) (I.T₀ x)-(q) (I.T₀ (c.grading.val x))*(q) I.Y ∈ I.K₁.submodule :=
  map_twisted_mem_of_square (q) (realCalkinHom_star I.E) I.K₁ (fun a => diag (I.ampV a) 0 0)
    (fun a => a.val ∈ v.E.hilbert.compactOperators) (fun _ ha => I.ampV_compact_mem ha) _ _ _ (I.Y_T₀_link x)

end SkandalisLinkingInput

end Bost.KK.Associativity
