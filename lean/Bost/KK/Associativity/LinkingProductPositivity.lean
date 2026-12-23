module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingRepresentation
public import Bost.KK.Associativity.ConcreteLinking
public import Bost.KK.Associativity.RealCalkin
public import Bost.KK.Associativity.LinkingDiagonalPositivity
public import Bost.KK.Existence.Separable
public import Bost.KK.Group.Diagonal

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

theorem star_sandwich_anticommutator {U : Type*} [Ring U] [StarRing U] (r x y : U) (hx : star x=x)
    (hy : star y=y) : star (r*(x*y+y*x)*star r)=r*(x*y+y*x)*star r := by
  simp only [star_mul,star_add,star_star,hx,hy]
  noncomm_ring

section AmplificationPositivity

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A B C : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {x : KasparovCycle α β} {y : KasparovCycle β γ} {z : KasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}

omit [CStarRing A] in
theorem productWith_amp_positive (h : ProductWith x y z T) (a : A) :
    ∃ k ∈ z.E.hilbert.compactOperators, KasparovCycle.IsPositiveOperator (M := z.E.hilbert)
      ((repAdj z a*(ampHom h.1 h.2.1 x.operator*z.operator+z.operator*ampHom h.1 h.2.1 x.operator)*
        repAdj z (star a) : z.E.hilbert.adjointable).val+k) := by
  obtain ⟨S,hS,hPos⟩ := h.2.2.2.2.2.2
  have hS' : S=ampHom h.1 h.2.1 x.operator := by
    apply Subtype.ext
    apply amp_ext h.2.1
    intro e η
    exact (hS e η).trans (ampHom_apply h.1 h.2.1 x.operator e η).symm
  subst S
  exact hPos a

end AmplificationPositivity

section CalkinPositivity

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {B : Type*}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "q" => realCalkinHom E

theorem realCalkin_anticommutator_nonneg (a x z u : E.hilbert.adjointable) (hu : a*(x*z+z*x)*star a=u)
    (hPos : 0 ≤ (q) u) : 0 ≤ (q) a*((q) x*(q) z+(q) z*(q) x)*star ((q) a) := by
  simp only [← map_mul,← map_add,← map_star,hu]
  exact hPos

theorem realCalkin_sandwich_nonneg (t r S u : E.hilbert.adjointable) (ht : star t*t=r) (hu : r*S*r=u)
    (hPos : 0 ≤ (q) u) : 0 ≤ (star ((q) t)*(q) t)*(q) S*(star ((q) t)*(q) t) := by
  simp only [← map_star,← map_mul,ht,hu]
  exact hPos

end CalkinPositivity

section DiagonalPositivity

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {B : Type*}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {β : IsometricAction 𝕜 G B} (M N P : EquivariantHilbertModule β)

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "E₃" => sumEquivariant (sumEquivariant M N) P
local notation "diag" => diag3 M.hilbert N.hilbert P.hilbert
local notation "q" => realCalkinHom (E₃)

theorem realCalkin_diagonalFirst_nonneg (R : M.hilbert.adjointable) (hRsa : star R=R)
    (hRPos : ∃ k ∈ M.hilbert.compactOperators,
      KasparovCycle.IsPositiveOperator (M := M.hilbert) (R.val+k)) :
    0 ≤ (q) (diag R 0 0) := by
  rw [realCalkinHom_apply]
  exact diagonalFirst_positive M.hilbert N.hilbert P.hilbert R hRsa hRPos

theorem realCalkin_diagonalSecond_nonneg (R : N.hilbert.adjointable) (hRsa : star R=R)
    (hRPos : ∃ k ∈ N.hilbert.compactOperators,
      KasparovCycle.IsPositiveOperator (M := N.hilbert) (R.val+k)) :
    0 ≤ (q) (diag 0 R 0) := by
  rw [realCalkinHom_apply]
  exact diagonalSecond_positive M.hilbert N.hilbert P.hilbert R hRsa hRPos

end DiagonalPositivity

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
local instance productPosSep : SeparableSpace (H).V :=
  (H).separableSpace_of_generalCountablyGenerated
    (sum_countablyGenerated (sum_countablyGenerated f.countablyGenerated w.countablyGenerated) b.countablyGenerated)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Z_X_positive (hc : IsSA c) (hf : IsSA f) (a : A) :
    0 ≤ (q) (I.π a)*((q) I.X*(q) I.Z+(q) I.Z*(q) I.X)*star ((q) (I.π a)) := by
  have hAmp : star (I.ampC c.operator)=I.ampC c.operator := (map_star I.ampC _).symm.trans (congrArg I.ampC hc)
  let R := repAdj f.toKasparovCycle a*(I.ampC c.operator*f.operator+f.operator*I.ampC c.operator)*
    star (repAdj f.toKasparovCycle a)
  have hR : I.π a*(I.X*I.Z+I.Z*I.X)*star (I.π a)=diag R 0 0 := by
    unfold π X Z
    rw [diag3_star]
    simp only [diag3_mul,diag3_add,zero_mul,mul_zero,add_zero,star_zero,R]
  have hPos : ∃ k ∈ (M).compactOperators, KasparovCycle.IsPositiveOperator («M» := (M)) (R.val+k) := by
    dsimp only [R]
    rw [repAdj_star]
    exact productWith_amp_positive I.hf a
  exact realCalkin_anticommutator_nonneg I.E (I.π a) I.X I.Z (diag R 0 0) hR
    (realCalkin_diagonalFirst_nonneg f.E w.E b.E R (star_sandwich_anticommutator _ _ _ hAmp hf) hPos)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem W_positive (hd : IsSA d) (hw : IsSA w) (x : c.E.hilbert.V) :
    let r := star ((q) (I.T₀ x))*((q) (I.T₀ x))
    0 ≤ r*(q) I.W*r := by
  let a := c.E.hilbert.inner x x
  have ha : star a=a := c.E.hilbert.inner_star _ _
  have hAmp : star (I.ampD d.operator)=I.ampD d.operator := (map_star I.ampD _).symm.trans (congrArg I.ampD hd)
  have hr : star (repAdj w.toKasparovCycle a)=repAdj w.toKasparovCycle a := by rw [repAdj_star,ha]
  let R := repAdj w.toKasparovCycle a*(I.ampD d.operator*w.operator+w.operator*I.ampD d.operator)*
    repAdj w.toKasparovCycle a
  have hRsa : star R=R := by
    have h := star_sandwich_anticommutator (repAdj w.toKasparovCycle a) (I.ampD d.operator) w.operator hAmp hw
    rwa [hr] at h
  have hPos : ∃ k ∈ (N).compactOperators, KasparovCycle.IsPositiveOperator («M» := (N)) (R.val+k) := by
    have h := productWith_amp_positive I.hw a
    rwa [ha] at h
  have hR : diag 0 (repAdj w.toKasparovCycle a) 0*I.W*diag 0 (repAdj w.toKasparovCycle a) 0=diag 0 R 0 := by
    unfold W
    simp only [diag3_mul,mul_zero,R]
  exact realCalkin_sandwich_nonneg I.E (I.T₀ x) (diag 0 (repAdj w.toKasparovCycle a) 0) I.W (diag 0 R 0)
    (I.T₀_gram x x) hR (realCalkin_diagonalSecond_nonneg f.E w.E b.E R hRsa hPos)

end SkandalisLinkingInput

end Bost.KK.Associativity
