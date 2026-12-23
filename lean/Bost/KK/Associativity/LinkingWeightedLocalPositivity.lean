module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingIdealMembership
public import Bost.KK.Associativity.RealCalkinMaps
public import Bost.KK.Associativity.LinkingRepresentation
public import Bost.KK.Existence.BridgePerturbation
public import Bost.KK.Associativity.LinkingQuotientAlgebra
public import Bost.KK.Associativity.LinkingProductPositivity

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

private theorem exists_isPos_compact_perturbation {𝕜 : Type} [RCLike 𝕜] {B : Type*}
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
    (M₀ : HilbertModule 𝕜 B) (R : M₀.adjointable) (hR : star R=R)
    (h : ∃ k ∈ M₀.compactOperators, KasparovCycle.IsPositiveOperator (M := M₀) (R.val+k)) :
    ∃ S : M₀.adjointable, IsPos S ∧ (S-R).val ∈ M₀.compactOperators := by
  obtain ⟨k,hk,hp⟩ := h
  let kA : M₀.adjointable := ⟨k,M₀.compactOperators_le_adjointable hk⟩
  let : NormedAlgebra ℝ M₀.adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _
  refine ⟨(1/2 : ℝ) • (R+kA+star (R+kA)),bridgeSymmPositiveOfInner M₀ (R+kA) hp,?_⟩
  have he : (1/2 : ℝ) • (R+kA+star (R+kA))-R=(1/2 : ℝ) • (kA+star kA) := by
    rw [star_add,hR]
    module
  rw [he]
  exact (M₀.compactOperators).smul_mem ((1/2 : ℝ) : 𝕜)
    ((M₀.compactOperators).add_mem hk (star_val_mem_compact _ (T := kA) hk))

private theorem map_weighted_positive_of_lift {R U F V : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [Ring U] [StarRing U] [FunLike F U R] [RingHomClass F U R] (q : F) (hstar : ∀ x, q (star x)=star (q x))
    (hpos : ∀ s, IsPos s → 0 ≤ q s) (m : R) (p x y : U) (K : Submodule ℂ R) (hm : 0 ≤ m)
    (hX : Commute m (q x)) (hY : Commute m (q y)) (hP : Commute m (q p)) (hkill : ∀ z ∈ K, m*z=0)
    (A : V → U) (S : V → Prop) (hA : ∀ k, S k → q (A k) ∈ K)
    (h : ∃ (s t : U) (k : V), S k ∧ p*(x*y+y*x)*star p=t ∧ star t=t ∧ IsPos s ∧ s-t=A k) :
    0 ≤ q p*(m*(q x*q y+q y*q x))*star (q p) := by
  obtain ⟨s,t,k,hk,he,ht,hs,hd⟩ := h
  have hqt : q t=q p*(q x*q y+q y*q x)*star (q p) := by
    rw [← he]
    simp only [map_mul,map_add,hstar]
  have hSA : IsSelfAdjoint (q t) := by
    change star (q t)=q t
    rw [← hstar,ht]
  exact linking_weighted_positive m (q p) (q x) (q y) (q t) (q s) hm (hpos s hs) hSA hX hY hP hqt
    (hkill _ (by rw [← map_sub,hd]; exact hA k hk))

section AmplifiedDiagonal

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B]
  [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] (M N P : HilbertModule 𝕜 B) {V F : Type*} [Ring V] [StarRing V]
  [FunLike F V M.adjointable] [RingHomClass F V M.adjointable] [StarHomClass F V M.adjointable] (A : F)

private theorem diag3_amp_sandwich (r x y : V) (z : N.adjointable) :
    diag3 M N P (A r) 0 0*(diag3 M N P (A x) 0 0*diag3 M N P (A y) z 0+
      diag3 M N P (A y) z 0*diag3 M N P (A x) 0 0)*star (diag3 M N P (A r) 0 0)=
      diag3 M N P (A (r*(x*y+y*x)*star r)) 0 0 := by
  rw [diag3_star]
  simp only [diag3_mul,diag3_add,zero_mul,mul_zero,add_zero,star_zero,map_mul,map_add,map_star]

omit [RingHomClass F V M.adjointable] in
private theorem diag3_amp_star (x : V) (hx : star x=x) :
    star (diag3 M N P (A x) 0 0)=diag3 M N P (A x) 0 0 := by
  rw [diag3_star,← map_star,hx,star_zero,star_zero]

private theorem diag3_amp_isPos (x : V) (hx : ∃ u : V, x=star u*u) : IsPos (diag3 M N P (A x) 0 0) := by
  obtain ⟨u,rfl⟩ := hx
  refine ⟨diag3 M N P (A u) 0 0,?_⟩
  rw [map_mul,map_star,diag3_star,diag3_mul]
  simp only [star_zero,mul_zero]

omit [StarRing V] [StarHomClass F V M.adjointable] in
private theorem diag3_amp_sub (x y : V) :
    diag3 M N P (A x) 0 0-diag3 M N P (A y) 0 0=diag3 M N P (A (x-y)) 0 0 := by
  simp only [diag3_sub,← map_sub,sub_self]

end AmplifiedDiagonal

section AmplifiedLift

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A B C : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {x : KasparovCycle α β} {y : KasparovCycle β γ} {z : KasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}

omit [CStarRing A] in
private theorem productWith_exists_isPos_lift (h : ProductWith x y z T) (hx : star x.operator=x.operator)
    (hz : star z.operator=z.operator) (a : A) :
    ∃ R S : z.E.hilbert.adjointable,
      R=repAdj z a*(ampHom h.1 h.2.1 x.operator*z.operator+z.operator*ampHom h.1 h.2.1 x.operator)*
        star (repAdj z a) ∧ star R=R ∧ IsPos S ∧ (S-R).val ∈ z.E.hilbert.compactOperators := by
  have hAmp : star (ampHom h.1 h.2.1 x.operator)=ampHom h.1 h.2.1 x.operator :=
    (map_star (ampHom h.1 h.2.1) _).symm.trans (congrArg (ampHom h.1 h.2.1) hx)
  obtain ⟨R,hR⟩ : ∃ R : z.E.hilbert.adjointable, R=repAdj z a*
      (ampHom h.1 h.2.1 x.operator*z.operator+z.operator*ampHom h.1 h.2.1 x.operator)*
      star (repAdj z a) := ⟨_,rfl⟩
  have hRSa : star R=R := by
    rw [hR]; exact star_sandwich_anticommutator _ _ _ hAmp hz
  have hPos : ∃ k ∈ z.E.hilbert.compactOperators,
      KasparovCycle.IsPositiveOperator («M» := z.E.hilbert) (R.val+k) := by
    rw [hR,repAdj_star]
    exact productWith_amp_positive h a
  obtain ⟨S,hS,hSc⟩ := exists_isPos_compact_perturbation z.E.hilbert R hRSa hPos
  exact ⟨R,S,hR,hRSa,hS,hSc⟩

end AmplifiedLift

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

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem XY_lift (hc : IsSA c) (hv : IsSA v) (a : A) :
    ∃ (s t : (H).adjointable) (k : v.E.hilbert.adjointable), k.val ∈ v.E.hilbert.compactOperators ∧
      I.π a*(I.X*I.Y+I.Y*I.X)*star (I.π a)=t ∧ star t=t ∧ IsPos s ∧ s-t=diag (I.ampV k) 0 0 := by
  obtain ⟨R,S,hR,hRSa,hS,hSc⟩ := productWith_exists_isPos_lift I.hv hc hv a
  refine ⟨diag (I.ampV S) 0 0,diag (I.ampV R) 0 0,S-R,hSc,?_,
    diag3_amp_star M N P I.ampV R hRSa,diag3_amp_isPos M N P I.ampV S hS,diag3_amp_sub M N P I.ampV S R⟩
  have hπ : I.π a=diag (I.ampV (repAdj v.toKasparovCycle a)) 0 0 := by
    unfold π
    rw [I.ampV_rep a]
  have hX : I.X=diag (I.ampV (I.ampCV c.operator)) 0 0 := by
    unfold X
    rw [I.amp_assoc]
  have hY : I.Y=diag (I.ampV v.operator) (I.ampD d.operator) 0 := rfl
  rw [hπ,hX,hY,hR]
  exact diag3_amp_sandwich M N P I.ampV _ _ _ _

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "MC" => complexHilbert (H)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => realCalkinHom I.E

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem XY_weighted_positive (hc : IsSA c) (hv : IsSA v) (m : (J).Quotient) (hm : 0 ≤ m)
    (hX : Commute m ((q) I.X)) (hY : Commute m ((q) I.Y)) (hπ : ∀ a, Commute m ((q) (I.π a)))
    (hkill : ∀ x ∈ I.K₁.submodule, m*x=0) (a : A) :
    0 ≤ (q) (I.π a)*(m*((q) I.X*(q) I.Y+(q) I.Y*(q) I.X))*star ((q) (I.π a)) :=
  map_weighted_positive_of_lift (q) (realCalkinHom_star I.E) (realCalkin_nonneg I.E) m (I.π a) I.X I.Y
    I.K₁.submodule hm hX hY (hπ a) hkill (fun k => diag (I.ampV k) 0 0)
    (fun k => k.val ∈ v.E.hilbert.compactOperators) (fun _ hk => I.ampV_compact_mem hk) (I.XY_lift hc hv a)

end SkandalisLinkingInput

end Bost.KK.Associativity
