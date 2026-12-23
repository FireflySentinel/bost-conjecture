module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingCreationContinuity
public import Bost.KK.Associativity.ConcreteLinking
public import Bost.KK.Associativity.RealCalkin

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

section Generic

variable {R U F : Type*} [CStarAlgebra R] [Ring U] [TopologicalSpace U] [FunLike F U R]
  [RingHomClass F U R] (q : F)

theorem creationRightIdeal_comp_le_of_dense {𝕜 V X Y : Type*} [Semiring 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (hq : Continuous q) (T₀ : X → U) (T₁ : V → U) (T₂ : Y → U) (Tv : X → Y → V)
    (s : 𝕜 → U) (hT : Continuous T₁) (h0 : T₁ 0=0) (hadd : ∀ x y, T₁ (x+y)=T₁ x+T₁ y)
    (hsmul : ∀ (r : 𝕜) x, T₁ (r•x)=T₁ x*s r)
    (hd : Dense (Submodule.span 𝕜 (Set.range fun p : X × Y => Tv p.1 p.2) : Set V))
    (ha : ∀ u y, T₁ (Tv u y)=T₀ u*T₂ y) :
    (creationRightIdeal (q ∘ T₁)).submodule ≤ (creationRightIdeal (q ∘ T₀)).submodule := by
  apply creationRightIdeal_le
  intro x
  let K := creationRightIdeal (q ∘ T₀)
  let S : Submodule 𝕜 V :=
    { carrier := {x | q (T₁ x) ∈ K.submodule}
      zero_mem' := by
        change q (T₁ 0) ∈ K.submodule
        rw [h0,map_zero]; exact K.submodule.zero_mem
      add_mem' := fun {x y} hx hy => by
        change q (T₁ (x+y)) ∈ K.submodule
        rw [hadd,map_add]
        exact K.submodule.add_mem hx hy
      smul_mem' := fun r x hx => by
        change q (T₁ (r•x)) ∈ K.submodule
        rw [hsmul,map_mul]
        exact K.mul_mem_right hx _ }
  have hS : IsClosed (S : Set V) := K.isClosed.preimage (hq.comp hT)
  apply mem_of_dense_span hd S hS _ x
  rintro _ ⟨⟨u,y⟩,rfl⟩
  change q (T₁ (Tv u y)) ∈ K.submodule
  rw [ha,map_mul]
  exact K.mul_mem_right (mem_creationRightIdeal (q ∘ T₀) u) _

theorem map_compact_mem_creationRightIdeal [Star U] {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B]
    [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] (E : HilbertModule 𝕜 B)
    (hq : Continuous q) (T₀ : E.V → U) (A : E.adjointable → U) (s : 𝕜 → U) (hA : Continuous A)
    (h0 : A 0=0) (hadd : ∀ a b, A (a+b)=A a+A b) (hsmul : ∀ (r : 𝕜) a, A (r•a)=A a*s r)
    (hrank : ∀ x y, T₀ x*star (T₀ y)=A (E.adjointableRankOne x y)) {a : E.adjointable}
    (ha : a.val ∈ E.compactOperators) : q (A a) ∈ (creationRightIdeal (q ∘ T₀)).submodule := by
  let K := creationRightIdeal (q ∘ T₀)
  have hspan : ∀ a ∈ Submodule.span 𝕜 (Set.range fun p : E.V × E.V =>
      E.adjointableRankOne p.1 p.2), q (A a) ∈ K.submodule := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨⟨x,y⟩,rfl⟩ := ha
      rw [← hrank,map_mul]
      exact K.mul_mem_right (mem_creationRightIdeal (q ∘ T₀) x) _
    | zero => rw [h0,map_zero]; exact K.submodule.zero_mem
    | add a b ha hb hA hB =>
      rw [hadd,map_add]
      exact K.submodule.add_mem hA hB
    | smul r a ha hA =>
      rw [hsmul,map_mul]
      exact K.mul_mem_right hA _
  exact closure_minimal hspan (K.isClosed.preimage (hq.comp hA)) ((E.mem_closure_adjointableRankOne a).mpr ha)

end Generic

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
    [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar]
    [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem q_continuous : Continuous (q) :=
  ((OAI.Pureness.ClosedStarIdeal.quotientStarHom_continuous (J)).comp
    (complexifyAdjointableHom_continuous (H))).congr (fun _ => rfl)

def K₀ : ClosedRightIdeal (J).Quotient := creationRightIdeal ((q) ∘ I.T₀)
def K₁ : ClosedRightIdeal (J).Quotient := creationRightIdeal ((q) ∘ I.T₁)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] in
theorem q_T₀_mem (x : c.E.hilbert.V) : (q) (I.T₀ x) ∈ I.K₀.submodule :=
  mem_creationRightIdeal ((q) ∘ I.T₀) x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] in
theorem q_T₁_mem (x : v.E.hilbert.V) : (q) (I.T₁ x) ∈ I.K₁.submodule :=
  mem_creationRightIdeal ((q) ∘ I.T₁) x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem T₁_add (x y : v.E.hilbert.V) : I.T₁ (x+y)=I.T₁ x+I.T₁ y := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · exact DFunLike.congr_fun (map_add I.T x y) z.2
    · change 0=(0 : (N).V)+0; simp
  · change 0=(0 : (P).V)+0; simp

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem T₁_smul (r : 𝕜) (x : v.E.hilbert.V) : I.T₁ (r•x)=I.T₁ x*(r•(1:(H).adjointable)) := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · change I.T (r•x) z.2=I.T x (r•z.2)
      rw [map_smul,smul_apply,map_smul]
    · rfl
  · rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem T₁_zero : I.T₁ 0=0 := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · change I.T 0 z.2=0; rw [map_zero,zero_apply]
    · rfl
  · rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem K₁_le_K₀ : I.K₁.submodule ≤ I.K₀.submodule :=
  creationRightIdeal_comp_le_of_dense (q) I.q_continuous I.T₀ I.T₁ I.T₂ (fun u y => I.Tv u y)
    (fun r : 𝕜 => r•(1:(H).adjointable)) I.T₁_continuous I.T₁_zero I.T₁_add I.T₁_smul I.hv.2.1 I.T_assoc

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
omit [CStarRing A] [StarModule 𝕜 A] [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [CStarRing C] [StarModule 𝕜 C] [Fact (IsCStar 𝕜 B)] in
theorem diag3_first_smul {V : Type*} [AddCommMonoid V] [Module 𝕜 V] (A' : V →ₗ[𝕜] (M).adjointable) (r : 𝕜)
    (a : V) : diag (A' (r•a)) 0 0=diag (A' a) 0 0*diag (r•(1:(M).adjointable)) 0 0 := by
  rw [map_smul,diag3_mul,mul_smul_comm,mul_one,zero_mul,zero_mul]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] in
theorem ampC_compact_mem {a : c.E.hilbert.adjointable} (ha : a.val ∈ c.E.hilbert.compactOperators) :
    (q) (diag (I.ampC a) 0 0) ∈ I.K₀.submodule :=
  map_compact_mem_creationRightIdeal (q) c.E.hilbert I.q_continuous I.T₀
    (fun x => diag (I.ampC x) 0 0) (fun r : 𝕜 => diag (r•(1:(M).adjointable)) 0 0)
    (diag3_continuous M N P _ _ _ (ampHom_continuous I.hf.1 I.hf.2.1) continuous_const continuous_const)
    (by simp only [map_zero,diag3_zero]) (fun a b => by simp only [map_add,diag3_add,add_zero])
    (fun r a => diag3_first_smul (f := f) (w := w) (b := b) I.ampC.toAlgHom.toLinearMap r a)
    I.T₀_square ha

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem ampV_compact_mem {a : v.E.hilbert.adjointable} (ha : a.val ∈ v.E.hilbert.compactOperators) :
    (q) (diag (I.ampV a) 0 0) ∈ I.K₁.submodule :=
  map_compact_mem_creationRightIdeal (q) v.E.hilbert I.q_continuous I.T₁
    (fun x => diag (I.ampV x) 0 0) (fun r : 𝕜 => diag (r•(1:(M).adjointable)) 0 0)
    (diag3_continuous M N P _ _ _ (ampHom_continuous I.hI I.hD) continuous_const continuous_const)
    (by simp only [map_zero,diag3_zero]) (fun a b => by simp only [map_add,diag3_add,add_zero])
    (fun r a => diag3_first_smul (f := f) (w := w) (b := b) I.ampV.toAlgHom.toLinearMap r a)
    I.T₁_square ha

end SkandalisLinkingInput

end Bost.KK.Associativity
