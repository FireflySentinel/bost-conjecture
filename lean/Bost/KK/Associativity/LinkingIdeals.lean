module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.RealCalkinMaps
public import Bost.KK.Associativity.LinkingConnectionDefects

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

theorem anti_intertwining_from_defects {R : Type*} [CStarAlgebra R]
    (K : ClosedRightIdeal R) (Y Z W tx ty : R)
    (hZ : Z*tx=ty*Z) (hZ' : Z*ty=tx*Z)
    (hY : Y*tx-ty*Y ∈ K.submodule) (hY' : Y*ty-tx*Y ∈ K.submodule)
    (hN : K.Normalizes Z) (hW : tx*(Y*Z+Z*Y)=tx*W) :
    (Y*Z+Z*Y)*tx-tx*W ∈ K.submodule := by
  have hL := K.submodule.add_mem (K.mul_mem_right hY' Z) (hN _ hY)
  have he : (Y*Z+Z*Y)*tx-tx*W=(Y*ty-tx*Y)*Z+Z*(Y*tx-ty*Y) := by
    rw [← hW]
    calc
      _ = Y*(Z*tx)+Z*(Y*tx)-tx*(Y*Z+Z*Y) := by noncomm_ring
      _ = Y*(ty*Z)+Z*(Y*tx)-tx*(Y*Z+Z*Y) := by rw [hZ]
      _ = Y*(ty*Z)+Z*(Y*tx)-tx*(Y*Z)-(Z*ty)*Y := by rw [hZ']; noncomm_ring
      _ = _ := by noncomm_ring
  exact he.symm ▸ hL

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

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem X_normalizer (hc : IsSA c) :
    (q) I.X ∈ I.K₁.normalizer ∧ (q) I.X ∈ I.K₀.normalizer := by
  have h₁ (x : v.E.hilbert.V) : (q) I.X*(q) (I.T₁ x) ∈ I.K₁.submodule := by
    rw [← realCalkinHom_mul I.E,I.X_T₁]
    exact I.q_T₁_mem _
  have h₀ (x : c.E.hilbert.V) : (q) I.X*(q) (I.T₀ x) ∈ I.K₀.submodule := by
    rw [← realCalkinHom_mul I.E,I.X_T₀]
    exact I.q_T₀_mem _
  have hs := (I.X_sa hc).map (q)
  refine ⟨creationRightIdeal_mem_normalizer ((q) ∘ I.T₁) h₁ ?_,creationRightIdeal_mem_normalizer ((q) ∘ I.T₀) h₀ ?_⟩
  · intro x
    change star ((q) I.X)*(q) (I.T₁ x) ∈ I.K₁.submodule
    rw [hs.star_eq]
    exact h₁ x
  · intro x
    change star ((q) I.X)*(q) (I.T₀ x) ∈ I.K₀.submodule
    rw [hs.star_eq]
    exact h₀ x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Y_normalizer (hv : IsSA v) (hd : IsSA d) :
    (q) I.Y ∈ I.K₁.normalizer ∧ (q) I.Y ∈ I.K₀.normalizer := by
  have h₁ (x : v.E.hilbert.V) : (q) I.Y*(q) (I.T₁ x) ∈ I.K₁.submodule := by
    rw [← realCalkinHom_mul I.E,I.Y_T₁]
    exact I.q_T₁_mem _
  have h₀ (x : c.E.hilbert.V) : (q) I.Y*(q) (I.T₀ x) ∈ I.K₀.submodule := by
    have h := I.K₁_le_K₀ (I.Y_T₀_defect x)
    have hh := I.K₀.mul_mem_right (I.q_T₀_mem (c.grading.val x)) ((q) I.Y)
    have hsum := I.K₀.submodule.add_mem h hh
    rw [sub_add_cancel] at hsum
    exact hsum
  have hs := (I.Y_sa hv hd).map (q)
  refine ⟨creationRightIdeal_mem_normalizer ((q) ∘ I.T₁) h₁ ?_,creationRightIdeal_mem_normalizer ((q) ∘ I.T₀) h₀ ?_⟩
  · intro x
    change star ((q) I.Y)*(q) (I.T₁ x) ∈ I.K₁.submodule
    rw [hs.star_eq]
    exact h₁ x
  · intro x
    change star ((q) I.Y)*(q) (I.T₀ x) ∈ I.K₀.submodule
    rw [hs.star_eq]
    exact h₀ x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Z_normalizer (hf : IsSA f) (hw : IsSA w) (hb : IsSA b) :
    (q) I.Z ∈ I.K₁.normalizer ∧ (q) I.Z ∈ I.K₀.normalizer := by
  have h₁ (x : v.E.hilbert.V) : (q) I.Z*(q) (I.T₁ x) ∈ I.K₁.submodule := by
    rw [I.Z_T₁_quotient]
    exact I.K₁.mul_mem_right (I.q_T₁_mem _) _
  have h₀ (x : c.E.hilbert.V) : (q) I.Z*(q) (I.T₀ x) ∈ I.K₀.submodule := by
    rw [I.Z_T₀_quotient]
    exact I.K₀.mul_mem_right (I.q_T₀_mem _) _
  have hs := (I.Z_sa hf hw hb).map (q)
  refine ⟨creationRightIdeal_mem_normalizer ((q) ∘ I.T₁) h₁ ?_,creationRightIdeal_mem_normalizer ((q) ∘ I.T₀) h₀ ?_⟩
  · intro x
    change star ((q) I.Z)*(q) (I.T₁ x) ∈ I.K₁.submodule
    rw [hs.star_eq]
    exact h₁ x
  · intro x
    change star ((q) I.Z)*(q) (I.T₀ x) ∈ I.K₀.submodule
    rw [hs.star_eq]
    exact h₀ x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem π_normalizer (a : A) : (q) (I.π a) ∈ I.K₁.normalizer ∧ (q) (I.π a) ∈ I.K₀.normalizer := by
  have h₁ (a : A) (x : v.E.hilbert.V) : (q) (I.π a)*(q) (I.T₁ x) ∈ I.K₁.submodule := by
    rw [← realCalkinHom_mul I.E,I.π_T₁]
    exact I.q_T₁_mem _
  have h₀ (a : A) (x : c.E.hilbert.V) : (q) (I.π a)*(q) (I.T₀ x) ∈ I.K₀.submodule := by
    rw [← realCalkinHom_mul I.E,I.π_T₀]
    exact I.q_T₀_mem _
  refine ⟨creationRightIdeal_mem_normalizer ((q) ∘ I.T₁) (h₁ a) ?_,creationRightIdeal_mem_normalizer ((q) ∘ I.T₀) (h₀ a) ?_⟩
  · intro x
    change star ((q) (I.π a))*(q) (I.T₁ x) ∈ I.K₁.submodule
    rw [← realCalkinHom_star I.E,I.π_star]
    exact h₁ (star a) x
  · intro x
    change star ((q) (I.π a))*(q) (I.T₀ x) ∈ I.K₀.submodule
    rw [← realCalkinHom_star I.E,I.π_star]
    exact h₀ (star a) x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem Γ_normalizer : (q) I.Γ ∈ I.K₁.normalizer ∧ (q) I.Γ ∈ I.K₀.normalizer := by
  have h₁ (x : v.E.hilbert.V) : (q) I.Γ*(q) (I.T₁ x) ∈ I.K₁.submodule := by
    rw [← realCalkinHom_mul I.E,I.Γ_T₁,realCalkinHom_mul I.E]
    exact I.K₁.mul_mem_right (I.q_T₁_mem _) _
  have h₀ (x : c.E.hilbert.V) : (q) I.Γ*(q) (I.T₀ x) ∈ I.K₀.submodule := by
    rw [← realCalkinHom_mul I.E,I.Γ_T₀,realCalkinHom_mul I.E]
    exact I.K₀.mul_mem_right (I.q_T₀_mem _) _
  have hs := (I.Γ_sa).map (q)
  refine ⟨creationRightIdeal_mem_normalizer ((q) ∘ I.T₁) h₁ ?_,creationRightIdeal_mem_normalizer ((q) ∘ I.T₀) h₀ ?_⟩
  · intro x
    change star ((q) I.Γ)*(q) (I.T₁ x) ∈ I.K₁.submodule
    rw [hs.star_eq]
    exact h₁ x
  · intro x
    change star ((q) I.Γ)*(q) (I.T₀ x) ∈ I.K₀.submodule
    rw [hs.star_eq]
    exact h₀ x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem e₀_normalizer : (q) I.e₀ ∈ I.K₁.normalizer ∧ (q) I.e₀ ∈ I.K₀.normalizer := by
  have h₁ (x : v.E.hilbert.V) : (q) I.e₀*(q) (I.T₁ x) ∈ I.K₁.submodule := by
    rw [← realCalkinHom_mul I.E,I.e₀_T₁]
    exact I.q_T₁_mem _
  have h₀ (x : c.E.hilbert.V) : (q) I.e₀*(q) (I.T₀ x) ∈ I.K₀.submodule := by
    rw [← realCalkinHom_mul I.E,I.e₀_T₀]
    exact I.q_T₀_mem _
  have hs := (I.e₀_sa).map (q)
  refine ⟨creationRightIdeal_mem_normalizer ((q) ∘ I.T₁) h₁ ?_,creationRightIdeal_mem_normalizer ((q) ∘ I.T₀) h₀ ?_⟩
  · intro x
    change star ((q) I.e₀)*(q) (I.T₁ x) ∈ I.K₁.submodule
    rw [hs.star_eq]
    exact h₁ x
  · intro x
    change star ((q) I.e₀)*(q) (I.T₀ x) ∈ I.K₀.submodule
    rw [hs.star_eq]
    exact h₀ x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem T₀_square_normalizer (x : c.E.hilbert.V) :
    (q) (I.T₀ x*star (I.T₀ x)) ∈ I.K₁.normalizer := by
  have h₁ (y : v.E.hilbert.V) : (q) (I.T₀ x*star (I.T₀ x))*(q) (I.T₁ y) ∈ I.K₁.submodule := by
    rw [I.T₀_square,I.amp_assoc,← realCalkinHom_mul I.E,I.ampV_T₁]
    exact I.q_T₁_mem _
  have hs : IsSelfAdjoint ((q) (I.T₀ x*star (I.T₀ x))) := (IsSelfAdjoint.mul_star_self _).map (q)
  apply creationRightIdeal_mem_normalizer ((q) ∘ I.T₁) h₁
  intro y
  change star ((q) (I.T₀ x*star (I.T₀ x)))*(q) (I.T₁ y) ∈ I.K₁.submodule
  rw [hs.star_eq]
  exact h₁ y

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
omit [CStarRing A] [StarModule 𝕜 A] in
theorem T₁_neg (x : v.E.hilbert.V) : I.T₁ (-x)=-I.T₁ x := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · change I.T (-x) z.2=-(I.T x z.2)
      rw [map_neg,neg_apply]
    · change 0=-(0:(N).V); simp
  · change 0=-(0:(P).V); simp

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] [CStarRing A] [StarModule 𝕜 A] in
theorem anti_annihilates_T₁ (x : v.E.hilbert.V) :
    ((q) I.Y*(q) I.Z+(q) I.Z*(q) I.Y)*(q) (I.T₁ x)=0 := by
  let t (x : v.E.hilbert.V) := (q) (I.T₁ x)
  let Y := (q) I.Y
  let Z := (q) I.Z
  have hY (x : v.E.hilbert.V) : Y*t x=t (v.operator.val x) := by
    dsimp only [Y,t]
    rw [← realCalkinHom_mul I.E,I.Y_T₁]
  have hZ (x : v.E.hilbert.V) : Z*t x=t (v.grading.val x)*Z := I.Z_T₁_quotient x
  have he : v.grading.val (v.operator.val x)=-(v.operator.val (v.grading.val x)) :=
    congrArg (fun a : v.E.hilbert.adjointable => a.val x) v.operator_odd
  change (Y*Z+Z*Y)*t x=0
  calc
    _ = Y*(Z*t x)+Z*(Y*t x) := by noncomm_ring
    _ = (Y*t (v.grading.val x))*Z+Z*t (v.operator.val x) := by rw [hZ x,hY x,← mul_assoc]
    _ = t (v.operator.val (v.grading.val x))*Z+t (v.grading.val (v.operator.val x))*Z := by rw [hY,hZ]
    _ = _ := by rw [he]; dsimp only [t]; rw [I.T₁_neg,show (q) (-I.T₁ (v.operator.val (v.grading.val x)))=-(q) (I.T₁ (v.operator.val (v.grading.val x))) from
      RingHom.map_neg ((q)).toAlgHom.toRingHom _,neg_mul,add_neg_cancel]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A]
    [SeparableSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [Fact (IsCStar 𝕜 C)]
    [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous]
    [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
omit [CStarRing A] [StarModule 𝕜 A] in
theorem T₀_anti_right (x : c.E.hilbert.V) :
    I.T₀ x*(I.Y*I.Z+I.Z*I.Y)= I.T₀ x*I.W := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext
    · change I.Tf x ((I.ampD d.operator).val (w.operator.val z.1.2)+
        w.operator.val ((I.ampD d.operator).val z.1.2))=_
      rfl
    · rfl
  · rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [SeparableSpace A] [SeparableSpace B] [SeparableSpace C] [SeparableSpace D] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [δ.PreservesStar] [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem anti_intertwining_defect (hf : IsSA f) (hw : IsSA w) (hb : IsSA b) (x : c.E.hilbert.V) :
    ((q) I.Y*(q) I.Z+(q) I.Z*(q) I.Y)*(q) (I.T₀ x)-(q) (I.T₀ x)*(q) I.W ∈ I.K₁.submodule := by
  let y := c.grading.val x
  have hy : c.grading.val y=x := congrArg (fun a : c.E.hilbert.adjointable => a.val x) c.grading_square
  have hR₁ := I.Y_T₀_defect y
  rw [hy] at hR₁
  have hR₂ := I.Y_T₀_defect x
  have hN := (I.Z_normalizer hf hw hb).1
  have hZ : (q) I.Z*(q) (I.T₀ x)=(q) (I.T₀ y)*(q) I.Z := I.Z_T₀_quotient x
  have hZ' : (q) I.Z*(q) (I.T₀ y)=(q) (I.T₀ x)*(q) I.Z := by rw [I.Z_T₀_quotient,hy]
  have hW : (q) (I.T₀ x)*((q) I.Y*(q) I.Z+(q) I.Z*(q) I.Y)=(q) (I.T₀ x)*(q) I.W := by
    have he := congrArg (q) (I.T₀_anti_right x)
    exact ((realCalkinHom_mul I.E _ _).trans (congrArg (fun z => (q) (I.T₀ x)*z)
      ((realCalkinHom_add I.E _ _).trans (congrArg₂ (fun z w => z+w)
        (realCalkinHom_mul I.E _ _) (realCalkinHom_mul I.E _ _))))).symm.trans (he.trans (realCalkinHom_mul I.E _ _))
  exact anti_intertwining_from_defects I.K₁ ((q) I.Y) ((q) I.Z) ((q) I.W)
    ((q) (I.T₀ x)) ((q) (I.T₀ y)) hZ hZ' hR₂ hR₁ hN.1 hW

end SkandalisLinkingInput

end Bost.KK.Associativity
