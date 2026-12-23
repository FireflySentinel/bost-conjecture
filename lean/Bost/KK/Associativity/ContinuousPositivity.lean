module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.LinkingFinal
public import Bost.KK.Associativity.SkandalisWeights

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace MeasureTheory MeasureTheory.Measure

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

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem choose_and_finish (hc : IsSA c) (hd : IsSA d) (hb : IsSA b) (hv : IsSA v) (hw : IsSA w) (hf : IsSA f)
    (hcC : Continuous fun g : G => c.E.translate g c.operator) (hdC : Continuous fun g : G => d.E.translate g d.operator)
    (hbC : Continuous fun g : G => b.E.translate g b.operator) (hvC : Continuous fun g : G => v.E.translate g v.operator)
    (hwC : Continuous fun g : G => w.E.translate g w.operator) (hfC : Continuous fun g : G => f.E.translate g f.operator) :
    ∃ F' : f.toKasparovCycle.Operator, ∃ _hF' : ∀ a, Continuous fun g : G =>
      (f.E.translateMap g F'.val.val-F'.val.val)*f.representation a,
      star F'.val=F'.val ∧ PositiveAnticommutator f f.operator.val F'.val.val ∧
        ProductWith v.toKasparovCycle b.toKasparovCycle (f.toKasparovCycle.ofOperator F') I.T := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := MeasureTheory.Measure.haar
  let : SeparableSpace c.E.hilbert.V := c.E.hilbert.separableSpace_of_generalCountablyGenerated c.countablyGenerated
  let : SeparableSpace v.E.hilbert.V := v.E.hilbert.separableSpace_of_generalCountablyGenerated v.countablyGenerated
  let V := (Set.range I.π) ∪ {I.X,I.Y,I.Z,I.Γ,I.e₀}
  have hXV : I.X ∈ V := Or.inr (by simp)
  have hYV : I.Y ∈ V := Or.inr (by simp)
  have hZV : I.Z ∈ V := Or.inr (by simp)
  have hΓV : I.Γ ∈ V := Or.inr (by simp)
  have hEV : I.e₀ ∈ V := Or.inr (by simp)
  have hPV (a : A) : I.π a ∈ V := Or.inl (Set.mem_range_self a)
  have hVC : IsSeparable V := (isSeparable_range I.π_continuous).union
    (Set.Finite.isSeparable (by simp))
  have hVNC : ∀ x ∈ V, Continuous fun g : G => I.E.translate g x := by
    intro x hx
    rcases hx with hx|hx
    · obtain ⟨a,rfl⟩ := hx
      exact I.π_orbit a
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · exact I.X_orbit hcC
      · exact I.Y_orbit hvC hdC
      · exact I.Z_orbit hfC hwC hbC
      · exact I.Γ_orbit
      · exact I.e₀_orbit
  have hVNorm : ∀ x ∈ V, (q) x ∈ I.K₁.normalizer ∧ (q) x ∈ I.K₀.normalizer := by
    intro x hx
    rcases hx with hx|hx
    · obtain ⟨a,rfl⟩ := hx
      exact I.π_normalizer a
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · exact I.X_normalizer hc
      · exact I.Y_normalizer hv hd
      · exact I.Z_normalizer hf hw hb
      · exact I.Γ_normalizer
      · exact I.e₀_normalizer
  have hRel : SkandalisRelations (q) I.T₀ I.T₁ I.Y I.Z I.W V := {
    ideal_le := I.K₁_le_K₀
    normalizer := hVNorm
    square_normalizer := I.T₀_square_normalizer
    anticommutator_mul := I.anti_annihilates_T₁
    intertwining := I.anti_intertwining_defect hf hw hb
    positive := fun x => by rw [map_mul,map_star]; exact I.W_positive hd hw x }
  obtain ⟨m,u,⟨hm,hm₁,hu,hu₁,hmC,huC,hEq⟩,hP⟩ :=
    exists_skandalisWeights I.E μ I.T₀ I.T₁ I.π I.Y I.Z I.W
      I.T₀_continuous I.T₁_continuous I.π_continuous
      (fun g x => ⟨c.E.act g x,I.T₀_translate g x⟩)
      (fun g x => ⟨v.E.act g x,I.T₁_translate g x⟩)
      I.T₀_orbit I.T₁_orbit I.π_orbit (I.Y_sa hv hd) (I.Z_sa hf hw hb) (I.W_sa hd hw)
      (I.Y_orbit hvC hdC) (I.Z_orbit hfC hwC hbC) V hVC hVNC hYV hZV hPV hRel
  have hCom := hP.commute
  exact I.exists_from_weights hc hd hb hv hw hf (I.X_orbit hcC) (I.Y_orbit hvC hdC) (I.Z_orbit hfC hwC hbC)
    m u hm hm₁ hu hu₁ hmC huC hEq hP.left_zero hP.right_zero (hCom _ hXV).1 (hCom _ hXV).2
    (hCom _ hYV).1 (hCom _ hYV).2 (hCom _ hZV).1 (hCom _ hZV).2
    (hCom _ hΓV).1 (hCom _ hΓV).2 (hCom _ hEV).1 (hCom _ hEV).2
    (fun a => (hCom _ (hPV a)).1) (fun a => (hCom _ (hPV a)).2) hP.commute_pair hP.anticommutator hP.negative

end SkandalisLinkingInput

omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] [Fact (IsCStar 𝕜 A)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [β.StronglyContinuous] [γ.StronglyContinuous] [δ.StronglyContinuous] in
theorem exists_skandalisOperator_continuous {c : Uniqueness.Cyc.{w} α β}
    {d : Uniqueness.Cyc.{w} β γ} {b : Uniqueness.Cyc.{w} γ δ} {w : Uniqueness.Cyc.{w} β δ}
    {f : Uniqueness.Cyc.{w} α δ} {v : Uniqueness.Cyc.{w} α γ}
    {Tv : c.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] v.E.hilbert.V)}
    {Tw : d.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] w.E.hilbert.V)}
    {Tf : c.E.hilbert.V →L[𝕜] (w.E.hilbert.V →L[𝕜] f.E.hilbert.V)}
    {T : v.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] f.E.hilbert.V)}
    (hc : IsSA c) (hd : IsSA d) (hb : IsSA b) (hvs : IsSA v) (hws : IsSA w) (hfs : IsSA f)
    (hcC : Continuous fun g : G => c.E.translate g c.operator) (hdC : Continuous fun g : G => d.E.translate g d.operator)
    (hbC : Continuous fun g : G => b.E.translate g b.operator) (hvC : Continuous fun g : G => v.E.translate g v.operator)
    (hwC : Continuous fun g : G => w.E.translate g w.operator) (hfC : Continuous fun g : G => f.E.translate g f.operator)
    (hv : ProductWith c.toKasparovCycle d.toKasparovCycle v.toKasparovCycle Tv)
    (hw : ProductWith d.toKasparovCycle b.toKasparovCycle w.toKasparovCycle Tw)
    (hf : ProductWith c.toKasparovCycle w.toKasparovCycle f.toKasparovCycle Tf)
    (hT₀ : ∀ e₁ e₂ e₃, T (Tv e₁ e₂) e₃ = Tf e₁ (Tw e₂ e₃))
    (hT : (∀ x x' η η', f.E.hilbert.inner (T x η) (T x' η') =
        b.E.hilbert.inner η (b.representation (v.E.hilbert.inner x x') η')) ∧
      Dense (Submodule.span 𝕜 (Set.range fun p : v.E.hilbert.V × b.E.hilbert.V => T p.1 p.2) :
        Set f.E.hilbert.V) ∧
      (∀ a x η, f.representation a (T x η) = T (v.representation a x) η) ∧
      (∀ x η, f.grading.val (T x η) = T (v.grading.val x) (b.grading.val η)) ∧
      (∀ g x η, f.E.act g (T x η) = T (v.E.act g x) (b.E.act g η)) ∧
      (∀ x, (T x).comp b.operator.val - f.operator.val.comp (T (v.grading.val x)) ∈
        b.E.hilbert.mixedCompactOperators f.E.hilbert)) :
    ∃ F' : f.toKasparovCycle.Operator, ∃ _hF' : ∀ a, Continuous fun g : G =>
        (f.E.translateMap g F'.val.val - F'.val.val) * f.representation a,
      star F'.val = F'.val ∧ PositiveAnticommutator f f.operator.val F'.val.val ∧
        ProductWith v.toKasparovCycle b.toKasparovCycle (f.toKasparovCycle.ofOperator F') T := by
  let I : SkandalisLinkingInput c d b v w f := ⟨Tv,Tw,Tf,T,hv,hw,hf,hT₀,hT.1,hT.2.1,hT.2.2.1,hT.2.2.2.1,
    hT.2.2.2.2.1,hT.2.2.2.2.2⟩
  exact I.choose_and_finish hc hd hb hvs hws hfs hcC hdC hbC hvC hwC hfC

end Bost.KK.Associativity
