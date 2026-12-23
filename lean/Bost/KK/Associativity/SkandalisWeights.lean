module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.RealCalkin
public import Bost.KK.Associativity.SkandalisWeightCore
public import Bost.KK.Existence.RealFunctionalCalculus

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Existence Bost.KK.RealCStar Bost.Statement MeasureTheory MeasureTheory.Measure
  TopologicalSpace
open scoped CStarAlgebra

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {β : IsometricAction 𝕜 G B} [β.PreservesStar] (E : EquivariantHilbertModule β) [E.StronglyContinuous] [SeparableSpace E.hilbert.V]

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra

section Selection

local notation "M" => E.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "EC" => complexEquivariant E
local notation "Cplx" => complexifyAdjointableHom (M)

def CreationSupply {X₀ X₁ Z : Type*} [CStarAlgebra Z] (c : D → Z) (T₀ : X₀ → D) (T₁ : X₁ → D) : Prop :=
  ∀ (F V S : Set D), IsSeparable F → IsSeparable V → IsSeparable S →
    F.Nonempty → V.Nonempty → S.Nonempty →
    (∀ x ∈ F, Continuous fun g : G => E.translate g x) →
    (∀ x ∈ V, Continuous fun g : G => E.translate g x) →
    (∀ x ∈ S, Continuous fun g : G => E.translate g x) →
    (∀ x ∈ F, c x ∈ (creationRightIdeal (c ∘ T₀)).submodule ∧
      star (c x) ∈ (creationRightIdeal (c ∘ T₀)).submodule) →
    (∀ x ∈ F, c x ∈ (creationRightIdeal (c ∘ T₁)).normalizer) →
    (∀ x ∈ V, c x ∈ (creationRightIdeal (c ∘ T₀)).normalizer ∧ c x ∈ (creationRightIdeal (c ∘ T₁)).normalizer) →
    (∀ x ∈ S, ∀ y ∈ (creationRightIdeal (c ∘ T₀)).submodule, star (c x)*y=0) →
    ∃ m n : D, IsPos m ∧ IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g n) ∧
      (∀ g, (E.translate g m-m).val ∈ (M).compactOperators ∧ (E.translate g n-n).val ∈ (M).compactOperators) ∧
      (∀ x ∈ F, (m*x).val ∈ (M).compactOperators) ∧ (∀ x ∈ S, (n*x).val ∈ (M).compactOperators) ∧
      (∀ x ∈ V, (n*x-x*n).val ∈ (M).compactOperators)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [β.PreservesStar] [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem CreationSupply.weightSupply {X₀ X₁ Z : Type*} [CStarAlgebra Z] (c : D →⋆ₐ[ℝ] Z) (T₀ : X₀ → D) (T₁ : X₁ → D)
    (hc : ∀ x, c x=0 ↔ x.val ∈ (M).compactOperators) (h : CreationSupply E c T₀ T₁) :
    WeightSupply c E.realConjugation (creationRightIdeal (c ∘ T₀)) (creationRightIdeal (c ∘ T₁)) := by
  intro F V S hF hV hS hFn hVn hSn hFC hVC hSC hFJ hFNorm hVNorm hSAnn
  obtain ⟨m,n,hm,hn,hSum,hmC,hnC,hEq,hA,hB,hComm⟩ :=
    h F V S hF hV hS hFn hVn hSn hFC hVC hSC hFJ hFNorm hVNorm hSAnn
  exact ⟨m,n,hm,hn,hSum,hmC,hnC,fun g => ⟨(hc _).mpr (hEq g).1,(hc _).mpr (hEq g).2⟩,
    fun x hx => (hc _).mpr (hA x hx),fun x hx => (hc _).mpr (hB x hx),fun x hx => (hc _).mpr (hComm x hx)⟩

variable (N' : HilbertModule ℂ (Cx B))

local instance selectionTargetCStar : CStarAlgebra N'.adjointable := HilbertModule.complexAdjointable N'
local instance selectionTargetOrder : PartialOrder N'.adjointable := CStarAlgebra.spectralOrder _
local instance selectionTargetStarOrder : StarOrderedRing N'.adjointable := CStarAlgebra.spectralOrderedRing _
local instance selectionTargetQuotient : CStarAlgebra N'.compactClosedStarIdeal.Quotient :=
  OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra N'.compactClosedStarIdeal

attribute [local instance] canonicalDataTargetReal canonicalDataTargetAlgebra

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [β.PreservesStar] [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem CreationSupply.of_transport {X₀ X₁ : Type*} (h : complexHilbert (M)=N')
    (f : D →⋆ₐ[ℝ] (complexHilbert (M)).adjointable) (T₀ : X₀ → D) (T₁ : X₁ → D)
    (hs : CreationSupply E (fun x => N'.compactClosedStarIdeal.quotientStarHom (canonicalTransport E N' h f x)) T₀ T₁) :
    CreationSupply E (fun x => (complexHilbert (M)).compactClosedStarIdeal.quotientStarHom (f x)) T₀ T₁ := by
  subst h
  exact hs

omit [T2Space G] in
theorem creationSupply_equivariant {X₀ X₁ : Type*} (μ : Measure G) [IsHaarMeasure μ] (T₀ : X₀ → D) (T₁ : X₁ → D)
    (h₀ : ∀ g i, ∃ j, E.translate g (T₀ i)=T₀ j) (h₁ : ∀ g i, ∃ j, E.translate g (T₁ i)=T₁ j) :
    CreationSupply E (realSelectionQuotient E) T₀ T₁ := by
  intro F V S hF hV hS hFn hVn hSn hFC hVC hSC hFJ hFNorm hVNorm hSAnn
  exact exists_realTwoIdealWeights E μ _ _
    (creationRightIdeal_invariant_lift (EC) (canonicalToComplex E) (fun g => E.translate g)
      (canonicalComplexificationData E).complex_translate T₀ h₀)
    (creationRightIdeal_invariant_lift (EC) (canonicalToComplex E) (fun g => E.translate g)
      (canonicalComplexificationData E).complex_translate T₁ h₁)
    F V S hF hV hS hFn hVn hSn hFC hVC hSC hFJ hFNorm hVNorm hSAnn

omit [T2Space G] in
theorem creationSupply_complex {X₀ X₁ : Type*} (μ : Measure G) [IsHaarMeasure μ] (T₀ : X₀ → D) (T₁ : X₁ → D)
    (h₀ : ∀ g i, ∃ j, E.translate g (T₀ i)=T₀ j) (h₁ : ∀ g i, ∃ j, E.translate g (T₁ i)=T₁ j) :
    CreationSupply E (fun x => (complexHilbert (M)).compactClosedStarIdeal.quotientStarHom ((Cplx) x)) T₀ T₁ :=
  CreationSupply.of_transport E (EquivariantHilbertModule.hilbert (EC)) rfl (Cplx) T₀ T₁
    (creationSupply_equivariant E μ T₀ T₁ h₀ h₁)

end Selection

attribute [local instance] calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "M" => E.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "MC" => complexHilbert (M)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "Cplx" => complexifyAdjointableHom (M)
local notation "Re" => reComplexAdjointable (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

local notation "Q" => realCalkinHom E

omit [T2Space G] in
theorem realWeightSupply {X₀ X₁ : Type*} (μ : Measure G) [IsHaarMeasure μ] (T₀ : X₀ → D) (T₁ : X₁ → D)
    (h₀ : ∀ g i, ∃ j, E.translate g (T₀ i)=T₀ j) (h₁ : ∀ g i, ∃ j, E.translate g (T₁ i)=T₁ j) :
    WeightSupply (Q) E.realConjugation (creationRightIdeal ((Q) ∘ T₀)) (creationRightIdeal ((Q) ∘ T₁)) := by
  exact (creationSupply_complex E μ T₀ T₁ h₀ h₁).weightSupply E (Q) T₀ T₁ (realCalkin_eq_zero E)

variable {I₀ I₁ A : Type*} [TopologicalSpace I₀] [TopologicalSpace I₁] [TopologicalSpace A]
  [SeparableSpace I₀] [SeparableSpace I₁] [SeparableSpace A] [Nonempty I₀] [Nonempty I₁] [Nonempty A]

omit [T2Space G] in
theorem exists_skandalisWeights (μ : Measure G) [IsHaarMeasure μ]
    (T₀ : I₀ → D) (T₁ : I₁ → D) (p : A → D) (Y Z W : D)
    (hT₀C : Continuous T₀) (hT₁C : Continuous T₁) (hpC : Continuous p)
    (hT₀G : ∀ g i, ∃ j, E.translate g (T₀ i)=T₀ j)
    (hT₁G : ∀ g i, ∃ j, E.translate g (T₁ i)=T₁ j)
    (hT₀NC : ∀ i, Continuous fun g : G => E.translate g (T₀ i))
    (hT₁NC : ∀ i, Continuous fun g : G => E.translate g (T₁ i))
    (hpNC : ∀ a, Continuous fun g : G => E.translate g (p a))
    (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z) (hW : IsSelfAdjoint W)
    (hYc : Continuous fun g : G => E.translate g Y) (hZc : Continuous fun g : G => E.translate g Z)
    (V : Set D) (hVC : IsSeparable V) (hVN : ∀ x ∈ V, Continuous fun g : G => E.translate g x)
    (hYV : Y ∈ V) (hZV : Z ∈ V) (hpV : ∀ a, p a ∈ V) (h : SkandalisRelations (Q) T₀ T₁ Y Z W V) :
    ∃ m u : D, (IsPos m ∧ IsPos (1-m) ∧ IsPos u ∧ IsPos (1-u) ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g u) ∧
      (∀ g, (E.translate g m-m).val ∈ (M).compactOperators ∧ (E.translate g u-u).val ∈ (M).compactOperators)) ∧
      SkandalisPair (Q) T₀ T₁ p Y Z V m u := by
  obtain ⟨m,u,⟨hm,hm₁,hu,hu₁,hmC,huC,hEq⟩,hP⟩ := h.exists_pair E.realConjugation (realNegPart E)
    (realNegPart_continuous E Subtype.val continuous_subtype_val (fun x => x.property))
    (realCalkin_negPart E) (realNegPart_translate E) p
    hT₀C hT₁C hpC hT₀NC hT₁NC hpNC hY hZ hW hYc hZc hVC hVN hYV hZV hpV
    (realWeightSupply E μ T₁ T₀ hT₁G hT₀G) (realWeightSupply E μ T₀ T₁ hT₀G hT₁G)
  exact ⟨m,u,⟨hm,hm₁,hu,hu₁,hmC,huC,fun g => ⟨(realCalkin_eq_zero E _).mp (hEq g).1,
    (realCalkin_eq_zero E _).mp (hEq g).2⟩⟩,hP⟩

end Bost.KK.Associativity
