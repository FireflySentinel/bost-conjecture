module

public import Bost.KK.Graded.ProductHomotopy
public import Bost.KK.Graded.ProductUniqueness
public import Bost.Almost.GradedIdentityProduct

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.Graded Bost.Statement MeasureTheory MeasureTheory.Measure
open TopologicalSpace
open scoped unitInterval

namespace Bost.Almost

universe w

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
    [SeparableSpace A] [SeparableSpace B] [SeparableSpace C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
    [β.PreservesStar] [γ.PreservesStar]
    (μ : Measure G) [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]

local notation "κA" => CoefficientGrading.trivial α

local instance : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
local instance : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ ℂ C
local instance : Fact (IsCStar ℂ C(I,B)) :=
  ⟨Bost.KK.RealCStar.isCStar_continuousMap I Fact.out⟩
local instance : Fact (IsCStar ℂ C(I,C)) :=
  ⟨Bost.KK.RealCStar.isCStar_continuousMap I Fact.out⟩

def admissibleProduct (d : GradedKasparovCycle.{w,_,_,_} (κA) κB) (c : GradedKasparovCycle.{w,_,_,_} κB κC)
    (z : GradedKasparovCycle.{w,_,_,_} (κA) κC) : Prop :=
  (∃ T, GradedCycleProductWith κB d c z T) ∧ star z.operator = z.operator ∧
  Continuous fun g : G => z.E.translate g z.operator

include μ in
theorem gradedProduct_compare
    (d : GradedKasparovCycle.{w,_,_,_} (κA) κB) (c : GradedKasparovCycle.{w,_,_,_} κB κC)
    (hd : star d.operator=d.operator) (hc : star c.operator=c.operator)
    (z₀ z₁ : GradedKasparovCycle.{w,_,_,_} (κA) κC)
    (h₀ : admissibleProduct d c z₀) (h₁ : admissibleProduct d c z₁) :
    GradedClassRel z₀ z₁ := by
  let z : Bool → GradedKasparovCycle.{w,_,_,_} (κA) κC := fun i => if i then z₁ else z₀
  have h (i : Bool) : admissibleProduct d c (z i) := by
    cases i
    · exact h₀
    · exact h₁
  choose T hT using fun i => (h i).1
  obtain ⟨e,he⟩ := d.gradedProducts_have_commonClass_general c hd μ false hc z T hT
    (fun i => (h i).2.1) (fun i => (h i).2.2)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (he false)) (he true)


include μ in
theorem gradedProduct_right_class (d : GradedKasparovCycle.{w,_,_,_} (κA) κB)
    (hd : star d.operator=d.operator)
    {c₀ c₁ : GradedKasparovCycle.{w,_,_,_} κB κC} (h : GradedClassRel c₀ c₁) :
    ∀ z₀ z₁, admissibleProduct d c₀.gradedSymmetricCycle z₀ →
      admissibleProduct d c₁.gradedSymmetricCycle z₁ → GradedClassRel z₀ z₁ := by
  induction h with
  | rel a b h =>
      intro z₀ z₁ hz₀ hz₁
      let p := h.some
      let q : GradedKasparovHomotopy a.gradedSymmetricCycle b.gradedSymmetricCycle :=
        ⟨p.pathCycle.gradedSymmetricCycle,GradedKasparovCycle.gradedSymmetricEvaluation p.start,
          GradedKasparovCycle.gradedSymmetricEvaluation p.finish⟩
      have ha := a.gradedSymmetricCycle_isSelfAdjoint
      have hb := b.gradedSymmetricCycle_isSelfAdjoint
      obtain ⟨r₀,r₁,hr₀,hr₁,hS₀,hS₁,hC₀,hC₁,hR⟩ :=
        exists_gradedProducts_homotopic_right μ d hd q ha hb
      have h₀ := gradedProduct_compare μ d a.gradedSymmetricCycle hd ha z₀ r₀ hz₀ ⟨hr₀,hS₀,hC₀⟩
      have h₁ := gradedProduct_compare μ d b.gradedSymmetricCycle hd hb r₁ z₁ ⟨hr₁,hS₁,hC₁⟩ hz₁
      exact Relation.EqvGen.trans _ _ _ h₀
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hR) h₁)
  | refl c =>
      exact gradedProduct_compare μ d c.gradedSymmetricCycle hd c.gradedSymmetricCycle_isSelfAdjoint
  | symm _ _ _ ih =>
      exact fun z₀ z₁ h₀ h₁ => Relation.EqvGen.symm _ _ (ih z₁ z₀ h₁ h₀)
  | trans a b c _ _ ih₀ ih₁ =>
      intro z₀ z₁ hz₀ hz₁
      obtain ⟨e,hS,hC,hT⟩ := b.gradedSymmetricCycle.exists_generalGradedProduct d μ
        b.gradedSymmetricCycle_isSelfAdjoint hd
      have he : admissibleProduct d b.gradedSymmetricCycle e := ⟨hT,hS,hC⟩
      exact Relation.EqvGen.trans _ _ _ (ih₀ z₀ e hz₀ he) (ih₁ e z₁ he hz₁)

include μ in
theorem gradedProduct_left_class (c : GradedKasparovCycle.{w,_,_,_} κB κC)
    (hc : star c.operator=c.operator)
    {d₀ d₁ : GradedKasparovCycle.{w,_,_,_} (κA) κB} (h : GradedClassRel d₀ d₁) :
    ∀ z₀ z₁, admissibleProduct d₀.gradedSymmetricCycle c z₀ →
      admissibleProduct d₁.gradedSymmetricCycle c z₁ → GradedClassRel z₀ z₁ := by
  induction h with
  | rel a b h =>
      intro z₀ z₁ hz₀ hz₁
      let p := h.some
      let q : GradedKasparovHomotopy a.gradedSymmetricCycle b.gradedSymmetricCycle :=
        ⟨p.pathCycle.gradedSymmetricCycle,GradedKasparovCycle.gradedSymmetricEvaluation p.start,
          GradedKasparovCycle.gradedSymmetricEvaluation p.finish⟩
      have ha := a.gradedSymmetricCycle_isSelfAdjoint
      have hb := b.gradedSymmetricCycle_isSelfAdjoint
      obtain ⟨r₀,r₁,hr₀,hr₁,hS₀,hS₁,hC₀,hC₁,hR⟩ :=
        exists_gradedProducts_homotopic_left μ q ha hb c hc
      have h₀ := gradedProduct_compare μ a.gradedSymmetricCycle c ha hc z₀ r₀ hz₀ ⟨hr₀,hS₀,hC₀⟩
      have h₁ := gradedProduct_compare μ b.gradedSymmetricCycle c hb hc r₁ z₁ ⟨hr₁,hS₁,hC₁⟩ hz₁
      exact Relation.EqvGen.trans _ _ _ h₀
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hR) h₁)
  | refl d =>
      exact gradedProduct_compare μ d.gradedSymmetricCycle c d.gradedSymmetricCycle_isSelfAdjoint hc
  | symm _ _ _ ih =>
      exact fun z₀ z₁ h₀ h₁ => Relation.EqvGen.symm _ _ (ih z₁ z₀ h₁ h₀)
  | trans a b d _ _ ih₀ ih₁ =>
      intro z₀ z₁ hz₀ hz₁
      obtain ⟨e,hS,hC,hT⟩ := c.exists_generalGradedProduct b.gradedSymmetricCycle μ
        hc b.gradedSymmetricCycle_isSelfAdjoint
      have he : admissibleProduct b.gradedSymmetricCycle c e := ⟨hT,hS,hC⟩
      exact Relation.EqvGen.trans _ _ _ (ih₀ z₀ e hz₀ he) (ih₁ e z₁ he hz₁)


include μ in
theorem gradedProduct_zero_of_identity_null
    (d : GradedKasparovCycle.{w,_,_,_} (κA) κB) (c : GradedKasparovCycle.{w,_,_,_} κB κC)
    (hd : star d.operator=d.operator) (hc : star c.operator=c.operator)
    (hD : Continuous fun g : G => d.E.translate g d.operator)
    {z : GradedKasparovCycle.{w,_,_,_} (κA) κC} (hZ : admissibleProduct d c z)
    {i j : GradedKasparovCycle.{w,_,_,_} κB κB} (hI : GradedHomomorphismIdentity κB i)
    (hJ : Subsingleton j.E.hilbert.V) (hIJ : GradedClassRel i j) :
    ∃ z₀ : GradedKasparovCycle.{w,_,_,_} (κA) κC, Subsingleton z₀.E.hilbert.V ∧ GradedClassRel z z₀ := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hi0 : i.operator = 0 := Subtype.ext (ContinuousLinearMap.ext hI.operator)
  have hiS : star i.operator = i.operator := by rw [hi0,star_zero]
  have hdi : admissibleProduct d i.gradedSymmetricCycle d := by
    rw [i.gradedSymmetricCycle_eq hiS]
    exact ⟨⟨hI.rightCreation d,hI.rightProduct d hd⟩,hd,hD⟩
  obtain ⟨d₀,hd₀S,hd₀C,T₀,hT₀⟩ := j.gradedSymmetricCycle.exists_generalGradedProduct d μ
    j.gradedSymmetricCycle_isSelfAdjoint hd
  have hd₀ : admissibleProduct d j.gradedSymmetricCycle d₀ := ⟨⟨T₀,hT₀⟩,hd₀S,hd₀C⟩
  have hzero := gradedProduct_subsingleton hT₀ (Or.inr hJ)
  have hD₀ : GradedClassRel d d₀ := gradedProduct_right_class μ d hd hIJ d d₀ hdi hd₀
  obtain ⟨z₀,hS₀,hC₀,T₁,hT₁⟩ := c.exists_generalGradedProduct d₀.gradedSymmetricCycle μ
    hc d₀.gradedSymmetricCycle_isSelfAdjoint
  have hZ' : admissibleProduct d.gradedSymmetricCycle c z := by
    rw [d.gradedSymmetricCycle_eq hd]
    exact hZ
  exact ⟨z₀,gradedProduct_subsingleton hT₁ (Or.inl hzero),
    gradedProduct_left_class μ c hc hD₀ z z₀ hZ' ⟨⟨T₁,hT₁⟩,hS₀,hC₀⟩⟩

end Bost.Almost
