module

public import Bost.Criterion.Haar.CompactGreenJulgTensorInverse
public import Bost.Criterion.Haar.CompactGreenJulgTensorCompact
public import Bost.Criterion.Haar.CompactGreenJulgRegularFixed

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]

local notation "R" => UniversalReducedHaarCrossedProduct β μ
local instance greenForwardCStar : NonUnitalCStarAlgebra ↥R := universalReducedHaarCStarAlgebra β μ
local instance greenForwardFact : Fact (IsCStar ℂ ↥R) := ⟨cstar_isCStar_generic _⟩
local instance greenForwardBaseFact : Fact (IsCStar ℂ B) := ⟨cstar_isCStar_generic _⟩
local instance greenForwardRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local notation "τR" => IsometricAction.trivial (𝕜 := ℂ) (G := G) (A := ↥R)
local notation "C" => ContinuousKasparovCycle.toKasparovCycle (greenCanonicalCorrespondence (β := β) μ)
local notation "ρ" => faithfulCoefficientRepresentation B
local notation "ρn" => NonUnitalStarAlgHom.toNonUnitalAlgHom ρ
local notation "hρ" => NonUnitalStarAlgHom.norm_apply_le ρ
local notation "hstar" => map_star ρ
local notation "hiso" => NonUnitalStarAlgHom.norm_map ρ (faithfulCoefficientRepresentation_injective B)

variable (d : ContinuousKasparovCycle
  (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ℂ)
  (IsometricAction.trivial : IsometricAction ℂ PUnit.{1} ↥(UniversalReducedHaarCrossedProduct β μ)))

def greenInflatedCycle : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) τR :=
  d.pullbackGroup (1 : G →* PUnit.{1}) continuous_const

local notation "I" => ContinuousKasparovCycle.toKasparovCycle (greenInflatedCycle μ d)
local notation "M" => d.E.hilbert
local notation "N" => EquivariantHilbertModule.hilbert (KasparovCycle.E C)
local notation "W" => KasparovCycle.tensorHilbert C M
local notation "E" => KasparovCycle.tensorEquivariant C (KasparovCycle.E I)
local notation "T" => KasparovCycle.generalTensorCreation C M
local notation "amp" => KasparovCycle.tensorAmpHom C M
local notation "Γ" => KasparovCycle.tensorGrading C M d.grading d.grading_star d.grading_square

theorem greenInflatedCycle_action (g : G) (x : (M).V) : (I).E.act g x=x := by
  change d.E.act 1 x=x
  exact d.E.act_one x

theorem greenForwardGrading_eq : Γ = (amp) d.grading := by
  apply Subtype.ext
  apply (C).tensor_ext M
  intro x y
  rw [(C).tensorGrading_creation,(C).tensorAmpHom_creation]
  rfl

theorem greenForwardAmp_equivariant (S : (M).adjointable) (g : G) :
    (E).translate g ((amp) S)=(amp) S := by
  rw [(C).tensorAmp_translate (I)]
  apply congrArg (amp)
  apply Subtype.ext
  ext x
  change (I).E.act g (S.val ((I).E.act g⁻¹ x))=S.val x
  rw [greenInflatedCycle_action,greenInflatedCycle_action]

private theorem greenForwardAmp_compact {S : (M).adjointable} (h : S.val ∈ (M).compactOperators) :
    ((amp) S).val ∈ (W).compactOperators :=
  greenTensorAmp_compact (C) M d.countablyGenerated
    (greenReducedRepresentation_compact β μ ρn hρ hstar hiso) h

theorem greenForwardAmp_odd : Γ*((amp) d.operator)=-((amp) d.operator*Γ) := by
  rw [greenForwardGrading_eq,← map_mul,← map_mul,← map_neg,d.operator_odd]

theorem greenForwardAmp_commutator (a : ℂ) :
    ((amp) d.operator).val*((C).tensorRepresentation (I) a)-
      ((C).tensorRepresentation (I) a)*((amp) d.operator).val ∈ (W).compactOperators := by
  let S := d.operator*KK.Uniqueness.repAdj d.toKasparovCycle a-KK.Uniqueness.repAdj d.toKasparovCycle a*d.operator
  have h : S.val ∈ (M).compactOperators := d.compact_commutator a
  have he : ((amp) S).val=((amp) d.operator).val*((C).tensorRepresentation (I) a)-
      ((C).tensorRepresentation (I) a)*((amp) d.operator).val := by
    change ((amp) (d.operator*KK.Uniqueness.repAdj d.toKasparovCycle a-
        KK.Uniqueness.repAdj d.toKasparovCycle a*d.operator)).val = _
    rw [map_sub,map_mul,map_mul]
    rfl
  exact he ▸ greenForwardAmp_compact μ d h

theorem greenForwardAmp_square (a : ℂ) :
    (((amp) d.operator).val*((amp) d.operator).val-1)*((C).tensorRepresentation (I) a) ∈ (W).compactOperators := by
  let S := (d.operator*d.operator-1)*KK.Uniqueness.repAdj d.toKasparovCycle a
  have h : S.val ∈ (M).compactOperators := d.compact_square a
  have he : ((amp) S).val=(((amp) d.operator).val*((amp) d.operator).val-1)*((C).tensorRepresentation (I) a) := by
    change ((amp) ((d.operator*d.operator-1)*KK.Uniqueness.repAdj d.toKasparovCycle a)).val=_
    rw [map_mul,map_sub,map_mul,map_one]
    rfl
  exact he ▸ greenForwardAmp_compact μ d h

theorem greenForwardAmp_adjoint (a : ℂ) :
    (((amp) d.operator).val-(star ((amp) d.operator)).val)*((C).tensorRepresentation (I) a) ∈ (W).compactOperators := by
  let S := (d.operator-star d.operator)*KK.Uniqueness.repAdj d.toKasparovCycle a
  have h : S.val ∈ (M).compactOperators := d.compact_adjoint a
  have he : ((amp) S).val=(((amp) d.operator).val-(star ((amp) d.operator)).val)*((C).tensorRepresentation (I) a) := by
    change ((amp) ((d.operator-star d.operator)*KK.Uniqueness.repAdj d.toKasparovCycle a)).val=_
    rw [map_mul,map_sub,map_star]
    rfl
  exact he ▸ greenForwardAmp_compact μ d h

def greenForwardCycle : ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) β where
  toKasparovCycle :=
    { E := E
      countablyGenerated := (C).tensor_countablyGenerated M d.countablyGenerated
      grading := Γ
      grading_star := (C).tensorGrading_star M d.grading d.grading_star d.grading_square
      grading_square := (C).tensorGrading_square M d.grading d.grading_star d.grading_square
      grading_equivariant := (C).tensorGrading_equivariant (I)
      representation := (C).tensorRepresentation (I)
      representation_star := (C).tensorRepresentation_star (I)
      representation_bound := (C).tensorRepresentation_bound (I)
      representation_even := (C).tensorRepresentation_even (I)
      representation_equivariant := (C).tensorRepresentation_equivariant (I)
      operator := (amp) d.operator
      operator_odd := greenForwardAmp_odd μ d
      compact_commutator := greenForwardAmp_commutator μ d
      compact_square := greenForwardAmp_square μ d
      compact_adjoint := greenForwardAmp_adjoint μ d
      compact_equivariance g a := by
        have h := congrArg Subtype.val (greenForwardAmp_equivariant μ d d.operator g)
        change ((E).translateMap g ((amp) d.operator).val-((amp) d.operator).val)*_ ∈ (W).compactOperators
        rw [h,sub_self,zero_mul]
        exact (W).compactOperators.zero_mem }
  continuous_domain := (greenInflatedCycle μ d).continuous_domain
  continuous_codomain := (greenCanonicalCorrespondence (β := β) μ).continuous_codomain
  continuous_module := by
    let : (I).E.StronglyContinuous := (greenInflatedCycle μ d).continuous_module
    let : (C).E.StronglyContinuous := (greenCanonicalCorrespondence (β := β) μ).continuous_module
    exact inferInstanceAs (E).StronglyContinuous
  continuous_equivariance_defect a := by
    have h (g : G) : (E).translateMap g ((amp) d.operator).val=((amp) d.operator).val :=
      congrArg Subtype.val (greenForwardAmp_equivariant μ d d.operator g)
    change Continuous fun g => ((E).translateMap g ((amp) d.operator).val-((amp) d.operator).val)*_
    simp only [h,sub_self,zero_mul]
    exact continuous_const

theorem greenForwardCycle_fixed (g : G) :
    (greenForwardCycle μ d).E.translate g (greenForwardCycle μ d).operator=(greenForwardCycle μ d).operator :=
  greenForwardAmp_equivariant μ d d.operator g

theorem greenForwardCycle_star (hS : star d.operator=d.operator) :
    star (greenForwardCycle μ d).operator=(greenForwardCycle μ d).operator := by
  change star ((amp) d.operator)=(amp) d.operator
  rw [← map_star,hS]

theorem greenForwardProduct (hS : star d.operator=d.operator) :
    KasparovCycle.IsKasparovProduct (I) (C) (greenForwardCycle μ d).toKasparovCycle := by
  let Z := (greenForwardCycle μ d).toKasparovCycle
  refine ⟨hS,star_zero _,greenForwardCycle_star μ d hS,T,
    (C).generalTensorCreation_inner M,(C).generalTensorCreation_dense M,
    (C).tensorRepresentation_creation (I),(C).tensorGrading_creation M d.grading d.grading_star d.grading_square,
    (C).tensorEquivariant_creation (I).E,?_,Z.operator,(C).tensorAmp_creation M d.operator,?_⟩
  · intro x
    change ((T) x).comp (0 : (N).V →L[ℂ] (N).V)-Z.operator.val.comp ((T) ((I).grading.val x)) ∈ _
    rw [ContinuousLinearMap.comp_zero,zero_sub]
    apply ((N).mixedCompactOperators (W)).neg_mem
    exact (N).adjointable_postcomp_mixedCompact (W) Z.operator
      (greenTensorCreation_compact (C) M d.countablyGenerated
        (greenReducedRepresentation_compact β μ ρn hρ hstar hiso) ((I).grading.val x))
  · intro a
    refine ⟨0,Submodule.zero_mem _,?_⟩
    intro v
    rw [add_zero]
    exact greenCycle_positiveSquare (greenForwardCycle μ d) (greenForwardCycle_star μ d hS) a v

theorem greenForwardCycle_unital (hπ : d.representation 1=1) :
    (greenForwardCycle μ d).representation 1=1 := by
  change ((amp) (KK.Uniqueness.repAdj (I) 1)).val=1
  have hp : KK.Uniqueness.repAdj (I) 1=1 := Subtype.ext hπ
  rw [hp,map_one]
  rfl


local notation "Q" => greenFixedModule μ (E)
local notation "J" => greenContinuousEmbed (𝕜 := ℂ) (B := B) μ
local notation "F₀" => greenFixedVector μ (KasparovCycle.E C)
local notation "e₀" => greenRegularFixedEquiv (β := β) μ

local instance greenForwardActionContinuous : (E).StronglyContinuous :=
  (greenForwardCycle μ d).continuous_module

local instance greenForwardRegularActionContinuous : (C).E.StronglyContinuous :=
  (greenCanonicalCorrespondence (β := β) μ).continuous_module

def greenForwardFixedSource (p : (M).V × C(G,B)) : (Q).V :=
  greenFixedVector μ (E) ((T) p.1 (J p.2))

def greenForwardFixedTarget (p : (M).V × C(G,B)) : (M).V :=
  (M).right (greenFixedCrossedCoefficient (β := β) μ p.2) p.1

theorem greenForwardFixedSource_dense :
    Dense (Submodule.span ℂ (range (greenForwardFixedSource μ d)) : Set (Q).V) := by
  let F := (greenFixedSectionLinear μ (E)).codRestrict (greenFixedSpan μ (E))
    (greenFixedSection_mem μ (E))
  let Z := (Submodule.span ℂ (range (greenForwardFixedSource μ d))).topologicalClosure
  have hs : IsClosed (Z : Set (Q).V) := Submodule.isClosed_topologicalClosure _
  let T₀ := (T)
  have h₁ : Dense (Submodule.span ℂ (range fun p : (M).V × C(G,B) => T₀ p.1 (J p.2)) : Set (W).V) := by
    let S := (Submodule.span ℂ (range fun p : (M).V × C(G,B) => T₀ p.1 (J p.2))).topologicalClosure
    have hGen (x : (M).V) (y : (N).V) : T₀ x y ∈ S := by
      apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage (T₀ x).continuous)
        (greenContinuousEmbed_dense (𝕜 := ℂ) (B := B) μ y)
      rintro _ ⟨b,rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,b),rfl⟩)
    have hspan : Submodule.span ℂ (range fun p : (M).V × (N).V => T₀ p.1 p.2) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,y⟩,rfl⟩
      exact hGen x y
    exact dense_closure.mp ((C).generalTensorCreation_dense M).mono hspan
  have h₂ : (Submodule.span ℂ (range fun p : (M).V × C(G,B) => T₀ p.1 (J p.2))) ≤ Z.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,b⟩,rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,b),rfl⟩)
  have h₃ (x : (W).V) : F x ∈ Z :=
    closure_minimal h₂ (hs.preimage (greenFixedVector_continuous μ (E))) (h₁ x)
  apply dense_closure.mp
  exact (greenFixedVector_dense μ (E)).mono (by rintro _ ⟨x,rfl⟩; exact h₃ x)

theorem greenForwardFixedTarget_dense :
    Dense (Submodule.span ℂ (range (greenForwardFixedTarget μ d)) : Set (M).V) := by
  let S := (Submodule.span ℂ (range (greenForwardFixedTarget μ d))).topologicalClosure
  have hs (x : (M).V) (a : ↥R) : (M).right a x ∈ S := by
    apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage ((M).right.flip x).continuous)
      (greenFixedCrossedCoefficient_dense (β := β) μ a)
    rintro _ ⟨b,rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x,b),rfl⟩)
  obtain ⟨x,hx⟩ := d.countablyGenerated
  have hm : Submodule.span ℂ {p : (M).V | ∃ i a, (M).right a (x i)=p} ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,a,rfl⟩
    exact hs (x i) a
  exact dense_closure.mp (hx.mono hm)

private theorem greenForwardFixedPairingFormula (x y : (M).V) (b d' : C(G,B)) :
    greenFixedCoefficient β (E) ((T) x (J b)) ((T) y (J d')) =
      greenFixedCoefficient β (C).E (J b) ((C).representation ((M).inner x y) (J d')) := by
  apply ContinuousMap.ext
  intro g
  change (W).inner ((T) x (J b)) ((E).act g ((T) y (J d'))) =
    (N).inner (J b) ((C).E.act g ((C).representation ((M).inner x y) (J d')))
  rw [(C).tensorEquivariant_creation,greenInflatedCycle_action,(C).generalTensorCreation_inner]
  have he := congrArg Subtype.val
    (greenReducedRepresentation_equivariant β μ ρn hρ hstar hiso g ((M).inner x y))
  have h := DFunLike.congr_fun he ((C).E.act g (J d'))
  change (C).E.act g ((C).representation ((M).inner x y) ((C).E.act g⁻¹ ((C).E.act g (J d'))))=
    (C).representation ((M).inner x y) ((C).E.act g (J d')) at h
  rw [← (C).E.act_mul,inv_mul_cancel,(C).E.act_one] at h
  exact congrArg ((N).inner (J b)) h.symm

theorem greenForwardFixedPairing (p q : (M).V × C(G,B)) :
    (M).inner (greenForwardFixedTarget μ d p) (greenForwardFixedTarget μ d q) =
      (Q).inner (greenForwardFixedSource μ d p) (greenForwardFixedSource μ d q) := by
  rcases p with ⟨x,b⟩
  rcases q with ⟨y,d'⟩
  change (M).inner ((M).right (greenFixedCrossedCoefficient (β := β) μ b) x)
      ((M).right (greenFixedCrossedCoefficient (β := β) μ d') y) =
    (Q).inner (greenFixedVector μ (E) ((T) x (J b))) (greenFixedVector μ (E) ((T) y (J d')))
  rw [(M).inner_right_left,(M).inner_right,greenFixedVector_inner,greenForwardFixedPairingFormula]
  let a := (M).inner x y
  have hPair := greenFixedVector_inner μ (C).E (J b) ((C).representation a (J d'))
  have hIso := greenRegularFixedEquiv_inner (β := β) μ (F₀ (J b)) (F₀ ((C).representation a (J d')))
  have h₁ : e₀ (F₀ (J b)) = greenFixedCrossedCoefficient (β := β) μ b :=
    greenRegularFixedEquiv_apply (β := β) μ b
  have h₂ : e₀ (F₀ ((C).representation a (J d'))) =
      a * greenFixedCrossedCoefficient (β := β) μ d' :=
    (greenRegularFixedEquiv_left (β := β) μ a (J d')).trans
      (congrArg (a * ·) (greenRegularFixedEquiv_apply (β := β) μ d'))
  rw [h₁,h₂] at hIso
  exact hIso.trans hPair

def greenForwardFixedEquiv : (Q).V ≃ₗᵢ[ℂ] (M).V :=
  HilbertModule.equivalenceOfSpanningFamily (Q) M
    (greenForwardFixedSource μ d) (greenForwardFixedTarget μ d)
    (greenForwardFixedSource_dense μ d) (greenForwardFixedTarget_dense μ d) (greenForwardFixedPairing μ d)

theorem greenForwardFixedEquiv_apply (x : (M).V) (b : C(G,B)) :
    greenForwardFixedEquiv μ d (greenForwardFixedSource μ d (x,b))=greenForwardFixedTarget μ d (x,b) :=
  HilbertModule.equivalenceOfSpanningFamily_apply _ _ _ _ _ _ _ _

theorem greenForwardFixedEquiv_inner (x y : (Q).V) :
    (M).inner (greenForwardFixedEquiv μ d x) (greenForwardFixedEquiv μ d y)=(Q).inner x y :=
  HilbertModule.equivalenceOfSpanningFamily_inner _ _ _ _ _ _ _ x y

theorem greenForwardFixedEquiv_right (x : (Q).V) (a : ↥R) :
    greenForwardFixedEquiv μ d ((Q).right a x)=(M).right a (greenForwardFixedEquiv μ d x) :=
  HilbertModule.equivalenceOfSpanningFamily_right _ _ _ _ _ _ _ x a



theorem greenForwardOrbit_continuous :
    Continuous fun g : G => (greenForwardCycle μ d).E.translate g (greenForwardCycle μ d).operator :=
  continuous_const.congr (fun g => (greenForwardCycle_fixed μ d g).symm)

variable (hπ : d.representation 1=1)

def greenForwardFixedCycle :=
  greenFixedCycle μ (greenForwardCycle μ d) (greenForwardOrbit_continuous μ d)
    (greenForwardCycle_unital μ d hπ) (greenForwardCycle_fixed μ d)

local notation "P" => greenForwardFixedCycle μ d hπ

private theorem greenForwardFixed_ext {U V : (Q).V →L[ℂ] (M).V}
    (h : ∀ x b, U (greenForwardFixedSource μ d (x,b)) = V (greenForwardFixedSource μ d (x,b))) :
    U=V := by
  apply ContinuousLinearMap.ext_on (greenForwardFixedSource_dense μ d)
  rintro _ ⟨⟨x,b⟩,rfl⟩
  exact h x b

theorem greenForwardFixedEquiv_operator (z : (Q).V) :
    greenForwardFixedEquiv μ d ((P).operator.val z)=d.operator.val (greenForwardFixedEquiv μ d z) := by
  let e := (greenForwardFixedEquiv μ d).toLinearIsometry.toContinuousLinearMap
  have h : e.comp (P).operator.val = d.operator.val.comp e := by
    apply greenForwardFixed_ext μ d
    intro x b
    change e ((P).operator.val (greenFixedVector μ (E) ((T) x (J b)))) =
      d.operator.val (e (greenForwardFixedSource μ d (x,b)))
    have h₁ : (P).operator.val (greenFixedVector μ (E) ((T) x (J b))) =
        greenFixedVector μ (E) ((T) (d.operator.val x) (J b)) := by
      unfold greenForwardFixedCycle
      rw [greenFixedCycle_operator]
      change greenFixedVector μ (E) (((amp) d.operator).val ((T) x (J b)))=_
      rw [(C).tensorAmpHom_creation]
    rw [h₁]
    change greenForwardFixedEquiv μ d (greenForwardFixedSource μ d (d.operator.val x,b)) =
      d.operator.val (greenForwardFixedEquiv μ d (greenForwardFixedSource μ d (x,b)))
    rw [greenForwardFixedEquiv_apply,greenForwardFixedEquiv_apply]
    exact (((M).isAdjoint_star d.operator).rightLinear x
      (greenFixedCrossedCoefficient (β := β) μ b)).symm
  exact DFunLike.congr_fun h z

theorem greenForwardFixedEquiv_grading (z : (Q).V) :
    greenForwardFixedEquiv μ d ((P).grading.val z)=d.grading.val (greenForwardFixedEquiv μ d z) := by
  let e := (greenForwardFixedEquiv μ d).toLinearIsometry.toContinuousLinearMap
  have h : e.comp (P).grading.val = d.grading.val.comp e := by
    apply greenForwardFixed_ext μ d
    intro x b
    change e ((P).grading.val (greenFixedVector μ (E) ((T) x (J b)))) =
      d.grading.val (e (greenForwardFixedSource μ d (x,b)))
    have h₁ : (P).grading.val (greenFixedVector μ (E) ((T) x (J b))) =
        greenFixedVector μ (E) ((T) (d.grading.val x) (J b)) := by
      unfold greenForwardFixedCycle
      rw [greenFixedCycle_grading]
      change greenFixedVector μ (E) ((Γ).val ((T) x (J b)))=_
      rw [greenForwardGrading_eq,(C).tensorAmpHom_creation]
    rw [h₁]
    change greenForwardFixedEquiv μ d (greenForwardFixedSource μ d (d.grading.val x,b)) =
      d.grading.val (greenForwardFixedEquiv μ d (greenForwardFixedSource μ d (x,b)))
    rw [greenForwardFixedEquiv_apply,greenForwardFixedEquiv_apply]
    exact (((M).isAdjoint_star d.grading).rightLinear x
      (greenFixedCrossedCoefficient (β := β) μ b)).symm
  exact DFunLike.congr_fun h z

def greenForwardFixedCycleEquiv : KK.Group.CycleEquiv (P).toKasparovCycle d.toKasparovCycle where
  map := (greenForwardFixedEquiv μ d).toContinuousLinearEquiv
  right := greenForwardFixedEquiv_right μ d
  inner := greenForwardFixedEquiv_inner μ d
  action g x := by
    have hg : g=1 := Subsingleton.elim _ _
    subst g
    rw [(P).E.act_one,d.E.act_one]
  grading := greenForwardFixedEquiv_grading μ d hπ
  representation a x := by
    have h : d.representation a=a • 1 := by
      have e := map_smul d.representation a (1:ℂ)
      rw [smul_eq_mul,mul_one,hπ] at e
      exact e
    change greenForwardFixedEquiv μ d (a • x)=d.representation a (greenForwardFixedEquiv μ d x)
    rw [h]
    exact map_smul (greenForwardFixedEquiv μ d) a x
  operator := greenForwardFixedEquiv_operator μ d hπ


end Bost.Criterion.Haar
