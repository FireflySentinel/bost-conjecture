module

public import Bost.Amenable.HigsonKasparovCompactField
public import Bost.Amenable.HigsonKasparovFieldExtension
public import Bost.Amenable.HigsonKasparovAffineLimit
public import Bost.Amenable.HigsonKasparovProperAlgebra
public import Bost.KK.SuspensionAlgebra

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open ContinuousField
open Deformation (Time zeroFilter)

namespace FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

instance fock_separable [SeparableSpace H] : SeparableSpace (Fock H) := by
  obtain ⟨s,hsc,hs⟩ := exists_countable_dense H
  have : Countable s := hsc.to_subtype
  let f : (Σ k : ℕ,Σ l : ℕ,(Fin k → s) × (Fin l → s)) → Fock H := fun p =>
    monomial (fun i => (p.2.2.1 i : H)) (fun i => (p.2.2.2 i : H))
  have h : {x : Fock H | ∃ (k l : ℕ) (u : Fin k → H) (v : Fin l → H),
      (∀ i,u i ∈ s) ∧ (∀ i,v i ∈ s) ∧ x=monomial u v} ⊆ range f := by
    rintro _ ⟨k,l,u,v,hu,hv,rfl⟩
    exact ⟨⟨k,l,fun i => ⟨u i,hu i⟩,fun i => ⟨v i,hv i⟩⟩,rfl⟩
  have hd := dense_span_monomial_of (hs.mono (Submodule.subset_span (R:=ℝ)))
  have hr : IsSeparable (range f) := (countable_range f).isSeparable
  have hsep := (hr.span (R:=ℂ)).closure
  exact isSeparable_univ_iff.mp (hsep.mono fun x _ => closure_mono (Submodule.span_mono h) (hd x))

end FockSpace

section Representation

open FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : Type*} [Group G] (A : AffineData H G)

def fockOperator (t : Time) (g : G) : Fock H ≃ₗᵢ[ℂ] Fock H :=
  affineAction (A.linear g) ((Real.sqrt t)⁻¹ • A.cocycle g)

theorem affineAction_one (ξ : Fock H) : affineAction (1 : H ≃ₗᵢ[ℝ] H) 0 ξ=ξ := by
  change translation 0 (secondQuantization (LinearIsometry.id : H →ₗᵢ[ℝ] H) ξ)=ξ
  rw [secondQuantization_id]
  exact translationIsometry_zero ξ

def fockRep (t : Time) : G →* (Fock H ≃ₗᵢ[ℂ] Fock H) where
  toFun := fockOperator A t
  map_one' := LinearIsometryEquiv.ext fun ξ => by
    change affineAction (A.linear 1) ((Real.sqrt t)⁻¹ • A.cocycle 1) ξ=ξ
    rw [map_one,cocycle_one,smul_zero,affineAction_one]
  map_mul' g h := LinearIsometryEquiv.ext fun ξ => by
    change fockOperator A t (g*h) ξ=fockOperator A t g (fockOperator A t h ξ)
    rw [fockOperator,fockOperator,fockOperator,affineAction_mul,map_mul,A.cocycle_mul,smul_add,
      map_smul]
    rfl

theorem fockRep_apply (t : Time) (g : G) (ξ : Fock H) :
    fockRep A t g ξ=translation ((Real.sqrt t)⁻¹ • A.cocycle g)
      (secondQuantizationEquiv (A.linear g) ξ) := rfl

variable [TopologicalSpace G]

theorem continuous_secondQuantization_linear (hlinear : ∀ x,Continuous fun g => A.linear g x)
    (ξ : Fock H) : Continuous fun g => secondQuantizationEquiv (A.linear g) ξ := by
  refine continuous_isometry_of_dense
    (fun g => (secondQuantizationEquiv (A.linear g)).toLinearIsometry) dense_span_vector
    (fun x hx => ?_) ξ
  obtain ⟨⟨k,l,u,v⟩,rfl⟩ := hx
  change Continuous fun g => secondQuantizationEquiv (A.linear g) (monomial u v)
  simp only [secondQuantizationEquiv_monomial]
  exact (continuous_monomial k l).comp ((continuous_pi fun i => hlinear (u i)).prodMk
    (continuous_pi fun i => hlinear (v i)))

theorem continuous_fockRep (hlinear : ∀ x,Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) {X : Type*} [TopologicalSpace X] (t : X → Time) (g : X → G)
    (ht : Continuous t) (hg : Continuous g) (ξ : Fock H) :
    Continuous fun x => fockRep A (t x) (g x) ξ := by
  have h : Continuous fun p : H × Fock H => translation p.1 p.2 :=
    continuous_uncurry_of_norm (fun (b : H) (ξ : Fock H) => translation b ξ)
      (fun b => map_sub (translation b)) (fun b => (translation b).norm_map) continuous_translation
  have hb : Continuous fun x => (Real.sqrt (t x))⁻¹ • A.cocycle (g x) :=
    ((Real.continuous_sqrt.comp (continuous_subtype_val.comp ht)).inv₀ fun x =>
      Real.sqrt_ne_zero'.mpr (t x).property.1).smul (hcocycle.comp hg)
  have hS : Continuous fun x => secondQuantizationEquiv (A.linear (g x)) ξ :=
    (continuous_secondQuantization_linear A hlinear ξ).comp hg
  have hp := h.comp (hb.prodMk hS)
  exact hp.congr fun x => (fockRep_apply A (t x) (g x) ξ).symm

end Representation

section Extension

open FockSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : Type*} [Group G] (A : AffineData H G) [TopologicalSpace G]
  (hlinear : ∀ x,Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

abbrev CompactFiber (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  C₀(ℝ,compactOps (Fock H))

abbrev OperatorFiber (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  C₀(ℝ,Fock H →L[ℂ] Fock H)

theorem isometry_compactOps_subtype :
    Isometry (NonUnitalStarSubalgebraClass.subtype (compactOps (Fock H))) :=
  Isometry.of_dist_eq fun _ _ => rfl

def fiberInclusion (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    CompactFiber H →⋆ₙₐ[ℂ] OperatorFiber H :=
  c0Isometry (NonUnitalStarSubalgebraClass.subtype (compactOps (Fock H)))
    isometry_compactOps_subtype

theorem isometry_fiberInclusion : Isometry (fiberInclusion H) :=
  isometry_c0Isometry _ _

theorem mem_range_fiberInclusion (z : OperatorFiber H) (hz : ∀ s,IsCompactOperator (z s)) :
    z ∈ range (fiberInclusion H) :=
  mem_range_c0Isometry _ _ z fun s => ⟨⟨z s,hz s⟩,rfl⟩

def fiberAction (t : Time) : IsometricAction ℂ G (CompactFiber H) :=
  c0ConjAction (fockRep A t)

instance fiberAction_preservesStar (t : Time) : (fiberAction A t).PreservesStar :=
  c0ConjAction_preservesStar _

include hlinear hcocycle in
theorem continuous_fiberAction_path (g : G) (b : Time →ᵇ CompactFiber H) :
    Continuous fun t => fiberAction A t g (b t) := by
  have h : Continuous fun p : Time × CompactFiber H => c0Conj (fockRep A p.1 g) p.2 :=
    continuous_c0Conj (fun t => fockRep A t g) fun ξ =>
      continuous_fockRep A hlinear hcocycle id (fun _ => g) continuous_id continuous_const ξ
  have hp := h.comp (continuous_id.prodMk b.continuous)
  exact hp.congr fun t => (c0ConjAction_apply (fockRep A t) g (b t)).symm

include hlinear hcocycle in
theorem fiberAction_stronglyContinuous (t : Time) : (fiberAction A t).StronglyContinuous :=
  c0ConjAction_stronglyContinuous (fockRep A t) fun ξ =>
    continuous_fockRep A hlinear hcocycle (fun _ => t) id continuous_const continuous_id ξ

instance compactFiber_separable [SeparableSpace H] [CompleteSpace H] :
    SeparableSpace (CompactFiber H) := by
  have : SecondCountableTopology (compactOps (Fock H)) :=
    UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopology (CompactFiber H) := Bost.KK.Suspension.secondCountableTopology_c0
  infer_instance

variable {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {F : I → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (σ : ∀ i,F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s,IsCompactOperator ((σ i x).2 t s))

def diracSections (i : I) : F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (CompactFiber H) :=
  restrictSections (fiberInclusion H) isometry_fiberInclusion (σ i)
    fun x t => mem_range_fiberInclusion _ (hc i x t)

omit [IsDirectedOrder I] [Nonempty I] in
theorem isBasicFamily_diracSections (hσ : IsBasicFamily σ) : IsBasicFamily (diracSections σ hc) :=
  isBasicFamily_restrictSections (fiberInclusion H) isometry_fiberInclusion σ hσ
    fun i x t => mem_range_fiberInclusion _ (hc i x t)

variable (hσ : IsBasicFamily σ)

abbrev DiracExtension := Field (diracSections σ hc) (isBasicFamily_diracSections σ hc hσ)

def diracQuotient : DiracExtension σ hc hσ →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  evaluateZero (diracSections σ hc) (isBasicFamily_diracSections σ hc hσ)

theorem diracQuotient_surjective : Function.Surjective (diracQuotient σ hc hσ) :=
  evaluateZero_surjective _ _

variable (equivariant : ∀ g i x,∃ j y,
  hilbertAlgebraAction A g (diracSections σ hc i x).1=(diracSections σ hc j y).1 ∧
  Tendsto (fun t => ‖fiberAction A t g ((diracSections σ hc i x).2 t)-
    (diracSections σ hc j y).2 t‖) zeroFilter (𝓝 0))

omit [IsDirectedOrder I] [Nonempty I] in
include hσ equivariant in
theorem diracSections_equivariant (g : G) (i : I) (x : F i) :
    ∃ j y,sectionsAction (hilbertAlgebraAction A) (fiberAction A)
      (continuous_fiberAction_path A hlinear hcocycle) g (diracSections σ hc i x)-
        diracSections σ hc j y ∈ nullSections (HilbertAlgebra H) (CompactFiber H) :=
  exists_sectionsAction_basic (diracSections σ hc) (fiberAction A)
    (continuous_fiberAction_path A hlinear hcocycle) (hilbertAlgebraAction A)
    (isBasicFamily_diracSections σ hc hσ) equivariant g i x

def diracExtensionAction : IsometricAction ℂ G (DiracExtension σ hc hσ) :=
  fieldAction (diracSections σ hc) (isBasicFamily_diracSections σ hc hσ)
    (hilbertAlgebraAction A) (fiberAction A) (continuous_fiberAction_path A hlinear hcocycle)
    (diracSections_equivariant A hlinear hcocycle σ hc hσ equivariant)

theorem diracExtensionAction_preservesStar :
    (diracExtensionAction A hlinear hcocycle σ hc hσ equivariant).PreservesStar :=
  have : (hilbertAlgebraAction A).PreservesStar := hilbertAlgebraAction_preservesStar A
  fieldAction_preservesStar _ _ _ _ _ _

theorem diracQuotient_equivariant (g : G) (f : DiracExtension σ hc hσ) :
    diracQuotient σ hc hσ (diracExtensionAction A hlinear hcocycle σ hc hσ equivariant g f)=
      hilbertAlgebraAction A g (diracQuotient σ hc hσ f) := rfl

theorem diracExtension_separable [SeparableSpace H] [CompleteSpace H] :
    SeparableSpace (DiracExtension σ hc hσ) :=
  field_separable _ _

theorem diracExtensionAction_stronglyContinuous [SeparableSpace H] [CompleteSpace H]
    [IsTopologicalGroup G] [BaireSpace G] :
    (diracExtensionAction A hlinear hcocycle σ hc hσ equivariant).StronglyContinuous := by
  have : (hilbertAlgebraAction A).StronglyContinuous :=
    hilbertAlgebraAction_stronglyContinuous A hlinear hcocycle
  have : ∀ t,(fiberAction A t).StronglyContinuous :=
    fiberAction_stronglyContinuous A hlinear hcocycle
  exact fieldAction_stronglyContinuous _ _ _ _ _ _

end Extension

end Bost.Amenable.HigsonKasparov
