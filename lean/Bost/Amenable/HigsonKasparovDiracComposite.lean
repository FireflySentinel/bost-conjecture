module

public import Bost.Amenable.HigsonKasparovVacuumPath
public import Bost.Amenable.HigsonKasparovExtensionRepresentation
public import Bost.Amenable.HigsonKasparovDualDiracMorphism
public import Bost.Amenable.HigsonKasparovDualDiracProjection
public import Bost.Amenable.Asymptotic.SuspensionMorphism
public import Bost.Amenable.Asymptotic.Composition
public import Bost.Amenable.Asymptotic.EtaModule

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ZeroAtInfty

namespace Bost.Asymptotic

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : Bost.IsometricAction ℂ G A} {β : Bost.IsometricAction ℂ G B}

def AsymptoticMorphism.ofFixedHom (φ : A →⋆ₙₐ[ℂ] B) (hα : ∀ g a, α g a = a)
    (hβ : ∀ g a, β g (φ a) = φ a) : AsymptoticMorphism α β :=
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le φ a).trans_eq (one_mul _).symm
  { map := fun _ a => φ a
    bounded := fun a => ⟨‖φ a‖, fun _ => le_rfl⟩
    continuous_time := fun _ => continuous_const
    equicontinuous_orbit := by
      rintro ⟨g₀, a₀⟩
      refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
      have h : Tendsto (fun p : G × A => φ p.2) (𝓝 (g₀, a₀)) (𝓝 (φ a₀)) :=
        (hc.comp continuous_snd).tendsto _
      filter_upwards [Metric.tendsto_nhds.mp h ε hε] with p hp t
      rw [hβ, hβ, dist_comm]
      exact hp
    asymptotic_mul := fun a b => tendsto_const_nhds.congr fun _ => by rw [map_mul, sub_self]
    asymptotic_add := fun a b => tendsto_const_nhds.congr fun _ => by
      rw [map_add, add_sub_cancel_left, sub_self]
    asymptotic_smul := fun c a => tendsto_const_nhds.congr fun _ => by rw [map_smul, sub_self]
    asymptotic_star := fun a => tendsto_const_nhds.congr fun _ => by rw [map_star, sub_self]
    asymptotic_equivariant := fun g a => tendsto_const_nhds.congr fun _ => by
      rw [hα, hβ, sub_self] }

end Bost.Asymptotic

namespace Bost.Amenable.HigsonKasparov.ContinuousField

open Deformation (Time)

variable {A C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra C]
  {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {F : I → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)] (σ : ∀ i, F i →⋆ₙₐ[ℂ] Sections A C) (hσ : IsBasicFamily σ)
  {G : Type*} [Group G] (γ : Time → Bost.IsometricAction ℂ G C)
  (hγ : ∀ g (b : Time →ᵇ C), Continuous fun t => γ t g (b t))
  (α : Bost.IsometricAction ℂ G A)
  (equivariant : ∀ g i x, ∃ j y, sectionsAction α γ hγ g (σ i x) - σ j y ∈ nullSections A C)

theorem fieldAction_suspensionInclusion_fixed (g : G) (z : C₀(OpenTime, C))
    (h : kernelAction γ hγ g z = z) :
    fieldAction σ hσ α γ hγ equivariant g (suspensionInclusion σ hσ z) =
      suspensionInclusion σ hσ z :=
  (suspensionInclusion_equivariant σ hσ γ hγ α equivariant g z).trans
    (congrArg (suspensionInclusion σ hσ) h)

end Bost.Amenable.HigsonKasparov.ContinuousField

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic Bost.Criterion.Universal ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v

section Morphisms

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)

omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem fockRep_vacuum (h₀ : ∀ g, A.cocycle g = 0) (t : Time) (g : G) :
    fockRep A t g FockSpace.vacuum = FockSpace.vacuum := by
  rw [fockRep_apply, h₀, smul_zero]
  exact affineAction_vacuum (A.linear g)

omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] in
theorem kernelAction_vacuumPath (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    kernelAction (fiberAction A) (continuous_fiberAction_path A hlinear hcocycle) g
      (vacuumPath f) = vacuumPath f := by
  refine ZeroAtInftyContinuousMap.ext fun s => ?_
  refine (kernelAction_apply (fiberAction A)
    (continuous_fiberAction_path A hlinear hcocycle) g (vacuumPath f) s).trans ?_
  refine (c0ConjAction_apply (fockRep A (openTime s)) g (vacuumPath f s)).trans ?_
  refine ZeroAtInftyContinuousMap.ext fun x => ?_
  refine (c0Conj_apply (fockRep A (openTime s) g) (vacuumPath f s) x).trans ?_
  rw [vacuumPath_apply, compactConj_smul,
    compactConj_vacuumProjection _ (fockRep_vacuum A h₀ (openTime s) g)]

def diracBottTarget : HilbertObj (diracCoefficient.{u,v} G) where
  module := diracModule A hlinear hcocycle
  continuous := diracModule_stronglyContinuous A hlinear hcocycle
  separable := diracModule_separable A hlinear hcocycle

local instance diracCompositeAdjointable :
    CStarAlgebra (diracBottTarget A hlinear hcocycle).module.hilbert.adjointable :=
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  Bost.Analytic.HilbertModule.complexAdjointable _

def IsSuspendedDualDirac (β : AsymptoticMorphism
    (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
    (suspensionAction (hilbertAlgebraAction A) 1)) : Prop :=
  ∀ (f : Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)), ∀ ε > (0 : ℝ), ∀ᶠ t in atTop,
    ∀ x, ‖β.map t f x - dualDiracMorphism H t (pullHom (downSections (f x)))‖ < ε

variable {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] {F : I → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (σ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((σ i x).2 t s)) (hσ : IsBasicFamily σ)

def diracBottOperator (f : DiracExtension σ hc hσ) :
    (diracBottTarget A hlinear hcocycle).module.hilbert.adjointable :=
  extensionOperator σ hc hσ f

def IsDiracMorphism (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
    (diracBottTarget A hlinear hcocycle).compacts.alg.action) : Prop :=
  ∃ q : HilbertAlgebra H → DiracExtension σ hc hσ, (∀ a, diracQuotient σ hc hσ (q a) = a) ∧
    ∃ w : QuasicentralUnit (diracBottTarget A hlinear hcocycle).compacts.alg.action
        (diracBottTarget A hlinear hcocycle).compactsInclusion
        (range fun a => diracBottOperator A hlinear hcocycle σ hc hσ (q a)),
      ∀ (f : C₀(openCube 1, ℂ)) (a : HilbertAlgebra H), Tendsto (fun t =>
        (diracBottTarget A hlinear hcocycle).compactsInclusion
            (α.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f)
              ((diracBottTarget A hlinear hcocycle).compactsInclusion (w.unit t)) *
            diracBottOperator A hlinear hcocycle σ hc hσ (q a)) atTop (𝓝 0)

variable (equivariant : ∀ g i x, ∃ j y,
  hilbertAlgebraAction A g (diracSections σ hc i x).1 = (diracSections σ hc j y).1 ∧
  Tendsto (fun t => ‖fiberAction A t g ((diracSections σ hc i x).2 t) -
    (diracSections σ hc j y).2 t‖) zeroFilter (𝓝 0))

def transpositionElement : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)) →⋆ₙₐ[ℂ]
    DiracExtension σ hc hσ :=
  (suspensionInclusion (diracSections σ hc) (isBasicFamily_diracSections σ hc hσ)).comp
    vacuumPath

omit [CompleteSpace H] [SeparableSpace H] in
theorem diracQuotient_transpositionElement
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    diracQuotient σ hc hσ (transpositionElement σ hc hσ f) = 0 :=
  (evaluateZero_eq_zero_iff_mem_range _ _ _).mpr ⟨_, rfl⟩

variable [LocallyCompactSpace G]

include equivariant in
theorem extensionOperator_transposition_compact
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    (extensionOperator σ hc hσ (transpositionElement σ hc hσ f)).val ∈
      (diracBottTarget A hlinear hcocycle).module.hilbert.compactOperators :=
  (ProperExtension.mem_compactPart _ _).mp
    (extensionRepresentation_compact A hlinear hcocycle σ hc hσ equivariant _
      (diracQuotient_transpositionElement σ hc hσ f))

def transpositionHom : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)) →⋆ₙₐ[ℂ]
    (diracBottTarget A hlinear hcocycle).compacts.alg.carrier :=
  let R := (extensionRepresentation A hlinear hcocycle σ hc hσ equivariant).comp
    (transpositionElement σ hc hσ)
  let val (z : (diracModule A hlinear hcocycle).NormContinuousEndomorphismAlgebra) :=
    (diracModule A hlinear hcocycle).normContinuousEndomorphism z
  { toFun := fun f => (⟨extensionOperator σ hc hσ (transpositionElement σ hc hσ f),
      extensionOperator_transposition_compact A hlinear hcocycle σ hc hσ equivariant f⟩ :
        compact (diracBottTarget A hlinear hcocycle).module)
    map_zero' := (diracBottTarget A hlinear hcocycle).compactsInclusion_injective
      (congrArg val (map_zero R))
    map_add' := fun f g => (diracBottTarget A hlinear hcocycle).compactsInclusion_injective
      (congrArg val (map_add R f g))
    map_mul' := fun f g => (diracBottTarget A hlinear hcocycle).compactsInclusion_injective
      (congrArg val (map_mul R f g))
    map_smul' := fun c f => (diracBottTarget A hlinear hcocycle).compactsInclusion_injective
      (congrArg val (map_smul R c f))
    map_star' := fun f => (diracBottTarget A hlinear hcocycle).compactsInclusion_injective
      (congrArg val (map_star R f)) }

theorem compactsInclusion_transpositionHom
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    (diracBottTarget A hlinear hcocycle).compactsInclusion
        (transpositionHom A hlinear hcocycle σ hc hσ equivariant f) =
      extensionOperator σ hc hσ (transpositionElement σ hc hσ f) := rfl

omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem diracExtensionAction_transpositionElement (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    diracExtensionAction A hlinear hcocycle σ hc hσ equivariant g
      (transpositionElement σ hc hσ f) = transpositionElement σ hc hσ f :=
  fieldAction_suspensionInclusion_fixed (diracSections σ hc)
    (isBasicFamily_diracSections σ hc hσ) (fiberAction A)
    (continuous_fiberAction_path A hlinear hcocycle) (hilbertAlgebraAction A)
    (diracSections_equivariant A hlinear hcocycle σ hc hσ equivariant) g (vacuumPath f)
    (kernelAction_vacuumPath A hlinear hcocycle h₀ g f)

include equivariant in
omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem translate_transpositionElement (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    (diracModule A hlinear hcocycle).translate g
        (extensionOperator σ hc hσ (transpositionElement σ hc hσ f)) =
      extensionOperator σ hc hσ (transpositionElement σ hc hσ f) :=
  (translate_extensionOperator A hlinear hcocycle σ hc hσ equivariant g
    (transpositionElement σ hc hσ f)).trans (congrArg (extensionOperator σ hc hσ)
      (diracExtensionAction_transpositionElement A hlinear hcocycle σ hc hσ equivariant h₀ g f))

include equivariant in
theorem transpositionHom_fixed (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    (diracBottTarget A hlinear hcocycle).compacts.alg.action g
        (transpositionHom A hlinear hcocycle σ hc hσ equivariant f) =
      transpositionHom A hlinear hcocycle σ hc hσ equivariant f :=
  (diracBottTarget A hlinear hcocycle).compactsInclusion_injective
    (((diracBottTarget A hlinear hcocycle).compactsInclusion_equivariant g _).trans
      (translate_transpositionElement A hlinear hcocycle σ hc hσ equivariant h₀ g f))

def transposition (h₀ : ∀ g, A.cocycle g = 0) : AsymptoticMorphism
    (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
    (diracBottTarget A hlinear hcocycle).compacts.alg.action :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra
    (diracBottTarget A hlinear hcocycle).compacts.alg
  AsymptoticMorphism.ofFixedHom
    (A := C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)))
    (B := (diracBottTarget A hlinear hcocycle).compacts.alg.carrier)
    (α := suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
    (β := (diracBottTarget A hlinear hcocycle).compacts.alg.action)
    (transpositionHom A hlinear hcocycle σ hc hσ equivariant)
    (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (transpositionHom_fixed A hlinear hcocycle σ hc hσ equivariant h₀)

end Morphisms

end Bost.Amenable.HigsonKasparov
