module

public import Bost.Amenable.HigsonKasparovVacuumHomotopy

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

theorem eqvGen_of_two_homotopies {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [CStarRing B]
    {α : Bost.IsometricAction ℂ G A} {β : Bost.IsometricAction ℂ G B}
    {φ ψ χ τ : AsymptoticMorphism α β}
    (h₁ : Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) φ ψ)
    (h₂ : Nonempty (Bost.Asymptotic.Homotopy ψ χ))
    (h₃ : Nonempty (Bost.Asymptotic.Homotopy τ χ)) :
    Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) φ τ :=
  .trans _ _ _ h₁ (.trans _ _ _ (.rel _ _ h₂) (.symm _ _ (.rel _ _ h₃)))

end Bost.Asymptotic

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic Bost.Criterion.Universal
  ContinuousField FockSpace OAI.Pureness

universe u v

local instance vacuumMainOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance vacuumMainDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance vacuumMainCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local notation "T" => Set.Ici (1 : ℝ)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)

local notation "Ed" => diracBottTarget A hlinear hcocycle

local instance vacuumMainAdjointable : CStarAlgebra (Ed).module.hilbert.adjointable :=
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  Bost.Analytic.HilbertModule.complexAdjointable _

local instance vacuumMainCoefficient :
    (Bost.IsometricAction.trivial :
      Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ)).PreservesStar :=
  ⟨fun _ _ => rfl⟩

local instance vacuumMainBounded :
    (Bost.IsometricAction.trivial :
      Bost.IsometricAction ℂ G (DiracBase.{u} →ᵇ ℂ)).PreservesStar :=
  ⟨fun _ _ => rfl⟩

def vacuumLift (h₀ : ∀ g, A.cocycle g = 0)
    (φ₀ : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ))) :
    AsymptoticMorphism
      (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
      (Ed).compacts.alg.action :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  φ₀.compHom (vacuumIdealHom A hlinear hcocycle)
    (fun g k => (action_vacuumIdealHom A hlinear hcocycle h₀ g k).symm)

variable [LocallyCompactSpace G]

theorem exists_scalarCentral :
    ∃ φ₀ : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ)),
      ∀ (f : C₀(openCube 1, ℂ)) (a : C₀(openCube 1, ULift.{u} ℂ)), Tendsto (fun t : T =>
        diracBoundedHom (φ₀.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (diracBoundedHom (ramp t)) * scalarSection a)
        atTop (𝓝 0) := by
  refine exists_centralAsymptoticMorphism
    (A := C₀(openCube 1, ULift.{u} ℂ))
    (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ))
    (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G (DiracBase.{u} →ᵇ ℂ))
    diracBoundedHom injective_diracBoundedHom exists_diracBoundedHom_mul (fun _ _ => rfl)
    scalarSection (fun _ => continuous_const) scalarSection_mul_sub
    (fun a b => ⟨0, by rw [map_zero, scalarSection_add, sub_self]⟩)
    (fun c a => ⟨0, by rw [map_zero, scalarSection_smul, sub_self]⟩)
    (fun a => ⟨0, by rw [map_zero, scalarSection_star, sub_self]⟩)
    (suspensionAction (dualUnit.{u,v} G).alg.action 1)
    (fun g a => ⟨0, ?_⟩) rampUnit
  have h : suspensionAction (dualUnit.{u,v} G).alg.action 1 g a = a :=
    ZeroAtInftyContinuousMap.ext fun _ => rfl
  rw [map_zero]
  exact (sub_eq_zero.mpr (congrArg scalarSection h.symm)).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem tendsto_scalarCentral_sub
    (φ₀ : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ)))
    (hφ₀ : ∀ (f : C₀(openCube 1, ℂ)) (a : C₀(openCube 1, ULift.{u} ℂ)), Tendsto (fun t : T =>
        diracBoundedHom (φ₀.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (diracBoundedHom (ramp t)) * scalarSection a)
        atTop (𝓝 0))
    (f : C₀(openCube 1, ℂ)) (a : C₀(openCube 1, ULift.{u} ℂ)) :
    Tendsto (fun t : T => φ₀.map t (scalarCoefficientSection f a) -
      transpositionSymbol t (one_le_time t) (scalarCoefficientSection f a)) atTop (𝓝 0) := by
  have hn (k : C₀(DiracBase.{u}, ℂ)) : ‖diracBoundedHom k‖ = ‖k‖ :=
    ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
  have h := (hφ₀ f a).add (tendsto_cfc_ramp_sub f a)
  rw [add_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_zero_iff_norm_tendsto_zero.mp h).congr fun t => ?_)
  rw [← hn, map_sub]
  congr 1
  exact sub_add_sub_cancel _ _ _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem isCentralMorphism_vacuumScalar (h₀ : ∀ g, A.cocycle g = 0)
    (v : QuasicentralUnit (Ed).compacts.alg.action (Ed).compactsInclusion
      (range (vacuumSectionOperator A hlinear hcocycle)))
    (φ₀ : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ)))
    (hφ₀ : ∀ (f : C₀(openCube 1, ℂ)) (a : C₀(openCube 1, ULift.{u} ℂ)), Tendsto (fun t : T =>
        diracBoundedHom (φ₀.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (diracBoundedHom (ramp t)) * scalarSection a)
        atTop (𝓝 0))
    (ψ : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (Ed).compacts.alg.action)
    (hψ : ∀ t x, ψ.map t x = vacuumIdealHom A hlinear hcocycle (φ₀.map t x))
    (f : C₀(openCube 1, ℂ)) (a : C₀(openCube 1, ULift.{u} ℂ)) :
    Tendsto (fun t : T =>
      (Ed).compactsInclusion (ψ.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f)
          ((Ed).compactsInclusion ((vacuumUnit A hlinear hcocycle h₀ v).unit t)) *
          vacuumSectionOperator A hlinear hcocycle a) atTop (𝓝 0) := by
  have h := ((continuous_vacuumMultiplier A hlinear hcocycle).tendsto 0).comp (hφ₀ f a)
  rw [map_zero] at h
  refine h.congr fun t => ?_
  refine (map_sub (vacuumMultiplier A hlinear hcocycle) _ _).trans ?_
  exact congrArg₂ (· - ·)
    (congrArg (Ed).compactsInclusion (hψ t (scalarCoefficientSection f a))).symm
    (cfc_vacuumUnitValue_mul A hlinear hcocycle (v.unit t) (v.positive t) t f a).symm

theorem eqvGen_of_vacuumCentral (h₀ : ∀ g, A.cocycle g = 0)
    (v w : QuasicentralUnit (Ed).compacts.alg.action (Ed).compactsInclusion
      (range (vacuumSectionOperator A hlinear hcocycle)))
    (φ ψ : AsymptoticMorphism
      (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
      (Ed).compacts.alg.action)
    (hφ : letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
      IsCentralMorphism (Ed).compactsInclusion v.unit
        (vacuumSectionOperator A hlinear hcocycle) φ)
    (hψ : letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
      IsCentralMorphism (Ed).compactsInclusion w.unit
        (vacuumSectionOperator A hlinear hcocycle) ψ) :
    Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) φ ψ := by
  let _ := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  refine IsCentralMorphism.eqvGen_of_units
    (αA := suspensionAction (dualUnit.{u,v} G).alg.action 1)
    (multiplierAction (Ed).module) (Ed).compactsInclusion_injective
    (Ed).exists_compactsInclusion_mul (Ed).compactsInclusion_equivariant
    (fun a => ?_) (vacuumSection_hom_mod A hlinear hcocycle)
    (fun a b => ⟨0, (map_zero (Ed).compactsInclusion).trans
      (sub_eq_zero.mpr (vacuumSection_add A hlinear hcocycle a b)).symm⟩)
    (fun c a => ⟨0, (map_zero (Ed).compactsInclusion).trans
      (sub_eq_zero.mpr (vacuumSection_smul A hlinear hcocycle c a)).symm⟩)
    (fun a => ⟨0, (map_zero (Ed).compactsInclusion).trans
      (sub_eq_zero.mpr (vacuumSection_star A hlinear hcocycle a)).symm⟩)
    (fun g a => ⟨0, ?_⟩) v w hφ hψ
  · have e : (fun g => multiplierAction (Ed).module g
        (vacuumSectionOperator A hlinear hcocycle a)) =
        fun _ => vacuumSectionOperator A hlinear hcocycle a :=
      funext fun g => multiplierAction_vacuumMultiplier A hlinear hcocycle h₀ g _
    rw [e]
    exact continuous_const
  · have h : suspensionAction (dualUnit.{u,v} G).alg.action 1 g a = a :=
      ZeroAtInftyContinuousMap.ext fun _ => rfl
    have h' : multiplierAction (Ed).module g (vacuumSectionOperator A hlinear hcocycle a) =
        vacuumSectionOperator A hlinear hcocycle a :=
      multiplierAction_vacuumMultiplier A hlinear hcocycle h₀ g _
    exact (map_zero (Ed).compactsInclusion).trans
      (sub_eq_zero.mpr (h'.trans (congrArg (vacuumSectionOperator A hlinear hcocycle) h.symm))).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem nonempty_homotopy_vacuumScalar (h₀ : ∀ g, A.cocycle g = 0)
    (φ₀ : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (Bost.IsometricAction.trivial : Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ)))
    (hφ₀ : ∀ (f : C₀(openCube 1, ℂ)) (a : C₀(openCube 1, ULift.{u} ℂ)), Tendsto (fun t : T =>
        diracBoundedHom (φ₀.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f) (diracBoundedHom (ramp t)) * scalarSection a)
        atTop (𝓝 0))
    (ψ : AsymptoticMorphism
        (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
        (Ed).compacts.alg.action)
    (hψ : ∀ t x, ψ.map t x = vacuumIdealHom A hlinear hcocycle (φ₀.map t x)) :
    Nonempty (Bost.Asymptotic.Homotopy ψ (vacuumReparam A hlinear hcocycle h₀)) := by
  let _ := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  refine AsymptoticEquivalent.nonempty_homotopy
    (asymptoticEquivalent_of_scalarSections _ _ fun f a => ?_)
  have h := ((continuous_vacuumIdealHom A hlinear hcocycle).tendsto 0).comp
    (tendsto_scalarCentral_sub φ₀ hφ₀ f a)
  rw [map_zero] at h
  refine h.congr fun t => ?_
  exact (map_sub (vacuumIdealHom A hlinear hcocycle) _ _).trans
    (congrArg₂ (· - ·) (hψ t (scalarCoefficientSection f a)).symm rfl)

end Bost.Amenable.HigsonKasparov
