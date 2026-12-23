module

public import Bost.Amenable.HigsonKasparovVacuumTransposition
public import Bost.LocallyCompact.HaarConvolution

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : Bost.IsometricAction ℂ G A} {β : Bost.IsometricAction ℂ G B}

local notation "T" => Set.Ici (1 : ℝ)

def AsymptoticMorphism.ofFixedFamily (φ : T → A →⋆ₙₐ[ℂ] B) (hc : ∀ a, Continuous fun t => φ t a)
    (hα : ∀ g a, α g a = a) (hβ : ∀ t g a, β g (φ t a) = φ t a) : AsymptoticMorphism α β where
  map t a := φ t a
  bounded a := ⟨‖a‖, fun t => NonUnitalStarAlgHom.norm_apply_le (φ t) a⟩
  continuous_time := hc
  equicontinuous_orbit := by
    rintro ⟨g₀, a₀⟩
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    have h : Tendsto (fun p : G × A => dist p.2 a₀) (𝓝 (g₀, a₀)) (𝓝 0) := by
      have h := (continuous_snd.dist continuous_const : Continuous fun p : G × A =>
        dist p.2 a₀).tendsto (g₀, a₀)
      rwa [dist_self] at h
    filter_upwards [h.eventually_lt_const hε] with p hp t
    rw [hβ, hβ, dist_comm, dist_eq_norm, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le (φ t) _).trans_lt (by rwa [← dist_eq_norm])
  asymptotic_mul a b := tendsto_const_nhds.congr fun t => by rw [map_mul, sub_self]
  asymptotic_add a b := tendsto_const_nhds.congr fun t => by
    rw [map_add, add_sub_cancel_left, sub_self]
  asymptotic_smul c a := tendsto_const_nhds.congr fun t => by rw [map_smul, sub_self]
  asymptotic_star a := tendsto_const_nhds.congr fun t => by rw [map_star, sub_self]
  asymptotic_equivariant g a := tendsto_const_nhds.congr fun t => by rw [hα, hβ, sub_self]

end Bost.Asymptotic

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic Bost.Criterion.Universal
  ContinuousField FockSpace OAI.Pureness

universe u v

local instance vacuumHomotopyOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance vacuumHomotopyDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance vacuumHomotopyCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local notation "T" => Set.Ici (1 : ℝ)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)

local notation "Ed" => diracBottTarget A hlinear hcocycle

local instance vacuumHomotopyAdjointable : CStarAlgebra (Ed).module.hilbert.adjointable :=
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  Bost.Analytic.HilbertModule.complexAdjointable _

local instance vacuumHomotopyCoefficient :
    (Bost.IsometricAction.trivial :
      Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ)).PreservesStar :=
  ⟨fun _ _ => rfl⟩

local instance vacuumHomotopyBounded :
    (Bost.IsometricAction.trivial :
      Bost.IsometricAction ℂ G (DiracBase.{u} →ᵇ ℂ)).PreservesStar :=
  ⟨fun _ _ => rfl⟩

def vacuumReparam (h₀ : ∀ g, A.cocycle g = 0) : AsymptoticMorphism
    (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
    (Ed).compacts.alg.action :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  AsymptoticMorphism.ofFixedFamily
    (A := C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) (B := (Ed).compacts.alg.carrier)
    (α := suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
    (β := (Ed).compacts.alg.action)
    (fun t => (vacuumIdealHom A hlinear hcocycle).comp (transpositionSymbol t (one_le_time t)))
    (fun f => (continuous_vacuumIdealHom A hlinear hcocycle).comp
      (continuous_transpositionSymbol (fun t : T => (t : ℝ)) one_le_time continuous_subtype_val f))
    (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (fun _ g _ => action_vacuumIdealHom A hlinear hcocycle h₀ g _)

theorem one_le_interpolate (t : T) (r : I) : (1 : ℝ) ≤ 1 + (r : ℝ) * ((t : ℝ) - 1) :=
  le_add_of_nonneg_right (mul_nonneg r.property.1 (sub_nonneg.mpr (one_le_time t)))

def vacuumPathFamily (t : T) : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)) →⋆ₙₐ[ℂ]
    C(I, (Ed).compacts.alg.carrier) :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  let φ (r : I) := (vacuumIdealHom A hlinear hcocycle).comp
    (transpositionSymbol.{u} (1 + (r : ℝ) * ((t : ℝ) - 1)) (one_le_interpolate t r))
  have hc (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) : Continuous fun r : I => φ r f :=
    (continuous_vacuumIdealHom A hlinear hcocycle).comp
      (continuous_transpositionSymbol _ (one_le_interpolate t)
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) f)
  { toFun := fun f => ⟨fun r => φ r f, hc f⟩
    map_zero' := ContinuousMap.ext fun r => map_zero (φ r)
    map_add' := fun f g => ContinuousMap.ext fun r => map_add (φ r) f g
    map_mul' := fun f g => ContinuousMap.ext fun r => map_mul (φ r) f g
    map_smul' := fun c f => ContinuousMap.ext fun r => map_smul (φ r) c f
    map_star' := fun f => ContinuousMap.ext fun r => map_star (φ r) f }

omit [IsTopologicalGroup G] in
theorem vacuumPathFamily_apply (t : T) (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)))
    (r : I) : vacuumPathFamily A hlinear hcocycle t f r =
      vacuumIdealHom A hlinear hcocycle
        (transpositionSymbol (1 + (r : ℝ) * ((t : ℝ) - 1)) (one_le_interpolate t r) f) := rfl

omit [IsTopologicalGroup G] in
theorem continuous_vacuumPathFamily (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    Continuous fun t : T => vacuumPathFamily A hlinear hcocycle t f := by
  have h : Continuous fun p : T × I => vacuumIdealHom A hlinear hcocycle
      (transpositionSymbol (1 + (p.2 : ℝ) * ((p.1 : ℝ) - 1)) (one_le_interpolate p.1 p.2) f) :=
    (continuous_vacuumIdealHom A hlinear hcocycle).comp
      (continuous_transpositionSymbol _ (fun p : T × I => one_le_interpolate p.1 p.2)
        (continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const))) f)
  exact ContinuousMap.continuous_of_continuous_uncurry _ h

def vacuumPathMorphism (h₀ : ∀ g, A.cocycle g = 0) : AsymptoticMorphism
    (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
    (sectionAction (J := I) (Ed).compacts.alg.action) :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  AsymptoticMorphism.ofFixedFamily
    (A := C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) (B := C(I, (Ed).compacts.alg.carrier))
    (α := suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
    (β := sectionAction (J := I) (Ed).compacts.alg.action)
    (vacuumPathFamily A hlinear hcocycle)
    (continuous_vacuumPathFamily A hlinear hcocycle)
    (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (fun _ g _ => ContinuousMap.ext fun _ =>
      action_vacuumIdealHom A hlinear hcocycle h₀ g _)

variable {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J] {F : J → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (ex : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((ex i x).2 t s)) (hσ : IsBasicFamily ex)
  (equivariant : ∀ g i x, ∃ j y,
    hilbertAlgebraAction A g (diracSections ex hc i x).1 = (diracSections ex hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction A t g ((diracSections ex hc i x).2 t) -
      (diracSections ex hc j y).2 t‖) Deformation.zeroFilter (𝓝 0))
  [LocallyCompactSpace G]

theorem transposition_map (h₀ : ∀ g, A.cocycle g = 0) (t : T)
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    (transposition A hlinear hcocycle ex hc hσ equivariant h₀).map t f =
      vacuumIdealHom A hlinear hcocycle (transpositionSymbol 1 le_rfl f) :=
  (Ed).compactsInclusion_injective
    (extensionOperator_transpositionElement A hlinear hcocycle ex hc hσ f)

include ex hc hσ equivariant in
theorem eqvGen_transposition_vacuumReparam (h₀ : ∀ g, A.cocycle g = 0) :
    Nonempty (Bost.Asymptotic.Homotopy (transposition A hlinear hcocycle ex hc hσ equivariant h₀)
      (vacuumReparam A hlinear hcocycle h₀)) := by
  let _ := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  refine ⟨{ path := vacuumPathMorphism A hlinear hcocycle h₀, start := fun t f => ?_,
            finish := fun t f => ?_ }⟩
  · have h : (1 : ℝ) + ((0 : I) : ℝ) * ((t : ℝ) - 1) = 1 := by
      rw [Set.Icc.coe_zero, zero_mul, add_zero]
    exact (vacuumPathFamily_apply A hlinear hcocycle t f 0).trans
      ((congrArg (vacuumIdealHom A hlinear hcocycle)
        (transpositionSymbol_congr h _ le_rfl f)).trans
          (transposition_map A hlinear hcocycle ex hc hσ equivariant h₀ t f).symm)
  · have h : (1 : ℝ) + ((1 : I) : ℝ) * ((t : ℝ) - 1) = t := by
      rw [Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact (vacuumPathFamily_apply A hlinear hcocycle t f 1).trans
      (congrArg (vacuumIdealHom A hlinear hcocycle)
        (transpositionSymbol_congr h _ (one_le_time t) f))

end Bost.Amenable.HigsonKasparov
