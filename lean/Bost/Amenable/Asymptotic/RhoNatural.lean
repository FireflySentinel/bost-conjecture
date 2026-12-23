module

public import Bost.Amenable.Asymptotic.RhoTransport
public import Bost.Amenable.Asymptotic.EmbeddingClass
public import Bost.Amenable.Asymptotic.RhoIdentity
public import Bost.Amenable.Asymptotic.PlaneSymbol
public import Bost.Amenable.HigsonKasparovDiracComposite
public import Bost.Amenable.HigsonKasparovVacuumHomotopy

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap CategoryTheory
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.KK.Bott11 Bost.Asymptotic
  Bost.Criterion.Universal ContinuousField

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance rhoNaturalPlane : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance rhoNaturalCoefficient :
    Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
  ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩

def planeCoefficientHom : EquivHom (plane2.{u} G) (diracCoefficient.{u,v} G) where
  toHom := planeSymbolHom.{u}
  equivariant g a :=
    (congrArg planeSymbolHom.{u} (plane2_action G g a)).trans
      (diracCoefficient_trivial g _).symm

def planeCoefficientEquiv :
    (plane2.{u} G).alg.carrier ≃⋆ₐ[ℂ] (diracCoefficient.{u,v} G).alg.carrier :=
  StarAlgEquiv.ofBijective (planeCoefficientHom G).toHom
    ⟨injective_planeSymbolHom, surjective_planeSymbolHom⟩

def planeCoefficientInverse : EquivHom (diracCoefficient.{u,v} G) (plane2.{u} G) where
  toHom :=
    { toFun := fun b => (planeCoefficientEquiv G).symm b
      map_smul' := fun c b => map_smul (planeCoefficientEquiv G).symm c b
      map_zero' := map_zero (planeCoefficientEquiv G).symm
      map_add' := map_add (planeCoefficientEquiv G).symm
      map_mul' := map_mul (planeCoefficientEquiv G).symm
      map_star' := map_star (planeCoefficientEquiv G).symm }
  equivariant g b := by
    refine Eq.trans ?_ (plane2_action G g _).symm
    exact congrArg (planeCoefficientEquiv G).symm (diracCoefficient_trivial g b)

theorem planeCoefficientHom_comp_inverse :
    (planeCoefficientHom.{u,v} G).comp (planeCoefficientInverse G) = EquivHom.id _ :=
  EquivHom.ext fun a => (planeCoefficientEquiv G).symm_apply_apply a

theorem planeCoefficientInverse_comp_hom :
    (planeCoefficientInverse.{u,v} G).comp (planeCoefficientHom G) = EquivHom.id _ :=
  EquivHom.ext fun b => (planeCoefficientEquiv G).apply_symm_apply b

theorem isometry_planeCoefficientHom : Isometry (planeCoefficientHom.{u,v} G).toHom :=
  NonUnitalStarAlgHom.isometry _ injective_planeSymbolHom

theorem isometry_planeCoefficientInverse : Isometry (planeCoefficientInverse.{u,v} G).toHom :=
  NonUnitalStarAlgHom.isometry _ (planeCoefficientEquiv G).symm.injective

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem isIso_ofHom_suspendedPlane : IsIso (ofHom (suspendedHom (planeCoefficientHom.{u,v} G)
    (isometry_planeCoefficientHom G))) := by
  let f := suspendedHom (planeCoefficientHom.{u,v} G) (isometry_planeCoefficientHom G)
  let f' := suspendedHom (planeCoefficientInverse.{u,v} G) (isometry_planeCoefficientInverse G)
  have h₁ : f.comp f' = EquivHom.id _ := EquivHom.ext fun a =>
    ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y =>
      (planeCoefficientEquiv G).symm_apply_apply
        ((show C₀(openCube 1, C₀(openCube 1, (plane2.{u} G).alg.carrier)) from a) x y)
  have h₂ : f'.comp f = EquivHom.id _ := EquivHom.ext fun b =>
    ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y =>
      (planeCoefficientEquiv G).apply_symm_apply ((show C₀(openCube 1,
        C₀(openCube 1, (diracCoefficient.{u,v} G).alg.carrier)) from b) x y)
  refine ⟨ofHom f', ?_, ?_⟩
  · rw [← ofHom_comp, h₁, ofHom_id]
  · rw [← ofHom_comp, h₂, ofHom_id]

def coefficientMorphism : AsymptoticMorphism
    (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action
    (selfObj (diracCoefficient.{u,v} G)).compacts.alg.action :=
  letI := GAlgebra.toNonUnitalCStarAlgebra (selfObj (diracCoefficient.{u,v} G)).compacts.alg
  AsymptoticMorphism.ofFixedHom
    (A := (plane2.{u} G).alg.carrier) (B := (selfObj (diracCoefficient.{u,v} G)).compacts.alg.carrier)
    (α := (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action)
    (β := (selfObj (diracCoefficient.{u,v} G)).compacts.alg.action)
    ((selfCompactHom (diracCoefficient.{u,v} G)).toHom.comp (planeCoefficientHom G).toHom)
    (plane2_action G)
    (fun g _ => ((selfCompactHom (diracCoefficient.{u,v} G)).equivariant g _).symm.trans
      (congrArg (selfCompactHom (diracCoefficient.{u,v} G)).toHom
        (diracCoefficient_trivial g _)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem idCycle_compactsInclusion (a : (plane2.{u} G).alg.carrier) :
    (unitModule.{u} G).compactsInclusion (planeCompact G a) =
      (selfObj (plane2.{u} G)).compactsInclusion ((selfCompactHom (plane2.{u} G)).toHom a) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  let y : (plane2.{u} G).alg.carrier := x
  change (planeOp G (planeSymbolOf G a)).val y = a * y
  exact squareValue_ext G fun p => by
    rw [planeOp_apply, squareValue_mul]
    rfl

theorem rhoTwo_idCycle_comp :
    rhoTwo (B := plane2.{u} G) (Quotient.mk (moduleHomotopySetoid
        (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (plane2.{u} G)) (idCycle G)) ≫
        ofHom (suspendedHom (planeCoefficientHom.{u,v} G) (isometry_planeCoefficientHom G)) =
      rhoTwo (B := diracCoefficient.{u,v} G) (Quotient.mk (moduleHomotopySetoid
        (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (diracCoefficient.{u,v} G))
          ⟨selfObj (diracCoefficient.{u,v} G), coefficientMorphism G⟩) := by
  have hb : Function.Bijective (planeCoefficientHom.{u,v} G).toHom :=
    ⟨injective_planeSymbolHom, surjective_planeSymbolHom⟩
  refine rhoTwo_comp_suspendedHom (planeCoefficientHom.{u,v} G) (isometry_planeCoefficientHom G)
    (idCycle G) ⟨selfObj (diracCoefficient.{u,v} G), coefficientMorphism G⟩
    (selfTransport (planeCoefficientHom G) hb) fun _ a => ?_
  change (selfTransport (planeCoefficientHom.{u,v} G) hb).Intertwines
    ((unitModule.{u} G).compactsInclusion (planeCompact G a))
    ((selfObj (diracCoefficient.{u,v} G)).compactsInclusion
      ((selfCompactHom (diracCoefficient.{u,v} G)).toHom ((planeCoefficientHom G).toHom a)))
  rw [idCycle_compactsInclusion]
  exact selfTransport_intertwines (planeCoefficientHom G) hb a

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

def vacuumValue : C₀(DiracBase.{u}, ℂ) →L[ℂ] C₀(DiracBase.{u}, Fock H) :=
  LinearMap.mkContinuous
    { toFun := fun b => ⟨⟨fun y => b y • FockSpace.vacuum, b.continuous.smul continuous_const⟩, by
        have h := (zero_at_infty b).smul_const (FockSpace.vacuum (H := H))
        rwa [zero_smul] at h⟩
      map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => add_smul _ _ _
      map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => mul_smul _ _ _ }
    1 fun b => by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y => ?_
      change ‖b y • (FockSpace.vacuum (H := H))‖ ≤ ‖b‖
      rw [norm_smul, FockSpace.norm_vacuum, mul_one, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact b.toBCF.norm_coe_le_norm y

def vacuumCoordinateLinear : C₀(DiracBase.{u}, Fock H) →ₗ[ℂ] C₀(DiracBase.{u}, ℂ) where
  toFun ξ := ⟨⟨fun y => ⟪FockSpace.vacuum (H := H), ξ y⟫_ℂ,
      continuous_const.inner ξ.continuous⟩, by
    have h := ((innerSL ℂ (FockSpace.vacuum (H := H))).continuous.tendsto 0).comp
      (zero_at_infty ξ)
    rwa [map_zero] at h⟩
  map_add' ξ η := ZeroAtInftyContinuousMap.ext fun y =>
    inner_add_right (FockSpace.vacuum (H := H)) (ξ y) (η y)
  map_smul' c ξ := ZeroAtInftyContinuousMap.ext fun y =>
    inner_smul_right (FockSpace.vacuum (H := H)) (ξ y) c

omit [CompleteSpace H] [SeparableSpace H] in
theorem norm_vacuumCoordinateLinear_le (ξ : C₀(DiracBase.{u}, Fock H)) :
    ‖vacuumCoordinateLinear (H := H) ξ‖ ≤ 1 * ‖ξ‖ := by
  rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y => ?_
  change ‖⟪FockSpace.vacuum (H := H), ξ y⟫_ℂ‖ ≤ ‖ξ‖
  refine (norm_inner_le_norm _ _).trans ?_
  rw [FockSpace.norm_vacuum, one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact ξ.toBCF.norm_coe_le_norm y

def vacuumCoordinate : C₀(DiracBase.{u}, Fock H) →L[ℂ] C₀(DiracBase.{u}, ℂ) :=
  (vacuumCoordinateLinear (H := H)).mkContinuous 1 norm_vacuumCoordinateLinear_le

omit [CompleteSpace H] [SeparableSpace H] in
theorem vacuumValue_inner (b : C₀(DiracBase.{u}, ℂ)) (ξ : C₀(DiracBase.{u}, Fock H)) :
    (diracHilbert.{u} H).inner (vacuumValue (H := H) b) ξ =
      star b * vacuumCoordinate (H := H) ξ :=
  ZeroAtInftyContinuousMap.ext fun s => by
    change ⟪b s • FockSpace.vacuum, ξ s⟫_ℂ = star (b s) * ⟪FockSpace.vacuum, ξ s⟫_ℂ
    exact inner_smul_left _ _ _

omit [CompleteSpace H] [SeparableSpace H] in
theorem vacuumCoordinate_value (b : C₀(DiracBase.{u}, ℂ)) :
    vacuumCoordinate (H := H) (vacuumValue (H := H) b) = b :=
  ZeroAtInftyContinuousMap.ext fun s => by
    change ⟪FockSpace.vacuum (H := H), b s • FockSpace.vacuum⟫_ℂ = b s
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, FockSpace.norm_vacuum, RCLike.ofReal_one,
      one_pow, mul_one]

def vacuumEmbedding (h₀ : ∀ g, A.cocycle g = 0) :
    ModuleEmbedding (selfObj (diracCoefficient.{u,v} G)).module
      (diracBottTarget.{u,v} A hlinear hcocycle).module where
  map := vacuumValue (H := H)
  adjoint := vacuumCoordinate (H := H)
  adjoint_inner := vacuumValue_inner
  left_inverse := vacuumCoordinate_value
  equivariant g x := ZeroAtInftyContinuousMap.ext fun y => by
    let b : C₀(DiracBase.{u}, ℂ) := x
    change b y • FockSpace.vacuum = fockRep A (openTime y.down.1) g (b y • FockSpace.vacuum)
    rw [map_smul, fockRep_vacuum A h₀]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem asymptoticMorphism_eq_of_map {D E : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [StarRing D] [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E]
    {α : IsometricAction ℂ G D} {β : IsometricAction ℂ G E} {φ ψ : AsymptoticMorphism α β}
    (h : φ.map = ψ.map) : φ = ψ := by
  cases φ
  cases ψ
  congr

variable {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (ex : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((ex i x).2 t s)) (hex : IsBasicFamily ex)
  (equivariant : ∀ g i x, ∃ j y,
    hilbertAlgebraAction A g (diracSections ex hc i x).1 = (diracSections ex hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction A t g ((diracSections ex hc i x).2 t) -
      (diracSections ex hc j y).2 t‖) Deformation.zeroFilter (𝓝 0))

theorem rhoTwo_transposition (h₀ : ∀ g, A.cocycle g = 0) :
    rhoTwo (B := diracCoefficient.{u,v} G) (Quotient.mk (moduleHomotopySetoid
        (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (diracCoefficient.{u,v} G))
        ⟨diracBottTarget.{u,v} A hlinear hcocycle,
          (transposition A hlinear hcocycle ex hc hex equivariant h₀).precomp
            (reflectValues (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
            (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action
            (continuous_reflectValues _) fun _ _ => rfl⟩) =
      rhoTwo (B := plane2.{u} G) (Quotient.mk (moduleHomotopySetoid
        (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (plane2.{u} G)) (idCycle G)) ≫
        ofHom (suspendedHom (planeCoefficientHom.{u,v} G) (isometry_planeCoefficientHom G)) := by
  rw [rhoTwo_idCycle_comp]
  refine congrArg (rhoTwo (B := diracCoefficient.{u,v} G)) ?_
  rw [classes_eq_of_embedding (selfObj (diracCoefficient.{u,v} G))
    (diracBottTarget.{u,v} A hlinear hcocycle) (vacuumEmbedding G A hlinear hcocycle h₀)
    (coefficientMorphism G)]
  refine congrArg (fun φ => Quotient.mk (moduleHomotopySetoid
    (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (diracCoefficient.{u,v} G))
    ⟨diracBottTarget.{u,v} A hlinear hcocycle, φ⟩) ?_
  refine asymptoticMorphism_eq_of_map G (funext fun t => funext fun a => ?_)
  refine (diracBottTarget.{u,v} A hlinear hcocycle).compactsInclusion_injective ?_
  refine Subtype.ext (ContinuousLinearMap.ext fun ξ => ?_)
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  let z : C₀(DiracBase.{u}, Fock H) := ξ
  refine Eq.trans (congrArg (fun k => (show C₀(DiracBase.{u}, Fock H) from
    ((diracBottTarget.{u,v} A hlinear hcocycle).compactsInclusion k).val ξ) y)
    (transposition_map A hlinear hcocycle ex hc hex equivariant h₀ t
      (reflectValues (ULift.{u} ℂ) a))) ?_
  change planeSymbolHom a y • vacuumOp H (z y) =
    (planeSymbolHom a y * ⟪FockSpace.vacuum (H := H), z y⟫_ℂ) • FockSpace.vacuum
  rw [show vacuumOp H (z y) = ⟪FockSpace.vacuum (H := H), z y⟫_ℂ • FockSpace.vacuum from rfl,
    smul_smul]

theorem isIso_rhoTwo_transposition (h₀ : ∀ g, A.cocycle g = 0)
    (h : IsIso (rhoTwo (B := plane2.{u} G) (Quotient.mk (moduleHomotopySetoid
      (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (plane2.{u} G)) (idCycle G)))) :
    IsIso (rhoTwo (B := diracCoefficient.{u,v} G) (Quotient.mk (moduleHomotopySetoid
      (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (diracCoefficient.{u,v} G))
      ⟨diracBottTarget.{u,v} A hlinear hcocycle,
        (transposition A hlinear hcocycle ex hc hex equivariant h₀).precomp
          (reflectValues (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
          (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action
          (continuous_reflectValues _) fun _ _ => rfl⟩)) := by
  rw [rhoTwo_transposition]
  have := isIso_ofHom_suspendedPlane.{u,v} G
  exact IsIso.comp_isIso' h this

end Bost.Amenable.HigsonKasparov
