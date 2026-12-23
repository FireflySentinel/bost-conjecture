module

public import Bost.Amenable.HigsonKasparovDiracMorphismEta
public import Bost.Amenable.HigsonKasparovDiracPathBott
public import Bost.Amenable.Asymptotic.AssemblyDualSource
public import Bost.Amenable.Asymptotic.AssemblyFinal
public import Bost.Amenable.Asymptotic.SuspensionMorphism

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory Bost.Analytic Bost.KK Bost.Asymptotic
  Bost.Statement Bost.Criterion.Universal
open scoped CStarAlgebra ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open ContinuousField FockSpace ProperExtension
open Deformation (Time zeroFilter)

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)
  (hproper : IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2, z.2)))
  {Idx : Type*} [Preorder Idx] [IsDirectedOrder Idx] [Nonempty Idx] {F : Idx → Type w}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (fam : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((fam i x).2 t s)) (hbasic : IsBasicFamily fam)
  (hmotion : ∀ (g : G) i x, ∃ j y,
    hilbertAlgebraAction A g (diracSections fam hc i x).1 = (diracSections fam hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction A t g ((diracSections fam hc i x).2 t) -
      (diracSections fam hc j y).2 t‖) zeroFilter (𝓝 0))

include hmotion in
theorem exists_isDiracMorphism :
    ∃ α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
        (diracBottTarget A hlinear hcocycle).compacts.alg.action,
      IsDiracMorphism A hlinear hcocycle fam hc hbasic α := by
  have : BaireSpace G := inferInstance
  choose q hq using diracQuotient_surjective fam hc hbasic
  let μ : unitInterval → G →* G := fun _ => MonoidHom.id G
  have hμ : Continuous fun p : unitInterval × G => μ p.1 p.2 := continuous_snd
  obtain ⟨w⟩ := exists_diracBottUnit A hlinear hcocycle
    (range fun a => diracBottOperator A hlinear hcocycle fam hc hbasic (q a))
    (isSeparable_range_diracBottOperator fam hc hbasic A hlinear hcocycle q) (by
      rintro _ ⟨a,rfl⟩
      exact continuous_multiplierAction_diracBottOperator fam hc hbasic A hlinear hcocycle μ hμ
        hmotion 0 A hlinear hcocycle (fun _ => rfl) (fun _ => rfl) (q a))
  obtain ⟨α,hα⟩ := exists_diracBottMorphism fam hc hbasic A hlinear hcocycle μ hμ hmotion
    0 A hlinear hcocycle (fun _ => rfl) (fun _ => rfl) q hq w
  exact ⟨α,q,hq,w,hα⟩

include hproper hmotion in
theorem exists_diracCycle_and_morphism :
    ∃ y : OddCycle (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G),
      y.operator ∈ contElems (multiplierAction y.target.module) ∧
      Dense (Submodule.span ℂ (range fun p : HilbertAlgebra H × y.target.module.hilbert.V =>
        (y.representation p.1).val p.2) : Set y.target.module.hilbert.V) ∧
      ∃ α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
          (diracBottTarget A hlinear hcocycle).compacts.alg.action,
        IsDiracMorphism A hlinear hcocycle fam hc hbasic α ∧
        oddEta (hilbertAlgebraObject A hlinear hcocycle) (diracCoefficient.{u,v} G)
            (Quotient.mk (oddHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle)
              (diracCoefficient.{u,v} G)) y) =
          Quotient.mk (moduleHomotopySetoid (hilbertAlgebraObject A hlinear hcocycle).susp
              (diracCoefficient.{u,v} G))
            ⟨diracBottTarget A hlinear hcocycle, α⟩ := by
  obtain ⟨y,hQ,-,hnd,hη⟩ := exists_continuous_dirac_eta A hlinear hcocycle hproper fam hc hbasic
    hmotion
  obtain ⟨α,hα⟩ := exists_isDiracMorphism A hlinear hcocycle fam hc hbasic hmotion
  exact ⟨y,hQ,hnd,α,hα,hη α hα⟩

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "E₀" => diracBottTarget A hlinear hcocycle
local notation "x₀" => dualDiracOddCycle A hlinear hcocycle

local instance factTheorem85 : Fact (IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance theorem85CStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance theorem85Star : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

local instance theorem85Compacts : NonUnitalCStarAlgebra (E₀).compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra (E₀).compacts.alg

omit [CompleteSpace H] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] in
theorem selfIdentification_dualDirac :
    SelfIdentification x₀ (ContinuousLinearEquiv.refl ℂ (HilbertAlgebra H)) where
  inner _ _ := rfl
  right _ _ := rfl
  act _ _ := rfl
  unital _ _ := rfl

include hproper hmotion in
theorem exists_isIso_dualDirac_product
    (h : ∀ (y : OddCycle P (diracCoefficient.{u,v} G))
      (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
        (E₀).compacts.alg.action),
      IsDiracMorphism A hlinear hcocycle fam hc hbasic α →
      y.operator ∈ contElems (multiplierAction y.target.module) →
      Dense (Submodule.span ℂ (range fun p : HilbertAlgebra H × y.target.module.hilbert.V =>
        (y.representation p.1).val p.2) : Set y.target.module.hilbert.V) →
      ∀ sβ : AsymptoticMorphism (suspensionAction (suspensionAction
          (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1)
          (suspensionAction (hilbertAlgebraAction A) 1),
        IsSuspensionOf (dualDiracPrecomposed A hcocycle) sβ →
        ∃ τ : AsymptoticMorphism (suspensionAction (suspensionAction
            (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (E₀).compacts.alg.action,
          (∀ d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
            DenseRange d → ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
              ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
              ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
                (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (E₀).compacts.alg.action,
                (∀ z : StarExpr, Tendsto (fun t =>
                  χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
                  Relation.EqvGen (fun a b => Nonempty (Bost.Asymptotic.Homotopy a b)) χ τ) ∧
          (∀ (Q M' N : y.target.module.hilbert.adjointable),
            Lifts y.target y.representation x₀
              (ContinuousLinearEquiv.refl ℂ (HilbertAlgebra H)) (x₀).operator Q →
            ProductData (multiplierAction y.target.module)
              (fun z => z.val ∈ y.target.module.hilbert.compactOperators) M' N Q y.operator →
            (∀ a, (M' * y.representation a).val ∈ y.target.module.hilbert.compactOperators) →
            ∀ hF : ScalarFredholm y.target
                (M' * (2 * Q - 1) + Complex.I • (N * (2 * y.operator - 1))),
              oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) P) x₀) ≫
                  KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid P (diracCoefficient.{u,v} G)) y)) =
                cls (weightCycle y.target _ hF.adjoint).suspensionCycle) ∧
          IsIso (rhoTwo (Quotient.mk (moduleHomotopySetoid
            (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp (diracCoefficient.{u,v} G))
              ⟨E₀, τ.precomp (reflectValues (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
                (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action
                (continuous_reflectValues _) fun _ _ => rfl⟩))) :
    ∃ y : OddCycle P (diracCoefficient.{u,v} G),
      IsIso (oddClass (Quotient.mk (oddHomotopySetoid (dualUnit.{u,v} G) P) x₀) ≫
        KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid P (diracCoefficient.{u,v} G)) y))) := by
  obtain ⟨y,hQ,hnd,α,hα,hη⟩ := exists_diracCycle_and_morphism A hlinear hcocycle hproper fam hc
    hbasic hmotion
  obtain ⟨u,φ₀,hφ₀,hβ⟩ := exists_dualSource_units A hlinear hcocycle
  have : (hilbertAlgebraAction A).StronglyContinuous :=
    (hilbertAlgebraObject A hlinear hcocycle).continuous
  obtain ⟨sβ,hsβ⟩ := exists_suspensionMorphism (dualDiracPrecomposed.{u,v} A hcocycle)
  obtain ⟨τ,hτ,hproduct,hiso⟩ := h y α hα hQ hnd sβ hsβ
  exact ⟨y,isIso_product_of_steps x₀ y (ContinuousLinearEquiv.refl ℂ (HilbertAlgebra H)) hnd hQ
    (bottProjection (H:=H)) (fun _ => rfl) bottProjection_selfAdjoint
    (exists_bottProjection_square A hlinear hcocycle)
    (exists_translate_bottProjection A hlinear hcocycle)
    (continuous_translate_bottProjection A hlinear hcocycle) u φ₀
    (dualDiracPrecomposed A hcocycle) hφ₀ hβ sβ hsβ (E₀) α hη τ hτ hproduct hiso⟩

end Bost.Amenable.HigsonKasparov
