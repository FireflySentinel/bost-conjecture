module

public import Bost.Amenable.HigsonKasparovDiracPathCompositeEnd
public import Bost.Amenable.HigsonKasparovDiracPathDual
public import Bost.Amenable.Asymptotic.FiberPathClass
public import Bost.Amenable.Asymptotic.ConstantPath

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

universe u v w

local notation "T" => Set.Ici (1 : ℝ)

local instance diracPathClassBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀] {F : I₀ → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [BaireSpace Γ]
  (D : AffineData H Γ) (hDl : ∀ x, Continuous fun p => D.linear p x)
  (hDc : Continuous D.cocycle) (μ : I → G →* Γ)
  (hμ : Continuous fun q : I × G => μ q.1 q.2)
  (hmotion : ∀ (p : Γ) i x, ∃ j y,
    hilbertAlgebraAction D p (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction D t p ((diracSections τ hc i x).2 t) -
      (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle) (hμl : ∀ s g, D.linear (μ s g) = A.linear g)
  (hμc : ∀ s g, D.cocycle (μ s g) = s.val • A.cocycle g)
  (A₀ : AffineData H G) (hlinear₀ : ∀ x, Continuous fun g => A₀.linear g x)
  (hcocycle₀ : Continuous A₀.cocycle) (hl₀ : ∀ g, A₀.linear g = A.linear g)
  (hc₀ : ∀ g, A₀.cocycle g = 0)

local instance diracPathClassCompacts {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

include hDl hDc hμ hmotion hμl hμc hl₀ hc₀ in
theorem exists_diracPathClass
    (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
      (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action)
    (hα : IsDiracMorphism A hlinear hcocycle τ hc hτ α)
    (α₀ : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A₀) 1)
      (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).compacts.alg.action)
    (hα₀ : IsDiracMorphism A₀ hlinear₀ hcocycle₀ τ hc hτ α₀)
    (sβ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1))
    (hsβ : IsSuspendedDualDirac A sβ)
    (sβ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A₀) 1))
    (hsβ₀ : IsSuspendedDualDirac A₀ sβ₀)
    (d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)) (hd : DenseRange d) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ (χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (dualUnit.{u,v} G).alg.action 1) 1)
          (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action)
        (χ₀ : AsymptoticMorphism (suspensionAction (suspensionAction
          (dualUnit.{u,v} G).alg.action 1) 1)
          (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).compacts.alg.action),
        (∀ z : StarExpr, Tendsto (fun t =>
          χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
        (∀ z : StarExpr, Tendsto (fun t =>
          χ₀.map t (z.eval d) - α₀.map (r t) (sβ₀.map t (z.eval d))) atTop (𝓝 0)) →
          Quotient.mk (moduleHomotopySetoid
              (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
              ⟨diracBottTarget.{u,v} A hlinear hcocycle, χ⟩ =
            Quotient.mk (moduleHomotopySetoid
              (dualUnit.{u,v} G).susp.susp (diracCoefficient.{u,v} G))
              ⟨diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀, χ₀⟩ := by
  have : (dualUnit.{u,v} G).alg.action.StronglyContinuous := (dualUnit.{u,v} G).continuous
  have : (homotopyAction A hlinear hcocycle).StronglyContinuous :=
    homotopyAction_stronglyContinuous A hlinear hcocycle
  have : (homotopyAction A hlinear hcocycle).PreservesStar :=
    homotopyAction_preservesStar A hlinear hcocycle
  have : (diracPathObj.{u,v} D hDl hDc μ hμ).compacts.alg.action.StronglyContinuous :=
    (diracPathObj.{u,v} D hDl hDc μ hμ).compacts.continuous
  have : (diracPathObj.{u,v} D hDl hDc μ hμ).compacts.alg.action.PreservesStar :=
    (diracPathObj.{u,v} D hDl hDc μ hμ).compacts.admissible.1
  obtain ⟨φ, w, hφ⟩ := exists_diracPathMorphism τ hc hτ D hDl hDc μ hμ hmotion A hlinear
    hcocycle hμl hμc
  obtain ⟨β, hβ⟩ := exists_suspendedDualDiracFamily A hlinear hcocycle
  have h1l (g : G) : D.linear (μ 1 g) = A.linear g := hμl 1 g
  have h1c (g : G) : D.cocycle (μ 1 g) = A.cocycle g := by
    rw [hμc, Set.Icc.coe_one, one_smul]
  have h0l (g : G) : D.linear (μ 0 g) = A₀.linear g := (hμl 0 g).trans (hl₀ g).symm
  have h0c (g : G) : D.cocycle (μ 0 g) = A₀.cocycle g := by
    rw [hμc, Set.Icc.coe_zero, zero_smul, hc₀]
  obtain ⟨r₁, b₁, h₁⟩ := exists_diracPathComposite_endpoint τ hc hτ D hDl hDc μ hμ hmotion A
    hlinear hcocycle hμl hμc β hβ φ w hφ 1 A hlinear hcocycle h1l h1c α hα sβ hsβ d hd
  obtain ⟨r₀, b₀, h₀⟩ := exists_diracPathComposite_endpoint τ hc hτ D hDl hDc μ hμ hmotion A
    hlinear hcocycle hμl hμc β hβ φ w hφ 0 A₀ hlinear₀ hcocycle₀ h0l h0c α₀ hα₀ sβ₀ hsβ₀ d hd
  have hcomp := exists_composition_bounded
    (A := Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)) (B := Susp 1 C(I, HilbertAlgebra H))
    (C := (diracPathObj.{u,v} D hDl hDc μ hμ).compacts.alg.carrier)
    (α := suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
    (β := suspensionAction (homotopyAction A hlinear hcocycle) 1)
    (γ := (diracPathObj.{u,v} D hDl hDc μ hμ).compacts.alg.action)
  obtain ⟨r₂, b₂, h₂⟩ := hcomp β φ d hd
  refine ⟨fun t => max (max (r₁ t) (r₀ t)) (r₂ t), (b₁.max b₀).max b₂,
    fun r hr hle χ χ₀ hχ hχ₀ => ?_⟩
  obtain ⟨χ', hχ'⟩ := h₂ r hr fun t => (le_max_right _ _).trans (hle t)
  have e₁ := h₁ r hr (fun t => (le_max_left _ _).trans ((le_max_left _ _).trans (hle t)))
    χ χ' hχ hχ'
  have e₀ := h₀ r hr (fun t => (le_max_right _ _).trans ((le_max_left _ _).trans (hle t)))
    χ₀ χ' hχ₀ hχ'
  have k₁ := (diracBottTarget.{u,v} A hlinear hcocycle).classes_eq_of_eqvGen
    (A := (dualUnit.{u,v} G).susp.susp) e₁
  have k₀ := (diracBottTarget.{u,v} A₀ hlinear₀ hcocycle₀).classes_eq_of_eqvGen
    (A := (dualUnit.{u,v} G).susp.susp) e₀
  have k := ModuleFiber.classes_eq_of_path (B := diracCoefficient.{u,v} G)
    (A := (dualUnit.{u,v} G).susp.susp) (P := diracPathObj.{u,v} D hDl hDc μ hμ)
    (diracPathFiber.{u,v} D hDl hDc μ hμ 0 A₀ hlinear₀ hcocycle₀ h0l h0c)
    (diracPathFiber.{u,v} D hDl hDc μ hμ 1 A hlinear hcocycle h1l h1c) χ'
  exact k₁.trans (k.symm.trans k₀.symm)

end Bost.Amenable.HigsonKasparov
