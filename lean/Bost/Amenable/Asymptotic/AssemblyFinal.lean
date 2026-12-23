module

public import Bost.Amenable.Asymptotic.AssemblyComposite
public import Bost.Amenable.Asymptotic.ClassPrecomp
public import Bost.Amenable.Asymptotic.CompositionClasses
public import Bost.Amenable.Asymptotic.Lemma75Main
public import Bost.Amenable.Asymptotic.OddProductSource
public import Bost.Amenable.Asymptotic.EtaClass
public import Bost.Amenable.Asymptotic.OddKK
public import Bost.KK.Suspension

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace CategoryTheory
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

local instance finalCoefficientA : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance finalCoefficientB : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "MA" => selfHilbertModule (𝕜 := ℂ) (B := A.alg.carrier)

local instance finalSelfAlgebra : CStarAlgebra (MA).adjointable :=
  HilbertModule.complexAdjointable _

local instance finalCompacts {C : Obj.{u} ℂ G} (E : HilbertObj C) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem isIso_product_of_classes [A.alg.action.PreservesStar]
    (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A) (y : OddCycle A B)
    (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)
    (hnd : Dense (Submodule.span ℂ (range fun p : A.alg.carrier × y.target.module.hilbert.V =>
      (y.representation p.1).val p.2) : Set y.target.module.hilbert.V))
    (hQ : y.operator ∈ contElems (multiplierAction y.target.module))
    (Q : (MA).adjointable)
    (hQx : ∀ e, (show A.alg.carrier from Q.val (κ e)) = κ (x.operator.val e))
    (hQsa : star Q = Q) (hQsq : ∃ c, Q * Q - Q = selfLeftAdjointable c)
    (hQg : ∀ g, ∃ c, (selfEquivariantModule A.alg.action).translate g Q - Q =
      selfLeftAdjointable c)
    (hQc : Continuous fun g => (selfEquivariantModule A.alg.action).translate g Q)
    (u : QuasicentralUnit A.alg.action (selfLeftHom (C := A.alg.carrier)) {Q})
    (φ₀ β : AsymptoticMorphism (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1)
      A.alg.action)
    (hφ₀ : ∀ x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier, Tendsto (fun t =>
      selfLeftHom (C := A.alg.carrier) (φ₀.map t x) -
        cfc (extendZero cubeCoordinate (unitSymbol x))
          (selfLeftHom (C := A.alg.carrier) (u.unit t)) * Q) atTop (𝓝 0))
    (hβ : Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) β φ₀)
    (sβ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (suspensionAction A.alg.action 1))
    (hsβ : IsSuspensionOf β sβ)
    (E₀ : HilbertObj B)
    (α : AsymptoticMorphism (suspensionAction A.alg.action 1) E₀.compacts.alg.action)
    (hα : oddEta A B (Quotient.mk (oddHomotopySetoid A B) y) =
      Quotient.mk (moduleHomotopySetoid A.susp B) ⟨E₀, α⟩)
    (E₁ : HilbertObj B)
    (τ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E₁.compacts.alg.action)
    (hτ : ∀ d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
      DenseRange d → ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
        ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E₀.compacts.alg.action,
          (∀ z : StarExpr, Tendsto (fun t =>
            χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
            Quotient.mk (moduleHomotopySetoid
                (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B) ⟨E₀, χ⟩ =
              Quotient.mk (moduleHomotopySetoid
                (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B) ⟨E₁, τ⟩)
    (hproduct : ∀ (P M N : y.target.module.hilbert.adjointable),
      Lifts y.target y.representation x κ x.operator P →
      ProductData (multiplierAction y.target.module)
        (fun x => x.val ∈ y.target.module.hilbert.compactOperators) M N P y.operator →
      (∀ a, (M * y.representation a).val ∈ y.target.module.hilbert.compactOperators) →
      ∀ h : ScalarFredholm y.target
          (M * (2 * P - 1) + Complex.I • (N * (2 * y.operator - 1))),
        oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) A) x) ≫
            KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid A B) y)) =
          cls (weightCycle y.target _ h.adjoint).suspensionCycle)
    (hiso : IsIso (rhoTwo (Quotient.mk (moduleHomotopySetoid
      (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)
        ⟨E₁, τ.precomp (reflectValues (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
          (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action (continuous_reflectValues _)
          fun _ _ => rfl⟩))) :
    IsIso (oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) A) x) ≫
      KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid A B) y))) := by
  have : y.target.compacts.alg.action.StronglyContinuous := y.target.compacts.continuous
  have : y.target.compacts.alg.action.PreservesStar := y.target.compacts.admissible.1
  obtain ⟨ψ, hψ⟩ := y.exists_isEta
  have hψα : Quotient.mk (moduleHomotopySetoid A.susp B) ⟨y.target, ψ⟩ =
      Quotient.mk (moduleHomotopySetoid A.susp B) ⟨E₀, α⟩ := (oddEta_mk y ψ hψ).symm.trans hα
  obtain ⟨Φ, m, n, hΦ, hMN, hm, d, hd, r₁, hb₁, hmain⟩ := exists_evenEta_eq_of_composite y hnd hQ
    Q hQsa hQsq hQg hQc u φ₀ β hφ₀ hβ sβ hsβ ψ hψ
  obtain ⟨r₂, hb₂, hmk⟩ := exists_composite_mk_eq (A' := (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp)
    (A := A.susp) sβ ⟨y.target, ψ⟩ ⟨E₀, α⟩ hψα d hd
  obtain ⟨r₃, hb₃, hτ'⟩ := hτ d hd
  obtain ⟨r₄, hb₄, hcψ⟩ := exists_composite_cycle
    (A' := (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp) (A := A.susp) sβ ⟨y.target, ψ⟩ d hd
  obtain ⟨r₅, hb₅, hcα⟩ := exists_composite_cycle
    (A' := (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp) (A := A.susp) sβ ⟨E₀, α⟩ d hd
  obtain ⟨r, hr, hr'⟩ := ((hb₁.max hb₂).max (hb₃.max hb₄)).max hb₅
  have h1 (t) : r₁ t ≤ r t := (((le_max_left _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)).trans (hr' t)
  have h2 (t) : r₂ t ≤ r t := (((le_max_right _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)).trans (hr' t)
  have h3 (t) : r₃ t ≤ r t := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans (hr' t)
  have h4 (t) : r₄ t ≤ r t := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans (hr' t)
  have h5 (t) : r₅ t ≤ r t := (le_max_right _ _).trans (hr' t)
  obtain ⟨χ₁, hχ₁⟩ := hcψ r hr h4
  obtain ⟨χ₂, hχ₂⟩ := hcα r hr h5
  obtain ⟨hF, hc1⟩ := hmain r hr h1 χ₁ hχ₁
  have heta : evenEta (Obj.unit (G := G)) B
      (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle y.target _ hF)) =
      Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B) ⟨E₁, τ⟩ :=
    hc1.symm.trans ((hmk r hr h2 χ₁ χ₂ hχ₁ hχ₂).trans (hτ' r hr h3 χ₂ hχ₂))
  have hstar := evenEta_scalarCycle_star y.target _ hF E₁ τ heta
  have hL : Lifts y.target y.representation x κ x.operator (Φ Q) := fun e w => by
    change (Φ Q * y.representation (κ e)).val w = (y.representation (κ (x.operator.val e))).val w
    rw [hΦ]
    exact congrArg (fun c : A.alg.carrier => (y.representation c).val w) (hQx e)
  rw [hproduct (Φ Q) m n hL hMN hm hF,
    show cls (weightCycle y.target _ hF.adjoint).suspensionCycle = _ from
      (rhoTwo_evenEta_scalarCycle y.target _ hF.adjoint).symm]
  exact hstar ▸ hiso

theorem isIso_product_of_steps [A.alg.action.PreservesStar]
    (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A) (y : OddCycle A B)
    (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)
    (hnd : Dense (Submodule.span ℂ (range fun p : A.alg.carrier × y.target.module.hilbert.V =>
      (y.representation p.1).val p.2) : Set y.target.module.hilbert.V))
    (hQ : y.operator ∈ contElems (multiplierAction y.target.module))
    (Q : (MA).adjointable)
    (hQx : ∀ e, (show A.alg.carrier from Q.val (κ e)) = κ (x.operator.val e))
    (hQsa : star Q = Q) (hQsq : ∃ c, Q * Q - Q = selfLeftAdjointable c)
    (hQg : ∀ g, ∃ c, (selfEquivariantModule A.alg.action).translate g Q - Q =
      selfLeftAdjointable c)
    (hQc : Continuous fun g => (selfEquivariantModule A.alg.action).translate g Q)
    (u : QuasicentralUnit A.alg.action (selfLeftHom (C := A.alg.carrier)) {Q})
    (φ₀ β : AsymptoticMorphism (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1)
      A.alg.action)
    (hφ₀ : ∀ x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier, Tendsto (fun t =>
      selfLeftHom (C := A.alg.carrier) (φ₀.map t x) -
        cfc (extendZero cubeCoordinate (unitSymbol x))
          (selfLeftHom (C := A.alg.carrier) (u.unit t)) * Q) atTop (𝓝 0))
    (hβ : Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) β φ₀)
    (sβ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (suspensionAction A.alg.action 1))
    (hsβ : IsSuspensionOf β sβ)
    (E₀ : HilbertObj B)
    (α : AsymptoticMorphism (suspensionAction A.alg.action 1) E₀.compacts.alg.action)
    (hα : oddEta A B (Quotient.mk (oddHomotopySetoid A B) y) =
      Quotient.mk (moduleHomotopySetoid A.susp B) ⟨E₀, α⟩)
    (τ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E₀.compacts.alg.action)
    (hτ : ∀ d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
      DenseRange d → ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
        ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
        ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
          (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E₀.compacts.alg.action,
          (∀ z : StarExpr, Tendsto (fun t =>
            χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
            Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) χ τ)
    (hproduct : ∀ (P M N : y.target.module.hilbert.adjointable),
      Lifts y.target y.representation x κ x.operator P →
      ProductData (multiplierAction y.target.module)
        (fun x => x.val ∈ y.target.module.hilbert.compactOperators) M N P y.operator →
      (∀ a, (M * y.representation a).val ∈ y.target.module.hilbert.compactOperators) →
      ∀ h : ScalarFredholm y.target
          (M * (2 * P - 1) + Complex.I • (N * (2 * y.operator - 1))),
        oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) A) x) ≫
            KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid A B) y)) =
          cls (weightCycle y.target _ h.adjoint).suspensionCycle)
    (hiso : IsIso (rhoTwo (Quotient.mk (moduleHomotopySetoid
      (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)
        ⟨E₀, τ.precomp (reflectValues (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
          (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp.alg.action (continuous_reflectValues _)
          fun _ _ => rfl⟩))) :
    IsIso (oddClass (Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) A) x) ≫
      KK.suspClasses (oddClass (Quotient.mk (oddHomotopySetoid A B) y))) :=
  isIso_product_of_classes x y κ hnd hQ Q hQx hQsa hQsq hQg hQc u φ₀ β hφ₀ hβ sβ hsβ E₀ α hα E₀ τ
    (fun d hd => by
      obtain ⟨r₀, hb, h⟩ := hτ d hd
      exact ⟨r₀, hb, fun r hr h' χ hχ => E₀.classes_eq_of_eqvGen
        (A := (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp) (h r hr h' χ hχ)⟩)
    hproduct hiso

end Bost.Asymptotic
