module

public import Bost.Amenable.Asymptotic.CompositeAlpha
public import Bost.Amenable.Asymptotic.AssemblyData
public import Bost.Amenable.Asymptotic.TransferRelation
public import Bost.Amenable.Asymptotic.AssemblyPartition

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] {A B : Obj.{u} ℂ G}

local instance gluingCoefficientA : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance gluingCoefficientB : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "MA" => selfHilbertModule (𝕜 := ℂ) (B := A.alg.carrier)

local instance gluingSelfAlgebra : CStarAlgebra (MA).adjointable :=
  HilbertModule.complexAdjointable _

local instance gluingCompacts (E : HilbertObj B) :
    NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem exists_evenEta_eq_of_composite [A.alg.action.PreservesStar] (y : OddCycle A B)
    (hnd : Dense (Submodule.span ℂ (range fun p : A.alg.carrier × y.target.module.hilbert.V =>
      (y.representation p.1).val p.2) : Set y.target.module.hilbert.V))
    (hQ : y.operator ∈ contElems (multiplierAction y.target.module))
    (Q : (MA).adjointable) (hQsa : star Q = Q)
    (hQsq : ∃ c, Q * Q - Q = selfLeftAdjointable c)
    (hQg : ∀ g, ∃ c, (selfEquivariantModule A.alg.action).translate g Q - Q =
      selfLeftAdjointable c)
    (hQc : Continuous fun g => (selfEquivariantModule A.alg.action).translate g Q)
    (u : QuasicentralUnit A.alg.action ((selfLeftHom (C := A.alg.carrier))) {Q})
    (φ₀ β : AsymptoticMorphism (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1)
      A.alg.action)
    (hφ₀ : ∀ x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier, Tendsto (fun t =>
      (selfLeftHom (C := A.alg.carrier)) (φ₀.map t x) -
        cfc (extendZero cubeCoordinate (unitSymbol x)) (selfLeftHom (C := A.alg.carrier) (u.unit t)) * Q)
      atTop (𝓝 0))
    (hβ : Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) β φ₀)
    (sβ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) (suspensionAction A.alg.action 1))
    (hsβ : IsSuspensionOf β sβ)
    (α : AsymptoticMorphism (suspensionAction A.alg.action 1) y.target.compacts.alg.action)
    (hα : y.IsEta α) :
    ∃ (Φ : (MA).adjointable →⋆ₐ[ℂ] y.target.module.hilbert.adjointable)
      (m n : y.target.module.hilbert.adjointable),
      (∀ (T : (MA).adjointable) a, Φ T * y.representation a = y.representation (T.val a)) ∧
      ProductData (multiplierAction y.target.module)
        (fun x => x.val ∈ y.target.module.hilbert.compactOperators) m n (Φ Q) y.operator ∧
      (∀ a, (m * y.representation a).val ∈ y.target.module.hilbert.compactOperators) ∧
      ∃ d : ℕ → Susp 1 (Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
        DenseRange d ∧ ∃ r₀ : Set.Ici (1 : ℝ) → ℝ, HasContinuousBound r₀ ∧
          ∀ r : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ), Continuous r → (∀ t, r₀ t ≤ r t) →
          ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
            (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) y.target.compacts.alg.action,
            IsComposite sβ α d r χ →
            ∃ h₁ : ScalarFredholm y.target
                (m * (2 * Φ Q - 1) + Complex.I • (n * (2 * y.operator - 1))),
              Quotient.mk (moduleHomotopySetoid (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)
                  ⟨y.target, χ⟩ =
                evenEta (Obj.unit (G := G)) B
                  (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B)
                    (scalarCycle y.target _ h₁)) := by
  have : y.target.compacts.alg.action.StronglyContinuous := y.target.compacts.continuous
  have : y.target.compacts.alg.action.PreservesStar := y.target.compacts.admissible.1
  obtain ⟨Φ, hΦ⟩ := exists_multiplierExtension y.target.module.hilbert y.representation hnd
  have hQ' : Continuous fun g : G => y.target.module.translate g y.operator := hQ
  obtain ⟨hPc, hPr, hP2, hPs, hPg, u', hu'⟩ :=
    exists_multiplierData y hnd Q hQsa hQsq hQg hQc u Φ hΦ
  have hφ₀' (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) : Tendsto (fun t =>
      y.representation (φ₀.map t x) -
        cfc (extendZero cubeCoordinate (unitSymbol x)) (y.representation (u'.unit t)) * Φ Q)
      atTop (𝓝 0) := by
    rw [hu']
    have hΦl (a : A.alg.carrier) : Φ (selfLeftHom (C := A.alg.carrier) a) = y.representation a :=
      multiplierExtension_selfLeft y.target.module.hilbert y.representation hnd Φ hΦ a
    refine tendsto_transfer_relation Φ (selfLeftHom (C := A.alg.carrier)) y.representation hΦl Q _
      (continuous_extendZero_unitSymbol x) (fun t => φ₀.map t x) u.unit (fun t => ?_) (hφ₀ x)
    obtain ⟨b, hb⟩ := u.positive t
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  have hPl (a : A.alg.carrier) : Φ Q * y.representation a ∈ range y.representation :=
    ⟨_, (hΦ Q a).symm⟩
  refine ⟨Φ, ?_⟩
  generalize Φ Q = P at hPc hPl hPr hP2 hPs hPg u' hu' hφ₀' ⊢
  obtain ⟨m, n, hMN, hm⟩ := y.exists_productData P hPc hQ' hPl hPr hP2 hPs hPg
  have hP : P ∈ contElems (multiplierAction y.target.module) := hPc
  obtain ⟨d, hd, r₁, hb₁, hmain⟩ := exists_composite_alpha_eq_evenEta y hQ P hP u' hPr hP2 hPs
    hPg φ₀ β hφ₀' hβ sβ hsβ α hα m n hMN
  exact ⟨m, n, hΦ, hMN, hm, d, hd, r₁, hb₁, hmain⟩

end Bost.Asymptotic
