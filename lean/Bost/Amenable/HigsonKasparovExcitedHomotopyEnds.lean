module

public import Bost.Amenable.HigsonKasparovExcitedHomotopy

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Bost.Criterion.Universal
open Deformation (Time zeroFilter)

universe u v

local notation "T" => Set.Ici (1 : ℝ)

local instance excitedEndsOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance excitedEndsDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance excitedEndsCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local instance excitedEndsBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

local instance excitedEndsCompacts {G : Type v} [Group G] [TopologicalSpace G]
    {C : Obj.{u} ℂ G} (E : HilbertObj C) : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

theorem operatorHom_linearPathSection {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (h : CompactWeight H)
    (l : I) (a : C₀(openCube 1, ULift.{u} ℂ)) :
    (linearPathFiber.{u,v} A hlinear hcocycle l).operatorHom
        (linearPathSection.{u,v} A hlinear hcocycle h a) =
      excitedOperator h l (innerSymbol a) :=
  (linearPathFiber A hlinear hcocycle l).operatorHom_eq fun _ => rfl

theorem excitedOperator_zero_eq_vacuum {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (h : CompactWeight H)
    (a : C₀(openCube 1, ULift.{u} ℂ)) :
    excitedOperator h 0 (innerSymbol a) =
      vacuumSectionOperator.{u,v} A hlinear hcocycle a := by
  refine vacuumFieldOperator_ext fun ξ y => ?_
  change excitedFamily h 0 (innerSymbol a) y (ξ y) = scalarSection a y • (vacuumOp H) (ξ y)
  rw [excitedFamily_apply, excitedSymbol_zero, smul_smul]
  rfl

theorem exists_linear_composite_eqvGen_transposition {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] {I₀ : Type*} [Preorder I₀] [IsDirectedOrder I₀] [Nonempty I₀]
    {F : I₀ → Type*} [∀ i, NonUnitalCStarAlgebra (F i)]
    (τ : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
    (hc : ∀ i x t s, IsCompactOperator ((τ i x).2 t s)) (hτ : IsBasicFamily τ)
    (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (hcocycle : Continuous A.cocycle) (h₀ : ∀ g, A.cocycle g = 0) (h : CompactWeight H)
    (equivariant : ∀ g i x, ∃ j y,
      hilbertAlgebraAction A g (diracSections τ hc i x).1 = (diracSections τ hc j y).1 ∧
      Tendsto (fun t => ‖fiberAction A t g ((diracSections τ hc i x).2 t) -
        (diracSections τ hc j y).2 t‖) zeroFilter (𝓝 0))
    (hA : h.Adapted A)
    (α : AsymptoticMorphism (suspensionAction (hilbertAlgebraAction A) 1)
      (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action)
    (hα : IsDiracMorphism A hlinear hcocycle τ hc hτ α)
    (sβ : AsymptoticMorphism (suspensionAction (suspensionAction
      (dualUnit.{u,v} G).alg.action 1) 1) (suspensionAction (hilbertAlgebraAction A) 1))
    (hsβ : IsSuspendedDualDirac A sβ)
    (q₀ : Susp 1 (dualUnit.{u,v} G).alg.carrier → DiracExtension τ hc hτ)
    (hq₀ : ∀ a, diracQuotient τ hc hτ (q₀ a) = baseDualDirac H (G := G) a)
    (hq₀op : ∀ a, diracBottOperator A hlinear hcocycle τ hc hτ (q₀ a) =
      excitedOperator h 1 (innerSymbol (show C₀(openCube 1, ULift.{u} ℂ) from a)))
    (d : ℕ → Susp 1 (Susp 1 (dualUnit.{u,v} G).alg.carrier)) (hd : DenseRange d) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ χ : AsymptoticMorphism (suspensionAction (suspensionAction
        (dualUnit.{u,v} G).alg.action 1) 1)
        (diracBottTarget.{u,v} A hlinear hcocycle).compacts.alg.action,
        (∀ z : StarExpr, Tendsto (fun t =>
          χ.map t (z.eval d) - α.map (r t) (sβ.map t (z.eval d))) atTop (𝓝 0)) →
          Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) χ
            (transposition A hlinear hcocycle τ hc hτ equivariant h₀) := by
  obtain ⟨φ, w, hφ⟩ := exists_linearPathMorphism τ hc hτ A hlinear hcocycle h₀ h equivariant hA
  have hsa (i : T) : IsSelfAdjoint (w.unit i) := by
    obtain ⟨b, hb⟩ := w.positive i
    rw [hb]
    exact IsSelfAdjoint.star_mul_self b
  let E := diracBottTarget.{u,v} A hlinear hcocycle
  let F₀ := linearPathFiber.{u,v} A hlinear hcocycle 0
  let F₁ := linearPathFiber.{u,v} A hlinear hcocycle 1
  have e₀ (a) : F₀.operatorHom (linearPathSection A hlinear hcocycle h a) =
      vacuumSectionOperator A hlinear hcocycle a :=
    (operatorHom_linearPathSection A hlinear hcocycle h 0 a).trans
      (excitedOperator_zero_eq_vacuum A hlinear hcocycle h a)
  have e₁ (a) : F₁.operatorHom (linearPathSection A hlinear hcocycle h a) =
      diracBottOperator A hlinear hcocycle τ hc hτ (q₀ a) :=
    (operatorHom_linearPathSection A hlinear hcocycle h 1 a).trans (hq₀op a).symm
  let v₀ := F₀.quasicentralUnit w (S' := range (vacuumSectionOperator A hlinear hcocycle)) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, mem_range_self a, e₀ a⟩)
  let v₁ := F₁.quasicentralUnit w
    (S' := range fun a => diracBottOperator A hlinear hcocycle τ hc hτ (q₀ a)) (by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, mem_range_self _, e₁ a⟩)
  have hψ₀ : IsCentralMorphism E.compactsInclusion v₀.unit
      (vacuumSectionOperator A hlinear hcocycle) (F₀.morphism φ) := by
    have k := F₀.isCentralMorphism_compHom w.unit hsa
      (linearPathSection A hlinear hcocycle h) φ hφ
    rwa [funext e₀] at k
  have hψ₁ : IsCentralMorphism E.compactsInclusion v₁.unit
      (fun a => diracBottOperator A hlinear hcocycle τ hc hτ (q₀ a)) (F₁.morphism φ) := by
    have k := F₁.isCentralMorphism_compHom w.unit hsa
      (linearPathSection A hlinear hcocycle h) φ hφ
    rwa [funext e₁] at k
  have hom : Nonempty (Bost.Asymptotic.Homotopy (F₀.morphism φ) (F₁.morphism φ)) :=
    ⟨{ path := φ.compHom (linearPathEvaluation A hlinear hcocycle) fun g k =>
          ContinuousMap.ext fun l =>
            (linearPathFiber A hlinear hcocycle l).compactsHom_equivariant g k
       start := fun _ _ => rfl
       finish := fun _ _ => rfl }⟩
  obtain ⟨r₀, hb, h₁⟩ := exists_composite_eqvGen_central A hlinear hcocycle τ hc hτ equivariant
    h₀ α hα sβ hsβ q₀ hq₀ v₁ (F₁.morphism φ) hψ₁ d hd
  refine ⟨r₀, hb, fun r hr hle χ hχ => ?_⟩
  have k₁ := h₁ r hr hle χ hχ
  have k₂ := eqvGen_vacuum_central_transposition A hlinear hcocycle τ hc hτ equivariant h₀ v₀
    (F₀.morphism φ) hψ₀
  exact .trans _ _ _ k₁ (.trans _ _ _ (.symm _ _ (.rel _ _ hom)) k₂)

end Bost.Amenable.HigsonKasparov
