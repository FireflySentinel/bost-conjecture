module

public import Bost.LocallyCompact.HaarDescendedFiberCoefficients
public import Bost.LocallyCompact.HaarDescendedFiberOperators
public import Bost.LocallyCompact.HaarDescendedFiberRepresentationDense

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic

universe uA uB uC uV

def FiberGradingData {B : Type uB} {C : Type uC} {X Y : Type uV} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] (a : X) (b : Y) {M : HilbertModule.{0, uB, uV} ℂ B}
    {N : HilbertModule.{0, uC, uV} ℂ C} (F : M.V →L[ℂ] N.V) : Prop :=
  ∃ Γ : M.adjointable, ∃ Γ' : N.adjointable, HEq a Γ ∧ HEq b Γ' ∧ IntertwinesAdjointables F Γ Γ'

theorem fiberGradingData_intro {B : Type uB} {C : Type uC} {X Y : Type uV} [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] {a : X} {b : Y} {M : HilbertModule.{0, uB, uV} ℂ B}
    {N : HilbertModule.{0, uC, uV} ℂ C} {F : M.V →L[ℂ] N.V}
    {Γ : M.adjointable} {Γ' : N.adjointable} (ha : HEq a Γ) (hb : HEq b Γ')
    (h : IntertwinesAdjointables F Γ Γ') : FiberGradingData a b F :=
  ⟨Γ, Γ', ha, hb, h⟩

def FiberRepresentationData {A : Type uA} {B : Type uB} {C : Type uC} {X Y : Type (max uA uV)}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (a : X) (b : Y) {M : HilbertModule.{0, uB, uV} ℂ B} {N : HilbertModule.{0, uC, uV} ℂ C}
    (F : M.V →L[ℂ] N.V) : Prop :=
  ∃ π : A →ₙₐ[ℂ] (M.V →L[ℂ] M.V), ∃ π' : A →ₙₐ[ℂ] (N.V →L[ℂ] N.V),
    HEq a π ∧ HEq b π' ∧ ∀ x, IntertwinesRepresentationsAt F π π' x

theorem fiberRepresentationData_intro {A : Type uA} {B : Type uB} {C : Type uC} {X Y : Type (max uA uV)}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {a : X} {b : Y} {M : HilbertModule.{0, uB, uV} ℂ B} {N : HilbertModule.{0, uC, uV} ℂ C}
    {F : M.V →L[ℂ] N.V} {π : A →ₙₐ[ℂ] (M.V →L[ℂ] M.V)}
    {π' : A →ₙₐ[ℂ] (N.V →L[ℂ] N.V)} (ha : HEq a π) (hb : HEq b π')
    (h : ∀ x, IntertwinesRepresentationsAt F π π' x) : FiberRepresentationData (A := A) a b F :=
  ⟨π, π', ha, hb, h⟩

def KasparovFiberEvaluation.ofIdentifications {A B B₀ : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B₀]
    (D : KasparovCycle (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := A))
      (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := B₀)))
    (c' : KasparovCycle (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := A))
      (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := B)))
    (ϑ : IsometricStarAlgebraEquiv ℂ B₀ C(I, B))
    (hϑ : ∀ (g : PUnit.{1}) (b : B₀), ϑ.toLinearIsometryEquiv
      (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := B₀) g b) =
      sectionAction (J := I) (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := B)) g
        (ϑ.toLinearIsometryEquiv b))
    (t : I) {M : HilbertModule ℂ B₀} {N : HilbertModule ℂ B} (hM : D.E.hilbert = M) (hN : c'.E.hilbert = N)
    (F : M.V →L[ℂ] N.V) (dense : DenseRange F) (right : IsRightCompatible F ϑ (fun b : C(I, B) => b t))
    (inner : ∀ x y : M.V, N.inner (F x) (F y) = ϑ.toLinearIsometryEquiv (M.inner x y) t)
    (grading : FiberGradingData D.grading c'.grading F)
    (representation : FiberRepresentationData (A := A) D.representation c'.representation F)
    (operator : FiberGradingData D.operator c'.operator F)
    {Q : KasparovCycle (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := A))
      (sectionAction (J := I) (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := B)))}
    (hQ : Q = KasparovCycle.changeCoefficients
      (δ := sectionAction (J := I) (IsometricAction.trivial (𝕜 := ℂ) (G := PUnit.{1}) (A := B))) ϑ hϑ D) :
    KasparovFiberEvaluation Q t c' := by
  subst hQ hM hN
  exact
    { map := F
      dense := dense
      right := right
      inner := inner
      action := fun g x => by
        obtain rfl : g = 1 := Subsingleton.elim _ _
        exact (congrArg F (D.E.act_one x)).trans (c'.E.act_one (F x)).symm
      grading := fun x => by
        obtain ⟨Γ, Γ', hΓ, hΓ', h⟩ := grading
        obtain rfl := eq_of_heq hΓ
        obtain rfl := eq_of_heq hΓ'
        exact h x
      representation := fun a x => by
        obtain ⟨π, π', hπ, hπ', h⟩ := representation
        obtain rfl := eq_of_heq hπ
        obtain rfl := eq_of_heq hπ'
        exact h a x
      operator := fun x => by
        obtain ⟨T, T', hT, hT', h⟩ := operator
        obtain rfl := eq_of_heq hT
        obtain rfl := eq_of_heq hT'
        exact h x }

end Bost.Analytic
