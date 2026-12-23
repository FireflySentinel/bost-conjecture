module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

@[expose] public noncomputable section

namespace Bost.Lafforgue.Chart

section Graph

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def graphDifferential (D : Submodule ℂ (X × X)) (hD : ∀ x ∈ D, (x.2, 0) ∈ D) :
    D →L[ℂ] D :=
  (((ContinuousLinearMap.inl ℂ X X).comp (ContinuousLinearMap.snd ℂ X X)).comp
    D.subtypeL).codRestrict D fun x => hD x.1 x.2

def graphContraction (D : Submodule ℂ (X × X)) (J : X →L[ℂ] X)
    (hJ : ∀ x ∈ D, (J x.1, x.1 - J x.2) ∈ D) : D →L[ℂ] D :=
  ((((J.comp (ContinuousLinearMap.fst ℂ X X)).prod
    (ContinuousLinearMap.fst ℂ X X - J.comp (ContinuousLinearMap.snd ℂ X X))).comp
    D.subtypeL).codRestrict D fun x => hJ x.1 x.2)

@[simp] theorem graphDifferential_val (D : Submodule ℂ (X × X)) (hD : ∀ x ∈ D, (x.2, 0) ∈ D) (x : D) :
    (graphDifferential D hD x).val = (x.val.2,0) := rfl

@[simp] theorem graphContraction_val (D : Submodule ℂ (X × X)) (J : X →L[ℂ] X)
    (hJ : ∀ x ∈ D, (J x.1, x.1 - J x.2) ∈ D) (x : D) :
    (graphContraction D J hJ x).val = (J x.val.1, x.val.1 - J x.val.2) := rfl

theorem graphDifferential_square (D : Submodule ℂ (X × X)) (hD : ∀ x ∈ D, (x.2, 0) ∈ D) :
    graphDifferential D hD * graphDifferential D hD = 0 :=
  ContinuousLinearMap.ext fun _ => Subtype.ext rfl

theorem graphContraction_identity (D : Submodule ℂ (X × X)) (J : X →L[ℂ] X)
    (hD : ∀ x ∈ D, (x.2, 0) ∈ D) (hJ : ∀ x ∈ D, (J x.1, x.1 - J x.2) ∈ D) :
    graphDifferential D hD * graphContraction D J hJ +
      graphContraction D J hJ * graphDifferential D hD = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (x.val.1 - J x.val.2, 0) + (J x.val.2, x.val.2 - J 0) = x.val
  rw [map_zero, sub_zero]
  exact Prod.ext (sub_add_cancel _ _) (zero_add _)

def graphFredholm (D : Submodule ℂ (X × X)) (J : X →L[ℂ] X)
    (hD : ∀ x ∈ D, (x.2, 0) ∈ D) (hJ : ∀ x ∈ D, (J x.1, x.1 - J x.2) ∈ D) :
    D →L[ℂ] D :=
  graphDifferential D hD + graphContraction D J hJ * graphDifferential D hD * graphContraction D J hJ

theorem graphFredholm_square (D : Submodule ℂ (X × X)) (J : X →L[ℂ] X)
    (hD : ∀ x ∈ D, (x.2, 0) ∈ D) (hJ : ∀ x ∈ D, (J x.1, x.1 - J x.2) ∈ D) :
    graphFredholm D J hD hJ * graphFredholm D J hD hJ = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  simp only [graphFredholm, mul_apply_eq_comp,
    _root_.add_apply, Submodule.coe_add, graphDifferential_val,
    graphContraction_val, map_zero, sub_zero,
    map_add, map_sub, _root_.one_apply_eq_self]
  apply Prod.ext <;> dsimp <;> abel

theorem graph_fredholm_pairing {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (P : Y → X → ℂ) (hL : ∀ y z x, P (y+z) x = P y x + P z x)
    (hR : ∀ y x z, P y (x+z) = P y x + P y z)
    (dL jL : Y →L[ℂ] Y) (dR jR : X →L[ℂ] X)
    (hd : ∀ y x, P (dL y) x = P y (dR x))
    (hj : ∀ y x, P (jL y) x = P y (jR x))
    (y : Y) (x : X) :
    P ((dL + jL*dL*jL) y) x = P y ((dR + jR*dR*jR) x) := by
  change P (dL y + jL (dL (jL y))) x = P y (dR x + jR (dR (jR x)))
  rw [hL, hR, hd, hj, hd, hj]

end Graph

end Bost.Lafforgue.Chart
