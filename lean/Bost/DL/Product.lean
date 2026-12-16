import Bost.DL.Single

/-!
# The additive balanced product on individual orbits

Each factor of the weight is a fixed-point space. Each coefficient is an
idempotent pair on a single transitive G-set. Under a map of marked spaces,
several such orbits can coincide, in which case their matrices are summed
by block diagonal inclusion.
-/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


open Classical

namespace Diagram
variable {D E : Diagram G ι} [ContinuousConstSMul G X]

abbrev Weights (X : Type*) [MulAction G X] (D : Diagram G ι) :=
  ∀ a : D.Orbits, Fixed X (D.stabilizer a)
abbrev Factors (𝕜 : Type) [RCLike 𝕜] (D : Diagram G ι) :=
  ∀ a : D.Orbits, Coeff 𝕜 (D.part a)

def pull (h : D ≤ E) (w : Weights X E) : Weights X D :=
  D.fixedWeight ⟨(E.fixedWeight.symm w).1,Set.Subset.trans h (E.fixedWeight.symm w).2⟩

def induce (h : D ≤ E) (p : Factors 𝕜 D) : Factors 𝕜 E :=
  E.splitCoeff ⟨(D.splitCoeff.symm p).1,Set.Subset.trans (D.splitCoeff.symm p).2 h⟩

omit [Fintype ι] in
theorem pull_apply (h : D ≤ E) (w : Weights X E) (a : D.Orbits) :
    (pull h w a).1 =
      E.arrow (E.orb (D.root a)) ⟨D.root a,rfl⟩ • (w (E.orb (D.root a))).1 := rfl

theorem induce_apply₁ (h : D ≤ E) (p : Factors 𝕜 D)
    (a : E.Orbits) (i j : E.Fiber a) :
    (induce h p a).1.1.1 i j = D.join (fun b => (p b).1.1.1) i.1 j.1 := rfl

theorem induce_apply₂ (h : D ≤ E) (p : Factors 𝕜 D)
    (a : E.Orbits) (i j : E.Fiber a) :
    (induce h p a).1.1.2 i j = D.join (fun b => (p b).1.1.2) i.1 j.1 := rfl

omit [Fintype ι] in
theorem pull_iff (h : D ≤ E) (w : Weights X D) (w' : Weights X E) :
    w = pull h w' ↔ (D.fixedWeight.symm w).1 = (E.fixedWeight.symm w').1 := by
  rw [pull,← Homeomorph.symm_apply_eq,Subtype.ext_iff]

theorem induce_iff (h : D ≤ E) (p : Factors 𝕜 D) (p' : Factors 𝕜 E) :
    induce h p = p' ↔ (D.splitCoeff.symm p).1 = (E.splitCoeff.symm p').1 := by
  rw [induce,← Equiv.eq_symm_apply,Subtype.ext_iff]

end Diagram

open Diagram

abbrev OrbitRaw (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [MulAction G X]
    (ι : Type) [Fintype ι] := Σ D : Diagram G ι, Weights X D × Factors 𝕜 D

variable [ContinuousConstSMul G X]

def orbitBalance (u v : OrbitRaw 𝕜 G X ι) :=
  ∃ h : u.1 ≤ v.1, u.2.1 = pull h v.2.1 ∧ induce h u.2.2 = v.2.2

abbrev OrbitProduct (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (ι : Type) [Fintype ι] :=
  Quot (orbitBalance (𝕜 := 𝕜) (G := G) (X := X) (ι := ι))

def rawEquiv : OrbitRaw 𝕜 G X ι ≃ₜ Raw 𝕜 G X ι where
  toEquiv := Equiv.sigmaCongrRight fun D =>
    D.fixedWeight.symm.toEquiv.prodCongr D.splitCoeff.symm
  continuous_toFun := by
    apply continuous_sigma_iff.mpr
    intro D
    exact continuous_sigmaMk.comp (((D.fixedWeight (X := X)).symm.continuous.comp continuous_fst).prodMk
      ((D.coeffHomeo (𝕜 := 𝕜)).symm.continuous.comp continuous_snd))
  continuous_invFun := by
    apply continuous_sigma_iff.mpr
    intro D
    exact continuous_sigmaMk.comp (((D.fixedWeight (X := X)).continuous.comp continuous_fst).prodMk
      ((D.coeffHomeo (𝕜 := 𝕜)).continuous.comp continuous_snd))

theorem balance_iff (u v : OrbitRaw 𝕜 G X ι) :
    orbitBalance u v ↔ balance (rawEquiv u) (rawEquiv v) := by
  constructor
  · rintro ⟨h,h1,h2⟩
    exact ⟨h,(pull_iff h _ _).mp h1,(induce_iff h _ _).mp h2⟩
  · rintro ⟨h,h1,h2⟩
    exact ⟨h,(pull_iff h _ _).mpr h1,(induce_iff h _ _).mpr h2⟩

def orbitComparison : OrbitProduct 𝕜 G X ι ≃ₜ Coend 𝕜 G X ι where
  toFun := Quot.map rawEquiv (fun u v => (balance_iff u v).mp)
  invFun := Quot.map rawEquiv.symm (fun u v h => (balance_iff _ _).mpr (by simpa using h))
  left_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ y => exact congrArg (Quot.mk _) (rawEquiv.symm_apply_apply y)
  right_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ y => exact congrArg (Quot.mk _) (rawEquiv.apply_symm_apply y)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp rawEquiv.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp rawEquiv.symm.continuous)

end Bost.DL
