module

public import Bost.KK.Orbit.RestrictionBasic

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open ContinuousLinearMap CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) {X : Obj.{u} 𝕜 U} {Y : Obj.{u} 𝕜 G}
  (d e : (indObj U X).Cycle Y)

local instance orbitReconstructDataCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

local notation "c" => restrictedCycle U X Y d
local notation "M₀" => d.E.hilbert
local notation "N" => e.E.hilbert
local notation "R" => GAlgebra.carrier (Obj.alg (indObj U X))
local notation "A" => X.alg.carrier
local notation "B" => Y.alg.carrier
local notation "I" => Cosets U × (Analytic.HilbertModule.V M₀ × B)
local notation "s" => representatives U

abbrev singleCoeff (i : Cosets U) (a : A) : R := HilbertModule.singletonSection i a

omit [LocallyCompactSpace G] [T2Space G] in
theorem singleCoeff_mul (a : R) (i : Cosets U) (b : A) :
    a * singleCoeff U (X := X) i b = singleCoeff U i (a i * b) := by
  ext j
  by_cases h : j=i <;> simp [singleCoeff,HilbertModule.singletonSection,h]

omit [LocallyCompactSpace G] [T2Space G] in
theorem singleCoeff_star (i : Cosets U) (b : A) :
    star (singleCoeff U (X := X) i b) = singleCoeff U i (star b) := by
  ext j
  by_cases h : j=i <;> simp [singleCoeff,HilbertModule.singletonSection,h]

omit [LocallyCompactSpace G] [T2Space G] in
theorem singleCoeff_orthogonal (i j : Cosets U) (h : i ≠ j) (a b : A) :
    singleCoeff U (X := X) i a * singleCoeff U j b = 0 := by
  ext k
  by_cases hi : k=i
  · subst k; simp [singleCoeff,HilbertModule.singletonSection,h]
  · simp [singleCoeff,HilbertModule.singletonSection,hi]

omit [LocallyCompactSpace G] [T2Space G] in
theorem indAction_singleCoeff (g : G) (i : Cosets U) (a : A) :
    indAction U X g (singleCoeff U i a) =
      singleCoeff U (g • i) (X.alg.action (orbitCocycle U g (g • i)) a) := by
  ext j
  change X.alg.action (orbitCocycle U g j) ((singleCoeff U (X := X) i a) (g⁻¹ • j)) = _
  by_cases h : j=g • i
  · subst j; rw [inv_smul_smul]; simp [singleCoeff,HilbertModule.singletonSection]
  · have hj : g⁻¹ • j ≠ i := fun he => h (by rw [← he,smul_inv_smul])
    simp [singleCoeff,HilbertModule.singletonSection,h,hj]

omit [LocallyCompactSpace G] [T2Space G] in
theorem translated_base (i : Cosets U) (a : A) :
    indAction U X (s i) ((baseInclude U X).toHom a) = singleCoeff U i a := by
  change indAction U X (s i) (singleCoeff U (origin U) a) = _
  rw [indAction_singleCoeff,representatives_smul]
  have h : orbitCocycle U (s i) i = 1 := by
    apply Subtype.ext
    change (orbitCocycle U (s i) i : G) = 1
    have hh := orbitCocycle_mul U (s i) i
    have hi : (s i)⁻¹ • i = origin U := (inv_smul_eq_iff).2 (representatives_smul U i).symm
    rw [hi,representatives_origin,mul_one] at hh
    exact mul_left_cancel (hh.trans (mul_one _).symm)
  rw [h,X.alg.action.one_apply]

omit [LocallyCompactSpace G] [T2Space G] in
theorem representation_act (g : G) (a : R) (x : (M₀).V) :
    d.E.act g (d.representation a x) = d.representation (indAction U X g a) (d.E.act g x) := by
  rw [← d.representation_equivariant,EquivariantHilbertModule.translateMap_apply,← d.E.act_mul,inv_mul_cancel,d.E.act_one]

omit [LocallyCompactSpace G] [T2Space G] in
theorem representation_translation (i : Cosets U) (a : A) (x : (M₀).V) :
    d.E.act (s i) ((c).representation a x) = d.representation (singleCoeff U i a) (d.E.act (s i) x) := by
  change d.E.act (s i) (d.representation ((baseInclude U X).toHom a) x) = _
  rw [representation_act U d,translated_base U]

end Bost.KK.Orbit
