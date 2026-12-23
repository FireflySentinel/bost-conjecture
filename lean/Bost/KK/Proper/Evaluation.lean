module

public import Bost.KK.Proper.VariableTime

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open unitInterval MeyerNest.Loop

variable {𝕜 : Type} [RCLike 𝕜] {R A B : SubMulAction G Y}

def forget (x : (ideal 𝕜 R).alg.carrier) : C₀(Y,𝕜) :=
  (show (supported 𝕜 R) from x).val

omit [SecondCountableTopology G] in
theorem forget_ext {a b : (ideal 𝕜 R).alg.carrier} (h : ∀ y, forget a y = forget b y) :
    a = b :=
  Subtype.ext (ZeroAtInftyContinuousMap.ext h)

def values (x : (ideal 𝕜 R).susp.alg.carrier) : C(I,C₀(Y,𝕜)) where
  toFun t := forget ((atTime (ideal 𝕜 R) t).toHom x)
  continuous_toFun :=
    (show Continuous (forget (R := R) (𝕜 := 𝕜)) from continuous_subtype_val).comp
      (continuous_atTime _ x)

omit [SecondCountableTopology G] in
theorem values_outside (x : (ideal 𝕜 R).susp.alg.carrier) (t : I) {y : Y} (h : y ∉ R) :
    values x t y = 0 :=
  (show (supported 𝕜 R) from (atTime (ideal 𝕜 R) t).toHom x).prop y h

omit [SecondCountableTopology G] in
theorem values_zero (x : (ideal 𝕜 R).susp.alg.carrier) (y : Y) : values x 0 y = 0 := by
  change forget ((atTime (ideal 𝕜 R) 0).toHom x) y = _
  rw [atTime_zero]
  rfl

omit [SecondCountableTopology G] in
theorem values_one (x : (ideal 𝕜 R).susp.alg.carrier) (y : Y) : values x 1 y = 0 := by
  change forget ((atTime (ideal 𝕜 R) 1).toHom x) y = _
  rw [atTime_one]
  rfl

def Lands (R A : SubMulAction G Y) (φ : C(Y,I)) (q : C(I,I)) : Prop :=
  ∀ y, y ∈ R → y ∉ A → q (φ y) = 0 ∨ q (φ y) = 1

variable (φ : C(Y,I)) (hφ : ∀ (g : G) (y : Y), φ (g • y) = φ y) (q : C(I,I))
    (h : Lands R A φ q)

def point (h : Lands R A φ q) (x : (ideal 𝕜 R).susp.alg.carrier) : (ideal 𝕜 A).alg.carrier :=
  (⟨sample (values x) (q.comp φ), by
    intro y hy
    change values x (q (φ y)) y = 0
    by_cases hr : y ∈ R
    · rcases h y hr hy with hz|hz
      · rw [hz,values_zero]
      · rw [hz,values_one]
    · exact values_outside _ _ hr⟩ : supported 𝕜 A)

omit [SecondCountableTopology G] in
theorem point_apply (x : (ideal 𝕜 R).susp.alg.carrier) (y : Y) :
    forget (point φ q h x) y = values x (q (φ y)) y := rfl

def evaluate (hφ : ∀ (g : G) (y : Y), φ (g • y) = φ y) (h : Lands R A φ q) :
    EquivHom (ideal 𝕜 R).susp (ideal 𝕜 A) where
  toHom :=
    { toFun := point φ q h
      map_zero' := by
        apply forget_ext
        intro y
        change forget ((atTime (ideal 𝕜 R) (q (φ y))).toHom (0)) y = _
        rw [map_zero]
        rfl
      map_add' a b := by
        apply forget_ext
        intro y
        change forget ((atTime (ideal 𝕜 R) (q (φ y))).toHom (a + b)) y = _
        rw [map_add]
        rfl
      map_mul' a b := by
        apply forget_ext
        intro y
        change forget ((atTime (ideal 𝕜 R) (q (φ y))).toHom (a * b)) y = _
        rw [map_mul]
        rfl
      map_smul' r a := by
        apply forget_ext
        intro y
        change forget ((atTime (ideal 𝕜 R) (q (φ y))).toHom (r • a)) y = _
        rw [map_smul]
        rfl
      map_star' a := by
        apply forget_ext
        intro y
        change forget ((atTime (ideal 𝕜 R) (q (φ y))).toHom (star a)) y = _
        rw [map_star]
        rfl }
  equivariant g x := by
    apply forget_ext
    intro y
    change forget ((atTime (ideal 𝕜 R) (q (φ y))).toHom
      ((ideal 𝕜 R).susp.alg.action g x)) y =
      forget ((atTime (ideal 𝕜 R) (q (φ (g⁻¹ • y)))).toHom x) (g⁻¹ • y)
    rw [hφ,(atTime (ideal 𝕜 R) (q (φ y))).equivariant]
    rfl

omit [SecondCountableTopology G] in
theorem continuous_evaluate {Z : Type*} [TopologicalSpace Z] (p : Z → C(I,I))
    (hp : Continuous p) (hh : ∀ z, Lands R A φ (p z)) (x : (ideal 𝕜 R).susp.alg.carrier) :
    Continuous fun z => (evaluate φ (p z) hφ (hh z)).toHom x := by
  change Continuous fun z => (show (supported 𝕜 A) from point φ (p z) (hh z) x)
  exact continuous_induced_rng.mpr ((continuous_sample (values x) φ).comp hp)

end Bost.KK.Proper
