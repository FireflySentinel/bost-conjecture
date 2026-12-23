module

public import Bost.LocallyCompact.C0CoefficientSumCoordinates
public import Bost.Analytic.CrossedInvolution
public import Mathlib.Analysis.CStarAlgebra.lpSpace

@[expose] public section

noncomputable section
open Set Topology
open scoped Classical ENNReal

namespace Bost.LocallyCompact

variable {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalCStarAlgebra (A i)]

local notation "Coeffs" => c0CoefficientSum (𝕜 := ℂ) (A := A)

theorem star_mem_c0CoefficientSum (x : Coeffs) : star x.val ∈ Coeffs := by
  let S : Set ↥Coeffs := {x | star x.val ∈ Coeffs}
  have hS : IsClosed S := isClosed_c0CoefficientSum.preimage (continuous_star.comp continuous_subtype_val)
  apply closure_minimal ?_ hS (dense_iUnion_c0CoefficientStage x)
  intro y hy
  obtain ⟨s, hs⟩ := mem_iUnion.mp hy
  change star y.val ∈ Coeffs
  have hFin : star y.val ∈ finiteCoefficientSections (𝕜 := ℂ) s := by
    intro i hi
    change (star y.val) i = 0
    rw [lp.star_apply, show y.val i = 0 from hs i hi, star_zero]
  exact subset_closure ⟨s, hFin⟩

def c0CoefficientStarSum : NonUnitalStarSubalgebra ℂ (lp A ∞) where
  __ := Coeffs
  star_mem' hx := star_mem_c0CoefficientSum ⟨_, hx⟩

instance c0CoefficientSumCStar : NonUnitalCStarAlgebra Coeffs :=
  letI : IsClosed (c0CoefficientStarSum (A := A) : Set (lp A ∞)) := isClosed_c0CoefficientSum
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (c0CoefficientStarSum (A := A))

instance c0CoefficientSumStarRing : StarRing Coeffs := c0CoefficientSumCStar.toStarRing

instance c0CoefficientSumCStarRing : CStarRing Coeffs := c0CoefficientSumCStar.toCStarRing

@[simp] theorem c0CoefficientSum_star_apply (x : Coeffs) (i : ι) : (star x : Coeffs).val i = star (x.val i) := rfl

variable {G : Type*} [Group G] (α : ∀ i, IsometricAction ℂ G (A i))

instance [∀ i, (α i).PreservesStar] : (c0CoefficientAction α).PreservesStar where
  map_star g x := Subtype.ext (lp.ext (funext fun i => by
    simp only [c0CoefficientAction_apply_coordinate, c0CoefficientSum_star_apply,
      IsometricAction.PreservesStar.map_star]))

def c0CoefficientTruncateStar (s : Finset ι) : Coeffs →⋆ₙₐ[ℂ] Coeffs where
  __ := c0CoefficientTruncate s
  map_star' x := Subtype.ext (lp.ext (funext fun i => by
    change (if i ∈ s then star (x.val i) else 0) = star (if i ∈ s then x.val i else 0)
    by_cases h : i ∈ s <;> simp [h]))

def c0CoefficientEvalStar (i : ι) : Coeffs →⋆ₙₐ[ℂ] A i where
  __ := c0CoefficientEval i
  map_star' _ := rfl

def c0CoefficientInsertStar (i : ι) : A i →⋆ₙₐ[ℂ] Coeffs where
  __ := c0CoefficientInsert i
  map_star' x := Subtype.ext (lp.ext (funext fun j => by
    change lp.single ∞ i (star x) j = star (lp.single ∞ i x j)
    by_cases h : j = i
    · subst j
      simp only [lp.single_apply_self]
    · simp only [lp.single_apply_ne _ _ _ h, star_zero]))

end Bost.LocallyCompact
