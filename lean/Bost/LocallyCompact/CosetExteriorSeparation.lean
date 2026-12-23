module

public import Bost.LocallyCompact.CosetCylinder
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section
open Set Filter Function
open scoped ContDiff Topology

namespace Bost.LocallyCompact

variable {L J : Type*} [Fintype L] [Fintype J] [DecidableEq L] [DecidableEq J]

def cylinderExteriorTest {k : ℕ} (φ : Fin k → ℝ → ℝ) (b : J → ℝ)
    (before after : L → J) (s t : Fin k ↪ L) (v : L → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j => deriv
    (fun x => cylinderTest (φ i) b (fun l => labelJump (before l) (after l))
      (update v (t j) x) (before (s i))) (v (t j)))

omit [Fintype L] in
private theorem exists_missing_mark {k : ℕ} {s t : Fin k ↪ L} (h : range s ≠ range t) :
    ∃ i, s i ∉ range t := by
  let S := Finset.univ.image s
  let T := Finset.univ.image t
  have hs : S.card = k := by simp [S,Finset.card_image_of_injective _ s.injective]
  have ht : T.card = k := by simp [T,Finset.card_image_of_injective _ t.injective]
  by_contra! hn
  have hsub : S ⊆ T := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj⟩ := hn i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have he := Finset.eq_of_subset_of_card_le hsub (ht.trans hs.symm).le
  apply h
  simpa only [S,T,Finset.coe_image,Finset.coe_univ,image_univ] using congrArg (fun A : Finset L => (A:Set L)) he

omit [Fintype J] in
theorem exists_cylinderExteriorTest_near {k : ℕ} (b : J → ℝ) (before after : L → J)
    (v : L → ℝ) (hv : Function.Injective v) (hi : ∀ i, v i ∈ Ioo (-1:ℝ) 0)
    (hj : ∀ i, before i ≠ after i) (s : Fin k ↪ L) :
    ∃ φ : Fin k → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (φ i) ∧ Function.support (φ i) ⊆ Ioo (-1:ℝ) 0) ∧
      ∀ᶠ w in 𝓝 v, cylinderExteriorTest φ b before after s s w = 1 ∧
        ∀ t : Fin k ↪ L, range s ≠ range t → cylinderExteriorTest φ b before after s t w = 0 := by
  classical
  have h (i : Fin k) := exists_cylinder_cut_test_near b before after v hv hi hj (s i)
  choose φ hφ hsupport hd using h
  refine ⟨φ,fun i => ⟨hφ i,hsupport i⟩,?_⟩
  filter_upwards [Filter.eventually_all.mpr hd] with w hw
  have he (t : Fin k ↪ L) (i j : Fin k) := (hw i (t j)).deriv
  constructor
  · unfold cylinderExteriorTest
    rw [show (Matrix.of fun i j => deriv
        (fun x => cylinderTest (φ i) b (fun l => labelJump (before l) (after l))
          (update w (s j) x) (before (s i))) (w (s j))) = (1 : Matrix (Fin k) (Fin k) ℝ) from by
        ext i j
        simp only [Matrix.of_apply,he,Matrix.one_apply,s.injective.eq_iff,eq_comm]]
    exact Matrix.det_one
  · intro t hst
    obtain ⟨i,hi⟩ := exists_missing_mark hst
    unfold cylinderExteriorTest
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hji : t j ≠ s i := fun hh => hi ⟨j,hh⟩
    simp only [Matrix.of_apply,he,ite_eq_right hji]

end Bost.LocallyCompact
