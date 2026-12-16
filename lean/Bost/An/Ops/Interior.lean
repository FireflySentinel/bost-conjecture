import Bost.An.Ops.Restricted
import Bost.An.Rows.Formula

/-! # The boundary of the simplex is negligible -/
noncomputable section
open MeasureTheory Filter
namespace Bost.An.Ops
open Rows

theorem ae_ne_zero {m : ℕ} (f : (Fin m → ℝ) →ₗ[ℝ] ℝ)
    {x : Fin m → ℝ} (hx : f x ≠ 0) :
    ∀ᵐ u ∂volume, f u ≠ 0 := by
  have hn : LinearMap.ker f ≠ ⊤ := by
    intro h
    apply hx
    rw [← LinearMap.mem_ker,h]
    trivial
  have hz := Measure.addHaar_submodule volume (LinearMap.ker f) hn
  rw [ae_iff]
  simp only [ne_eq,not_not]; exact hz

theorem ae_interior (m : ℕ) : ∀ᵐ u ∂volume.restrict (simplex m), Interior u := by
  have h₀ (i : Fin m) : ∀ᵐ u : Fin m → ℝ ∂volume, u i ≠ 0 :=
    ae_ne_zero (LinearMap.proj i) (x := fun _ => 1) one_ne_zero
  have h₁ (i j : Fin m) : ∀ᵐ u : Fin m → ℝ ∂volume, i < j → u i ≠ u j := by
    by_cases h : i < j
    · let f : (Fin m → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin m → ℝ) →ₗ[ℝ] ℝ)
      have hx : f (Pi.single i 1) ≠ 0 := by simp [f,h.ne']
      exact (ae_ne_zero f hx).mono fun _ hu _ => sub_ne_zero.mp hu
    simp [h]
  have ha := ae_all_iff.mpr h₀
  have hb := ae_all_iff.mpr fun i => ae_all_iff.mpr (h₁ i)
  filter_upwards [ae_restrict_mem (measurable_simplex m),ae_restrict_of_ae ha,
    ae_restrict_of_ae hb] with u hu h h'
  exact ⟨hu,fun i j hij => (hu.1 hij.le).lt_of_ne (h' i j hij),
    fun i => (hu.2 i).1.lt_of_ne (h i).symm⟩

variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A]

def evaluation (H : Type) [Group H] (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] :
    Evaluation H (Sections H A) A where
  ev := ev
  sep := ev_sep

end Bost.An.Ops
