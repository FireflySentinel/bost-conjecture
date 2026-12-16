import Bost.Assembly
import Bost.TopK.PeriodicityMap

/-! # Bott periodicity of the two sides of the assembly map

Complex K-theory has period 2 and real K-theory has period 8. The isomorphisms are given
on loops of idempotent matrices by the exterior product with the Bott class, followed by
the identification of cubes which preserves the order of the coordinates. The assembly
map commutes with them.
-/
noncomputable section
open scoped Topology Topology.Homotopy
namespace Bost
open Spec Telescope
open TopK (axisSize ordered classAt Cubes K)
open Period (changeAxes)

namespace TopK
variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℤ} {a b : ℕ}

theorem complexPeriodicity_bott {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (h : axisSize ℂ j (a+2) = axisSize ℂ (j+2) (b+1)) (p : Cubes A ι (axis ℂ j (a+1))) :
    complexPeriodicity A j (classAt a p) = classAt b (changeAxes (ordered h) (Cubes.susp p)) :=
  periodicity_bott _ h p

theorem realPeriodicity_bott {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (h : axisSize ℝ j (a+2) = axisSize ℝ (j+8) (b+1)) (p : Cubes A ι (axis ℝ j (a+1))) :
    realPeriodicity A j (classAt a p) = classAt b (changeAxes (ordered h) (Cubes.susp p)) :=
  periodicity_bott _ h p

end TopK

/-- Complex Bott periodicity, in terms of representatives. -/
theorem complex_periodicity (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] (j : ℤ) :
    ∃ β : K ℂ A j ≃+ K ℂ A (j+2),
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ)
        (h : axisSize ℂ j (a+2) = axisSize ℂ (j+2) (b+1)) (p : Cubes A ι (axis ℂ j (a+1))),
        β (classAt a p) = classAt b (changeAxes (ordered h) (TopK.Cubes.susp p)) :=
  ⟨TopK.complexPeriodicity A j,fun _ _ _ _ _ h p => TopK.complexPeriodicity_bott h p⟩

/-- Real Bott periodicity, in terms of representatives. -/
theorem real_periodicity (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (j : ℤ) :
    ∃ β : K ℝ A j ≃+ K ℝ A (j+8),
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ)
        (h : axisSize ℝ j (a+2) = axisSize ℝ (j+8) (b+1)) (p : Cubes A ι (axis ℝ j (a+1))),
        β (classAt a p) = classAt b (changeAxes (ordered h) (TopK.Cubes.susp p)) :=
  ⟨TopK.realPeriodicity A j,fun _ _ _ _ _ h p => TopK.realPeriodicity_bott h p⟩

/-- Period 2 for the equivariant homology groups with complex coefficients. -/
def complexHomologyPeriodicity (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] [Nonempty X] (j : ℤ) : Limit ℂ G X j ≃+ Limit ℂ G X (j+2) :=
  TopK.homologyPeriodicity X 1 (by rw [show bdim ℂ = 2 from rfl]; norm_num)

/-- Period 8 for the equivariant homology groups with real coefficients. -/
def realHomologyPeriodicity (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] [Nonempty X] (j : ℤ) : Limit ℝ G X j ≃+ Limit ℝ G X (j+8) :=
  TopK.homologyPeriodicity X 1 (by rw [show bdim ℝ = 8 from rfl]; norm_num)

/-- The assembly maps in the degrees j and j+2, respectively j and j+8, correspond to
each other under Bott periodicity. -/
theorem assembly_periodic (G : Type*) [Group G] (j : ℤ) :
    (∀ x, TopK.assembly ℂ G (j+2) (complexHomologyPeriodicity G (Proper.Simplex G) j x) =
      TopK.complexPeriodicity (Ell1 G ℂ) j (TopK.assembly ℂ G j x)) ∧
    (∀ x, TopK.assembly ℝ G (j+8) (realHomologyPeriodicity G (Proper.Simplex G) j x) =
      TopK.realPeriodicity (Ell1 G ℝ) j (TopK.assembly ℝ G j x)) :=
  ⟨TopK.assembly_periodicity _,TopK.assembly_periodicity _⟩

end Bost
