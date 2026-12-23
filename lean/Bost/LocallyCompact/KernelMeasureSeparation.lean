module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.VectorMeasure BoundedContinuousFunction
open scoped VectorMeasure

namespace Bost.LocallyCompact

variable {X D : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem vectorMeasure_ext_of_dual_tests (A : StarSubalgebra ℝ (X →ᵇ ℝ))
    (hA : (A.map (toContinuousMapStarₐ ℝ)).SeparatesPoints)
    (μ ν : VectorMeasure X D)
    (h : ∀ L : D →L[ℝ] ℝ, ∀ f ∈ A,
      ∫ᵛ x, f x ∂<•((μ-ν).mapRange (L : D →+ ℝ) L.continuous) = 0) :
    μ = ν := by
  have hs (L : D →L[ℝ] ℝ) : (μ-ν).mapRange (L : D →+ ℝ) L.continuous = 0 := by
    let σ : SignedMeasure X := (μ-ν).mapRange (L : D →+ ℝ) L.continuous
    let j := SignedMeasure.toJordanDecomposition σ
    have hj : σ = j.posPart.toSignedMeasure-j.negPart.toSignedMeasure :=
      (SignedMeasure.toSignedMeasure_toJordanDecomposition σ).symm
    have heq (f : X →ᵇ ℝ) (hf : f ∈ A) : (∫ x, f x ∂j.posPart) = ∫ x, f x ∂j.negPart := by
      have hi : (∫ᵛ x, f x ∂<•σ) = 0 := h L f hf
      have h₁ : j.posPart.toSignedMeasure.Integrable (fun x => f x) := by
        rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
        exact f.integrable _
      have h₂ : j.negPart.toSignedMeasure.Integrable (fun x => f x) := by
        rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
        exact f.integrable _
      rw [hj,VectorMeasure.integral_sub_vectorMeasure h₁ h₂,integral_toSignedMeasure,
        integral_toSignedMeasure] at hi
      exact sub_eq_zero.mp hi
    have hmeas : j.posPart = j.negPart :=
      ext_of_forall_mem_subalgebra_integral_eq_of_polish hA heq
    rw [show (μ-ν).mapRange (L : D →+ ℝ) L.continuous = σ from rfl,hj,
      Measure.toSignedMeasure_congr hmeas,sub_self]
  ext E hE
  obtain ⟨L,_,hL⟩ := exists_dual_vector'' ℝ (μ E-ν E)
  have hh := congrArg (fun m : SignedMeasure X => m E) (hs L)
  simp only [VectorMeasure.mapRange_apply, _root_.sub_apply,_root_.zero_apply] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa [hL] using hh))

section Coordinates

variable {ι S : Type*} [Countable ι] [MeasurableSpace S] [StandardBorelSpace S]

abbrev CylinderCoordinates (ι : Type*) := ι → Icc (-1:ℝ) 1

def cylinderCoordinate (i : ι) : CylinderCoordinates ι →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (x i).val,continuous_subtype_val.comp (continuous_apply i)⟩ 2 (fun x y => by
      have hx := (x i).property
      have hy := (y i).property
      rw [Real.dist_eq,abs_le]
      change -(2:ℝ) ≤ (x i).val-(y i).val ∧ (x i).val-(y i).val ≤ 2
      exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)

def cylinderPolynomials (ι : Type*) : StarSubalgebra ℝ (CylinderCoordinates ι →ᵇ ℝ) :=
  StarAlgebra.adjoin ℝ (Set.range (cylinderCoordinate (ι := ι)))

omit [Countable ι] in
private theorem cylinderPolynomials_separates :
    ((cylinderPolynomials ι).map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  refine ⟨toContinuousMapStarₐ ℝ (cylinderCoordinate i),?_,?_⟩
  · have hi : cylinderCoordinate i ∈ cylinderPolynomials ι :=
      StarAlgebra.subset_adjoin ℝ (Set.range (cylinderCoordinate (ι := ι))) (mem_range_self i)
    exact ⟨_,(StarSubalgebra.mem_map (S := cylinderPolynomials ι) (f := toContinuousMapStarₐ ℝ)).mpr ⟨_,hi,rfl⟩,rfl⟩
  · exact fun he => hi (Subtype.ext he)

theorem vectorMeasure_ext_of_cylinder_polynomials (coord : S → CylinderCoordinates ι)
    (hc : Measurable coord) (hinj : Function.Injective coord) (μ ν : VectorMeasure S D)
    (h : ∀ L : D →L[ℝ] ℝ, ∀ f ∈ cylinderPolynomials ι,
      ∫ᵛ x, f x ∂<•(((μ.map coord)-(ν.map coord)).mapRange (L : D →+ ℝ) L.continuous) = 0) :
    μ = ν := by
  have he : MeasurableEmbedding coord := hc.measurableEmbedding hinj
  have hm := vectorMeasure_ext_of_dual_tests (cylinderPolynomials ι) cylinderPolynomials_separates
    (μ.map coord) (ν.map coord) h
  ext E hE
  have hh := congrArg (fun m : VectorMeasure (CylinderCoordinates ι) D => m (coord '' E)) hm
  simpa only [VectorMeasure.map_apply _ hc (he.measurableSet_image.mpr hE),hinj.preimage_image] using hh

end Coordinates

end Bost.LocallyCompact
