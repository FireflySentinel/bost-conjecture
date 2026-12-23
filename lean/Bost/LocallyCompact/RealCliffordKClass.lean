module

public import Bost.LocallyCompact.RealCliffordSymbol
public import Bost.Analytic.RelativeClutchIndex

@[expose] public section

noncomputable section
open scoped ZeroAtInfty Matrix.Norms.Operator
open Filter Topology WithLp Bost.Analytic Bost.TopK

namespace Bost.LocallyCompact

variable {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [ProperSpace V]
    [NormedRing A] [NormedAlgebra ℝ A] (ρ : EuclideanClifford V →ₐ[ℝ] A)

local notation "Coeffs" => C₀(V, A)
local notation "U" => BanachUnitization ℝ Coeffs

private def evaluation (v : V) : Coeffs →ₙₐ[ℝ] A where
  toFun f := f v
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

private def evalUnitized (v : V) : U →ₐ[ℝ] A :=
  (Unitization.lift (evaluation v)).comp (unitizationAlgEquiv ℝ).toAlgHom

private theorem evalUnitized_apply (v : V) (u : U) :
    evalUnitized v u = algebraMap ℝ A (ofLp u).fst + (ofLp u).snd v := rfl

private theorem unitized_ext_with_evaluation {u w : U} (h₀ : scalarQuotient ℝ u = scalarQuotient ℝ w)
    (h : ∀ v, evalUnitized (A := A) v u = evalUnitized (A := A) v w) : u = w := by
  apply ofLp_injective 1
  apply Unitization.ext h₀
  apply ZeroAtInftyContinuousMap.ext
  intro v
  have hv := h v
  rw [evalUnitized_apply, evalUnitized_apply, show (ofLp u).fst = (ofLp w).fst from h₀] at hv
  exact add_left_cancel hv

def projectionScalarPart : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

def c0MatrixEntry (f : C₀(V, Matrix (Fin 2) (Fin 2) A)) (i j : Fin 2) : Coeffs := by
  let e (M : Matrix (Fin 2) (Fin 2) A) := M i j
  have he : Continuous e := (continuous_apply j).comp (continuous_apply i)
  refine ⟨⟨fun v => f v i j, f.continuous.matrix_elem i j⟩, ?_⟩
  exact (he.continuousAt (x := 0)).tendsto.comp (zero_at_infty f)

def radialBottMatrix : Matrix (Fin 2) (Fin 2) U :=
  fun i j => toLp 1 (⟨projectionScalarPart i j, c0MatrixEntry (radialCliffordProjectionDefect V ρ) i j⟩ :
    Unitization ℝ Coeffs)

private theorem radialBottMatrix_scalar :
    (scalarQuotient ℝ (I := Coeffs)).toAlgHom.toRingHom.mapMatrix (radialBottMatrix ρ) =
      projectionScalarPart :=
  Matrix.ext fun _ _ => rfl

private theorem radialBottMatrix_evaluation (v : V) :
    (evalUnitized (A := A) v).toRingHom.mapMatrix (radialBottMatrix ρ) =
      ρ.toRingHom.mapMatrix (radialCliffordProjection V v) := by
  apply Matrix.ext
  intro i j
  change evalUnitized v (radialBottMatrix ρ i j) = _
  rw [evalUnitized_apply]
  change algebraMap ℝ A (projectionScalarPart i j) + radialCliffordProjectionDefect V ρ v i j = _
  rw [radialCliffordProjectionDefect_apply]
  fin_cases i <;> fin_cases j <;> simp [projectionScalarPart]

theorem radialBottMatrix_idempotent : radialBottMatrix ρ * radialBottMatrix ρ = radialBottMatrix ρ := by
  let M := radialBottMatrix ρ
  apply Matrix.ext
  intro i j
  apply unitized_ext_with_evaluation
  · let q := (scalarQuotient ℝ (I := Coeffs)).toAlgHom.toRingHom.mapMatrix (m := Fin 2)
    change q (M * M) i j = q M i j
    rw [map_mul, radialBottMatrix_scalar]
    have h : projectionScalarPart * projectionScalarPart = projectionScalarPart := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [projectionScalarPart, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h]
  · intro v
    let q := (evalUnitized (A := A) v).toRingHom.mapMatrix (m := Fin 2)
    change q (M * M) i j = q M i j
    rw [map_mul, radialBottMatrix_evaluation, ← map_mul, radialCliffordProjection_idempotent]

def radialBottProjection : Proj U (Fin 1) :=
  ⟨(radialBottMatrix ρ).submatrix finSumFinEquiv finSumFinEquiv, by
    rw [Matrix.submatrix_mul_equiv, radialBottMatrix_idempotent]⟩

theorem radialBottProjection_scalar :
    onProj (scalarQuotient ℝ (I := Coeffs)) (radialBottProjection ρ) = reference ℝ (Fin 1) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

variable [BottData ℝ] [NeZero (BottData.d ℝ)] [NeZero (BottData.c ℝ)]

def radialBottKZero :=
  normalizedProjectionKZero (scalarQuotient ℝ (I := Coeffs)) (radialBottProjection ρ)
    (radialBottProjection_scalar ρ)

end Bost.LocallyCompact
