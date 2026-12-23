module

public import Bost.Amenable.HigsonKasparovCenterTransition
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public noncomputable section

open scoped lp InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m : ℕ}

abbrev AmbientHilbert := ℓ²(ℕ,ℝ)

def ambientBasis : HilbertBasis ℕ ℝ AmbientHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

def ambientLinear (m : ℕ) : RealVec m →ₗ[ℝ] AmbientHilbert :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ (fun i => ambientBasis i.val)

theorem ambientLinear_basis (m : ℕ) (i : Fin m) :
    ambientLinear m ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis i) = ambientBasis i.val := by
  rw [ambientLinear,Module.Basis.constr_basis]

theorem ambientLinear_on_basis_orthonormal (m : ℕ) :
    Orthonormal ℝ (ambientLinear m ∘ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis) := by
  have h : ambientLinear m ∘ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis = fun i => ambientBasis i.val :=
    funext (ambientLinear_basis m)
  rw [h]
  exact ambientBasis.orthonormal.comp Fin.val Fin.val_injective

def ambientIncl (m : ℕ) : RealVec m →ₗᵢ[ℝ] AmbientHilbert :=
  (ambientLinear m).isometryOfOrthonormal (v:=(EuclideanSpace.basisFun (Fin m) ℝ).toBasis)
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal (ambientLinear_on_basis_orthonormal m)

theorem ambientIncl_single (i : Fin m) : ambientIncl m (EuclideanSpace.single i (1:ℝ)) = ambientBasis i.val := by
  change ambientLinear m (EuclideanSpace.single i (1:ℝ)) = _
  have h : (EuclideanSpace.basisFun (Fin m) ℝ).toBasis i = EuclideanSpace.single i (1:ℝ) :=
    EuclideanSpace.basisFun_apply (Fin m) ℝ i
  rw [← h,ambientLinear_basis]

theorem leftCoordinateIncl_single (m n : ℕ) (i : Fin m) :
    leftCoordinateIncl m n (EuclideanSpace.single i (1:ℝ)) = EuclideanSpace.single (i.castAdd n) (1:ℝ) := by
  ext k
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
  rcases j with j | j
  · rw [finSumFinEquiv_apply_left]
    change Sum.elim (fun i' => EuclideanSpace.single i (1:ℝ) i') (fun j' => (0:RealVec n) j')
      (finSumFinEquiv.symm (j.castAdd n)) = EuclideanSpace.single (i.castAdd n) (1:ℝ) (j.castAdd n)
    simp [EuclideanSpace.single,PiLp.single_apply]
  · rw [finSumFinEquiv_apply_right]
    change Sum.elim (fun i' => EuclideanSpace.single i (1:ℝ) i') (fun j' => (0:RealVec n) j')
      (finSumFinEquiv.symm (j.natAdd m)) = EuclideanSpace.single (i.castAdd n) (1:ℝ) (j.natAdd m)
    have h : j.natAdd m ≠ i.castAdd n := by
      intro hn
      have hv := congrArg Fin.val hn
      have hi := i.isLt
      change m+j.val = i.val at hv
      omega
    simp [EuclideanSpace.single,PiLp.single_apply,h]

theorem ambientIncl_comp_leftCoordinateIncl (m n : ℕ) :
    (ambientIncl (m+n)).comp (leftCoordinateIncl m n) = ambientIncl m := by
  apply LinearIsometry.toLinearMap_injective
  apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext
  intro i
  have h : (EuclideanSpace.basisFun (Fin m) ℝ).toBasis i = EuclideanSpace.single i (1:ℝ) :=
    EuclideanSpace.basisFun_apply (Fin m) ℝ i
  rw [h]
  change ambientIncl (m+n) (leftCoordinateIncl m n (EuclideanSpace.single i (1:ℝ))) =
    ambientIncl m (EuclideanSpace.single i (1:ℝ))
  rw [leftCoordinateIncl_single,ambientIncl_single,ambientIncl_single]
  rfl

def ambientRetract (m : ℕ) : AmbientHilbert →L[ℝ] RealVec m :=
  (ambientIncl m).toContinuousLinearMap.adjoint

theorem ambientRetract_incl (m : ℕ) (x : RealVec m) : ambientRetract m (ambientIncl m x) = x := by
  have h := ((ambientIncl m).toContinuousLinearMap.isometry_iff_adjoint_comp_self).mp (ambientIncl m).isometry
  exact congrArg (fun T : RealVec m →L[ℝ] RealVec m => T x) h

theorem norm_ambientRetract_le (m : ℕ) : ‖ambientRetract m‖ ≤ 1 :=
  (ContinuousLinearMap.adjoint.norm_map (ambientIncl m).toContinuousLinearMap).trans_le
    (ambientIncl m).norm_toContinuousLinearMap_le

theorem surj_ambientCenterProjection (m : ℕ) : Function.Surjective (centerProjection (ambientIncl m)) :=
  surjective_centerProjection (ambientIncl m) (ambientRetract m) (ambientRetract_incl m) (norm_ambientRetract_le m)

end Bost.Amenable.HigsonKasparov
