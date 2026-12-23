module

public import Bost.Amenable.HigsonKasparovAffineCovariance
public import Bost.Amenable.HigsonKasparovAffineNormContinuity

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

variable {m n k l d : ℕ}

def affineCoordinatesExtension (u : RealVec d ≃ₗᵢ[ℝ] RealVec d) (b : RealVec d) :
    RealVec d ≃ᵃⁱ[ℝ] RealVec d :=
  u.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ b)

theorem stageOfAffineIso_extension (u : RealVec d ≃ₗᵢ[ℝ] RealVec d) (b : RealVec d) (f : Stage d) :
    stageOfAffineIso (affineCoordinatesExtension u b) f = stageAffineFunction u b f := by
  rw [stageOfAffineIso_same]
  change stageAffineFunction u (u 0+b) f = _
  rw [map_zero,zero_add]

theorem norm_stageOfAffineIso {a b : ℕ} (e : RealVec a ≃ᵃⁱ[ℝ] RealVec b) (f : Stage a) :
    ‖stageOfAffineIso e f‖ = ‖f‖ := by
  have h := dim_eq_of_affineIso e
  subst b
  rw [stageOfAffineIso_same,norm_stageAffineFunction]

theorem distance_stageOfAffineIso {a b : ℕ} (e : RealVec a ≃ᵃⁱ[ℝ] RealVec b) (f h : Stage a) :
    dist (stageOfAffineIso e f) (stageOfAffineIso e h) = dist f h := by
  have hdim := dim_eq_of_affineIso e
  subst b
  rw [stageOfAffineIso_same,stageOfAffineIso_same]
  exact (isometry_stageAffineFunction e.linearIsometryEquiv (e 0)).dist_eq _ _

theorem coordinate_orbit_distance (p : RealVec m ≃ᵃⁱ[ℝ] RealVec k)
    (q : RealVec (k+l) ≃ᵃⁱ[ℝ] RealVec (m+n)) (a : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec d)
    (u : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n)) (b : RealVec (m+n))
    (he : ∀ x : RealVec m, q (leftCoordinateIncl k l (p x)) = u (leftCoordinateIncl m n x)+b)
    (f : Stage m) :
    dist (stageOfAffineIso (q.trans a) (stageTransition k l (stageOfAffineIso p f)))
      (stageOfAffineIso a (stageTransition m n f)) =
      dist (stageAffineFunction u b (stageTransition m n f)) (stageTransition m n f) := by
  let s := affineCoordinatesExtension u b
  let r := s.trans q.symm
  have hr (x : RealVec m) : r (leftCoordinateIncl m n x) = leftCoordinateIncl k l (p x) := by
    change q.symm (u (leftCoordinateIncl m n x)+b) = _
    rw [← he,AffineIsometryEquiv.symm_apply_apply]
  have h := stageTransition_affine_covariance p r hr f
  rw [← h]
  change dist (((stageOfAffineIso r).trans (stageOfAffineIso (q.trans a))) (stageTransition m n f))
    (stageOfAffineIso a (stageTransition m n f)) = _
  rw [← stageOfAffineIso_trans]
  have hrq : r.trans (q.trans a) = s.trans a := by
    apply AffineIsometryEquiv.ext
    intro x
    change a (q (q.symm (s x))) = _
    rw [AffineIsometryEquiv.apply_symm_apply]
    rfl
  rw [hrq,stageOfAffineIso_trans]
  change dist (stageOfAffineIso a (stageOfAffineIso s (stageTransition m n f)))
    (stageOfAffineIso a (stageTransition m n f)) = _
  rw [distance_stageOfAffineIso,stageOfAffineIso_extension]

end Bost.Amenable.HigsonKasparov
