module

public import Bost.Amenable.HigsonKasparovTripleTransition
public import Bost.Amenable.HigsonKasparovAffineCovariance
public import Bost.Amenable.HigsonKasparovAffineIdentity

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

variable {m n k : ℕ}

def extendAffineCoordinates (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (k : ℕ) : RealVec (m+k) ≃ᵃⁱ[ℝ] RealVec (n+k) := by
  have h := dim_eq_of_affineIso e
  subst n
  exact (realBlock e.linearIsometryEquiv (LinearIsometryEquiv.refl ℝ (RealVec k))).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (leftCoordinateIncl m k (e 0)))

theorem extendAffineCoordinates_left (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (k : ℕ) (x : RealVec m) :
    extendAffineCoordinates e k (leftCoordinateIncl m k x) = leftCoordinateIncl n k (e x) := by
  have h := dim_eq_of_affineIso e
  subst n
  change realBlock e.linearIsometryEquiv (LinearIsometryEquiv.refl ℝ (RealVec k)) (leftCoordinateIncl m k x) +
    leftCoordinateIncl m k (e 0) = _
  rw [realBlock_leftCoordinateIncl,← map_add,← realAffineIso_apply]

theorem coordinateCast_assoc_left (x : RealVec m) :
    coordinateCast (Nat.add_assoc m n k) (leftCoordinateIncl (m+n) k (leftCoordinateIncl m n x)) =
      leftCoordinateIncl m (n+k) x := by
  have h {a b : ℕ} (e : a = b) (x : RealVec a) : coordinateCast e x = realCast e x := by
    subst b
    rfl
  rw [h]
  exact realCast_assoc_leftCoordinateIncl (m:=m) (n:=n) (k:=k) x

theorem stageTransition_then_assoc {d : ℕ} (e : RealVec ((m+n)+k) ≃ᵃⁱ[ℝ] RealVec (m+d))
    (he : ∀ x : RealVec m, e (leftCoordinateIncl (m+n) k (leftCoordinateIncl m n x)) = leftCoordinateIncl m d x)
    (f : Stage m) :
    stageOfAffineIso e (stageTransition (m+n) k (stageTransition m n f)) = stageTransition m d f := by
  let a := coordinateCast (Nat.add_assoc m n k)
  let b := a.symm.trans e
  have hb (x : RealVec m) : b (leftCoordinateIncl m (n+k) x) = leftCoordinateIncl m d x := by
    change e (a.symm (leftCoordinateIncl m (n+k) x)) = _
    rw [← coordinateCast_assoc_left (n:=n) (k:=k) x]
    change e (a.symm (a (leftCoordinateIncl (m+n) k (leftCoordinateIncl m n x)))) = _
    rw [AffineIsometryEquiv.symm_apply_apply]
    exact he x
  have h := stageTransition_affine_covariance (AffineIsometryEquiv.refl ℝ (RealVec m)) b hb f
  rw [stageOfAffineIso_refl] at h
  change stageOfAffineIso b (stageTransition m (n+k) f) = stageTransition m d f at h
  rw [← stageTransition_assoc (n:=n) (k:=k),← stageOfAffineIso_coordinateCast (Nat.add_assoc m n k)] at h
  change ((stageOfAffineIso a).trans (stageOfAffineIso b))
    (stageTransition (m+n) k (stageTransition m n f)) = _ at h
  rw [← stageOfAffineIso_trans] at h
  have hab : a.trans b = e := by
    apply AffineIsometryEquiv.ext
    intro x
    change e (a.symm (a x)) = e x
    rw [AffineIsometryEquiv.symm_apply_apply]
  rwa [hab] at h

theorem stageTransition_affine_chain {q r d : ℕ}
    (a : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec q) (b : RealVec (q+k) ≃ᵃⁱ[ℝ] RealVec r)
    (c : RealVec (m+d) ≃ᵃⁱ[ℝ] RealVec r)
    (hchain : ∀ x : RealVec m, b (leftCoordinateIncl q k (a (leftCoordinateIncl m n x))) = c (leftCoordinateIncl m d x))
    (f : Stage m) : stageOfAffineIso b (stageTransition q k (stageOfAffineIso a (stageTransition m n f))) =
      stageOfAffineIso c (stageTransition m d f) := by
  let v := extendAffineCoordinates a k
  let e := (v.trans b).trans c.symm
  have hE (x : RealVec m) : e (leftCoordinateIncl (m+n) k (leftCoordinateIncl m n x)) =
      leftCoordinateIncl m d x := by
    change c.symm (b (v (leftCoordinateIncl (m+n) k (leftCoordinateIncl m n x)))) = _
    rw [extendAffineCoordinates_left,hchain]
    rw [AffineIsometryEquiv.symm_apply_apply]
  have hV := stageTransition_affine_covariance a v (extendAffineCoordinates_left a k) (stageTransition m n f)
  have hT := stageTransition_then_assoc e hE f
  rw [← hV]
  change ((stageOfAffineIso v).trans (stageOfAffineIso b)) (stageTransition (m+n) k (stageTransition m n f)) = _
  rw [← stageOfAffineIso_trans,← hT]
  change _ = ((stageOfAffineIso e).trans (stageOfAffineIso c)) (stageTransition (m+n) k (stageTransition m n f))
  rw [← stageOfAffineIso_trans]
  have hc : e.trans c = v.trans b := by
    apply AffineIsometryEquiv.ext
    intro x
    change c (c.symm (b (v x))) = _
    rw [AffineIsometryEquiv.apply_symm_apply]
    rfl
  rw [hc]


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P Q R : FiniteAffineStage H}

theorem adaptedCoordinates_chain (h : P ≤ Q) (h' : Q ≤ R)
    (x : RealVec (finiteAffineDim H P)) :
    adaptedToStandardCoordinates Q R h'
      (leftCoordinateIncl _ _ (adaptedToStandardCoordinates P Q h (leftCoordinateIncl _ _ x))) =
      adaptedToStandardCoordinates P R (h.trans h') (leftCoordinateIncl _ _ x) := by
  apply (finiteAffineChart H R).injective
  apply Subtype.ext
  rw [affineAdaptedCoordinates_apply,affineAdaptedCoordinates_apply,affineAdaptedCoordinates_apply]

theorem finiteAffineTransition_trans (h : P ≤ Q) (h' : Q ≤ R) (f : finiteAffineAlg P) :
    finiteAffineTransition h' (finiteAffineTransition h f) = finiteAffineTransition (h.trans h') f :=
  stageTransition_affine_chain (adaptedToStandardCoordinates P Q h)
    (adaptedToStandardCoordinates Q R h') (adaptedToStandardCoordinates P R (h.trans h'))
    (adaptedCoordinates_chain h h') f

end Bost.Amenable.HigsonKasparov
