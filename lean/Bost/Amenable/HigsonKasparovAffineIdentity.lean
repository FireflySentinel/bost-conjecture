module

public import Bost.Amenable.HigsonKasparovAffineFunctor
public import Bost.Amenable.HigsonKasparovTransitionIdentity

@[expose] public noncomputable section

open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

theorem stageTransition_then_identity {m n : ℕ} (nzero : n = 0) (e : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec m)
    (he : ∀ x : RealVec m, e (leftCoordinateIncl m n x) = x) (f : Stage m) :
    stageOfAffineIso e (stageTransition m n f) = f := by
  subst n
  have h : e = AffineIsometryEquiv.refl ℝ (RealVec m) := by
    apply AffineIsometryEquiv.ext
    intro x
    change e x = x
    simpa only [leftCoordinateIncl_zero_right] using he x
  rw [h]
  change stageOfAffineIso (m:=m) (n:=m) (AffineIsometryEquiv.refl ℝ (RealVec m)) (stageTransition m 0 f) = f
  rw [stageOfAffineIso_refl,stageTransition_zero_right]
  rfl

theorem finiteAffineTransition_refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : FiniteAffineStage H) (f : finiteAffineAlg P) : finiteAffineTransition (le_refl P) f = f := by
  have h := finiteAffineDim_add_complement H P P (le_refl P)
  have hz : finiteAffineComplementDim H P P = 0 := by omega
  let e := (finiteAffineAdaptedChart H P P (le_refl P)).trans (finiteAffineChart H P).symm
  have he (x : RealVec (finiteAffineDim H P)) : e (leftCoordinateIncl _ _ x) = x := by
    apply (finiteAffineChart H P).injective
    change (finiteAffineChart H P) ((finiteAffineChart H P).symm
      (finiteAffineAdaptedChart H P P (le_refl P) (leftCoordinateIncl _ _ x))) = _
    rw [AffineIsometryEquiv.apply_symm_apply]
    exact Subtype.ext (finiteAffineAdaptedChart_left H P P (le_refl P) x)
  exact stageTransition_then_identity hz e he f

end Bost.Amenable.HigsonKasparov
