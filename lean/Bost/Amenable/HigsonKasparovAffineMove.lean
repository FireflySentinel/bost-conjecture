module

public import Bost.Amenable.HigsonKasparovAffineFunctor

@[expose] public noncomputable section

open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def finiteAffineSubsetCast {P Q : FiniteAffineStage H} (h : P = Q) : P.val ≃ᵃⁱ[ℝ] Q.val := by
  subst Q
  exact AffineIsometryEquiv.refl ℝ _

theorem finiteAffineSubsetCast_apply {P Q : FiniteAffineStage H} (h : P = Q) (x : P.val) :
    (finiteAffineSubsetCast h x : H) = (x : H) := by
  subst Q
  rfl

def finiteAffineIsoCoordinates {P Q : FiniteAffineStage H} (a : P.val ≃ᵃⁱ[ℝ] Q.val) :
    RealVec (finiteAffineDim H P) ≃ᵃⁱ[ℝ] RealVec (finiteAffineDim H Q) :=
  ((finiteAffineChart H P).trans a).trans (finiteAffineChart H Q).symm

def finiteAffineIsoAlgEquiv {P Q : FiniteAffineStage H} (a : P.val ≃ᵃⁱ[ℝ] Q.val) :
    finiteAffineAlg P ≃⋆ₐ[ℂ] finiteAffineAlg Q :=
  stageOfAffineIso (finiteAffineIsoCoordinates a)

theorem finiteAffineIsoCoordinates_comp {P Q R : FiniteAffineStage H}
    (a : P.val ≃ᵃⁱ[ℝ] Q.val) (b : Q.val ≃ᵃⁱ[ℝ] R.val) :
    finiteAffineIsoCoordinates (a.trans b) = (finiteAffineIsoCoordinates a).trans (finiteAffineIsoCoordinates b) := by
  apply AffineIsometryEquiv.ext
  intro x
  change (finiteAffineChart H R).symm (b (a (finiteAffineChart H P x))) =
    (finiteAffineChart H R).symm (b (finiteAffineChart H Q ((finiteAffineChart H Q).symm (a (finiteAffineChart H P x)))))
  rw [AffineIsometryEquiv.apply_symm_apply]

theorem finiteAffineIsoAlgEquiv_comp {P Q R : FiniteAffineStage H}
    (a : P.val ≃ᵃⁱ[ℝ] Q.val) (b : Q.val ≃ᵃⁱ[ℝ] R.val) :
    finiteAffineIsoAlgEquiv (a.trans b) = (finiteAffineIsoAlgEquiv a).trans (finiteAffineIsoAlgEquiv b) := by
  simp only [finiteAffineIsoAlgEquiv,finiteAffineIsoCoordinates_comp,stageOfAffineIso_trans]

theorem finiteAffineIsoAlgEquiv_cast {P Q : FiniteAffineStage H} (h : P = Q) (f : finiteAffineAlg P) :
    finiteAffineIsoAlgEquiv (finiteAffineSubsetCast h) f = (h ▸ f) := by
  subst Q
  have he : finiteAffineIsoCoordinates (finiteAffineSubsetCast (rfl : P = P)) =
      AffineIsometryEquiv.refl ℝ (RealVec (finiteAffineDim H P)) := by
    apply AffineIsometryEquiv.ext
    intro x
    exact (finiteAffineChart H P).symm_apply_apply x
  rw [finiteAffineIsoAlgEquiv,he,stageOfAffineIso_refl]
  rfl

theorem finiteAffineAlg_cast_symm {P Q : FiniteAffineStage H} (h : Q = P) (f : finiteAffineAlg P) :
    (h ▸ (h.symm ▸ f : finiteAffineAlg Q)) = f := by
  subst Q
  rfl

variable {G : Type*} [Group G] (A : AffineData H G)

def finiteAffineMoveRestrict (g : G) (P : FiniteAffineStage H) :
    P.val ≃ᵃⁱ[ℝ] (finiteAffineMove A g P).val :=
  P.val.isometryEquivMap (affineIsometry A g).toAffineIsometry

theorem finiteAffineMoveRestrict_apply (g : G) (P : FiniteAffineStage H) (x : P.val) :
    (finiteAffineMoveRestrict A g P x : H) = affineIsometry A g x :=
  AffineSubspace.isometryEquivMap.coe_apply _ _ _

theorem finiteAffineMoveRestrict_one (P : FiniteAffineStage H) (h : finiteAffineMove A 1 P = P) :
    finiteAffineMoveRestrict A 1 P = finiteAffineSubsetCast h.symm := by
  apply AffineIsometryEquiv.ext
  intro x
  apply Subtype.ext
  rw [finiteAffineMoveRestrict_apply,finiteAffineSubsetCast_apply,affineIsometry_one]
  rfl

theorem finiteAffineMoveRestrict_mul (g h : G) (P : FiniteAffineStage H)
    (e : finiteAffineMove A (g*h) P = finiteAffineMove A g (finiteAffineMove A h P)) :
    (finiteAffineMoveRestrict A (g*h) P).trans (finiteAffineSubsetCast e) =
      (finiteAffineMoveRestrict A h P).trans (finiteAffineMoveRestrict A g (finiteAffineMove A h P)) := by
  apply AffineIsometryEquiv.ext
  intro x
  apply Subtype.ext
  change (finiteAffineSubsetCast e (finiteAffineMoveRestrict A (g*h) P x) : H) =
    (finiteAffineMoveRestrict A g (finiteAffineMove A h P) (finiteAffineMoveRestrict A h P x) : H)
  rw [finiteAffineSubsetCast_apply,finiteAffineMoveRestrict_apply,finiteAffineMoveRestrict_apply,
    finiteAffineMoveRestrict_apply,affineIsometry_mul]
  rfl

theorem finiteAffineMoveAlgEquiv_one (P : FiniteAffineStage H) (e : finiteAffineMove A 1 P = P)
    (f : finiteAffineAlg P) : (e ▸ finiteAffineMoveAlgEquiv A 1 P f) = f := by
  change (e ▸ finiteAffineIsoAlgEquiv (finiteAffineMoveRestrict A 1 P) f) = f
  rw [finiteAffineMoveRestrict_one A P e,finiteAffineIsoAlgEquiv_cast]
  exact finiteAffineAlg_cast_symm e f

private theorem finiteAffineIsoAlgEquiv_cast_comp {P Q R T : FiniteAffineStage H}
    (a : P.val ≃ᵃⁱ[ℝ] R.val) (b : P.val ≃ᵃⁱ[ℝ] T.val) (c : T.val ≃ᵃⁱ[ℝ] Q.val) (e : R = Q)
    (hr : ∀ x, (a x : H) = (c (b x) : H)) (f : finiteAffineAlg P) :
    (e ▸ finiteAffineIsoAlgEquiv a f : finiteAffineAlg Q) =
      finiteAffineIsoAlgEquiv c (finiteAffineIsoAlgEquiv b f) := by
  subst Q
  have ha : a = b.trans c := AffineIsometryEquiv.ext fun x => Subtype.ext (hr x)
  exact (DFunLike.congr_fun ((congrArg finiteAffineIsoAlgEquiv ha).trans (finiteAffineIsoAlgEquiv_comp b c)) f).trans
    (StarAlgEquiv.trans_apply _ _ _)

theorem finiteAffineMoveAlgEquiv_mul (g h : G) (P : FiniteAffineStage H)
    (e : finiteAffineMove A (g*h) P = finiteAffineMove A g (finiteAffineMove A h P)) (f : finiteAffineAlg P) :
    (e ▸ finiteAffineMoveAlgEquiv A (g*h) P f) = finiteAffineMoveAlgEquiv A g (finiteAffineMove A h P)
      (finiteAffineMoveAlgEquiv A h P f) :=
  finiteAffineIsoAlgEquiv_cast_comp (finiteAffineMoveRestrict A (g*h) P) (finiteAffineMoveRestrict A h P)
    (finiteAffineMoveRestrict A g (finiteAffineMove A h P)) e
    (fun x => by
      rw [finiteAffineMoveRestrict_apply,finiteAffineMoveRestrict_apply,finiteAffineMoveRestrict_apply,
        affineIsometry_mul]
      rfl) f

end Bost.Amenable.HigsonKasparov
