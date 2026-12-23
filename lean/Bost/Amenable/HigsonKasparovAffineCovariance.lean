module

public import Bost.Amenable.HigsonKasparovBlockRecognize
public import Bost.Amenable.HigsonKasparovBlockNaturality
public import Bost.Amenable.HigsonKasparovAffineMove

@[expose] public noncomputable section

open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {m n k l : ℕ}

theorem stageTransition_affine_covariance (p : RealVec m ≃ᵃⁱ[ℝ] RealVec k)
    (q : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec (k+l))
    (hq : ∀ x, q (leftCoordinateIncl m n x) = leftCoordinateIncl k l (p x)) (f : Stage m) :
    stageOfAffineIso q (stageTransition m n f) = stageTransition k l (stageOfAffineIso p f) := by
  have hmk := dim_eq_of_affineIso p
  have hml := dim_eq_of_affineIso q
  subst k
  have hn : n = l := Nat.add_left_cancel hml
  subst l
  obtain ⟨v,hv,hb⟩ := affineBlock_recognize q p hq
  rw [stageOfAffineIso_same,stageOfAffineIso_same,hv,hb]
  exact (stageTransition_block_covariance p.linearIsometryEquiv v (p 0) f).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def adaptedToStandardCoordinates (P Q : FiniteAffineStage H) (h : P ≤ Q) :
    RealVec (finiteAffineDim H P + finiteAffineComplementDim H P Q) ≃ᵃⁱ[ℝ] RealVec (finiteAffineDim H Q) :=
  (finiteAffineAdaptedChart H P Q h).trans (finiteAffineChart H Q).symm

theorem affineAdaptedCoordinates_apply (P Q : FiniteAffineStage H) (h : P ≤ Q)
    (x : RealVec (finiteAffineDim H P)) :
    (finiteAffineChart H Q (adaptedToStandardCoordinates P Q h
      (leftCoordinateIncl _ _ x)) : H) = finiteAffineChart H P x := by
  change (finiteAffineChart H Q ((finiteAffineChart H Q).symm
    (finiteAffineAdaptedChart H P Q h (leftCoordinateIncl _ _ x))) : H) = _
  rw [AffineIsometryEquiv.apply_symm_apply]
  exact finiteAffineAdaptedChart_left H P Q h x

def adaptedCovariantCoordinates {P Q P' Q' : FiniteAffineStage H}
    (h : P ≤ Q) (h' : P' ≤ Q') (b : Q.val ≃ᵃⁱ[ℝ] Q'.val) :
    RealVec (finiteAffineDim H P + finiteAffineComplementDim H P Q) ≃ᵃⁱ[ℝ]
      RealVec (finiteAffineDim H P' + finiteAffineComplementDim H P' Q') :=
  ((finiteAffineAdaptedChart H P Q h).trans b).trans (finiteAffineAdaptedChart H P' Q' h').symm

theorem adaptedCovariantCoordinates_left {P Q P' Q' : FiniteAffineStage H}
    (h : P ≤ Q) (h' : P' ≤ Q') (a : P.val ≃ᵃⁱ[ℝ] P'.val) (b : Q.val ≃ᵃⁱ[ℝ] Q'.val)
    (hab : ∀ x : P.val, (b ⟨(x : H),h x.property⟩ : H) = (a x : H))
    (x : RealVec (finiteAffineDim H P)) :
    adaptedCovariantCoordinates h h' b (leftCoordinateIncl _ _ x) =
      leftCoordinateIncl _ _ (finiteAffineIsoCoordinates a x) := by
  apply (finiteAffineAdaptedChart H P' Q' h').injective
  apply Subtype.ext
  change (finiteAffineAdaptedChart H P' Q' h' ((finiteAffineAdaptedChart H P' Q' h').symm
    (b (finiteAffineAdaptedChart H P Q h (leftCoordinateIncl _ _ x)))) : H) = _
  rw [AffineIsometryEquiv.apply_symm_apply,finiteAffineAdaptedChart_left]
  have he : finiteAffineAdaptedChart H P Q h (leftCoordinateIncl _ _ x) =
      ⟨(finiteAffineChart H P x : H),h (finiteAffineChart H P x).property⟩ :=
    Subtype.ext (finiteAffineAdaptedChart_left H P Q h x)
  rw [he,hab]
  change (a (finiteAffineChart H P x) : H) = (finiteAffineChart H P' ((finiteAffineChart H P').symm
    (a (finiteAffineChart H P x))) : H)
  rw [AffineIsometryEquiv.apply_symm_apply]

theorem adaptedCovariantCoordinates_comp {P Q P' Q' : FiniteAffineStage H}
    (h : P ≤ Q) (h' : P' ≤ Q') (b : Q.val ≃ᵃⁱ[ℝ] Q'.val) :
    (adaptedToStandardCoordinates P Q h).trans (finiteAffineIsoCoordinates b) =
      (adaptedCovariantCoordinates h h' b).trans (adaptedToStandardCoordinates P' Q' h') := by
  apply AffineIsometryEquiv.ext
  intro x
  change (finiteAffineChart H Q').symm (b (finiteAffineChart H Q
    ((finiteAffineChart H Q).symm (finiteAffineAdaptedChart H P Q h x)))) =
    (finiteAffineChart H Q').symm (finiteAffineAdaptedChart H P' Q' h'
      ((finiteAffineAdaptedChart H P' Q' h').symm (b (finiteAffineAdaptedChart H P Q h x))))
  rw [AffineIsometryEquiv.apply_symm_apply,AffineIsometryEquiv.apply_symm_apply]

theorem finiteAffineTransition_covariant {P Q P' Q' : FiniteAffineStage H}
    (h : P ≤ Q) (h' : P' ≤ Q') (a : P.val ≃ᵃⁱ[ℝ] P'.val) (b : Q.val ≃ᵃⁱ[ℝ] Q'.val)
    (hab : ∀ x : P.val, (b ⟨(x : H),h x.property⟩ : H) = (a x : H)) (f : finiteAffineAlg P) :
    finiteAffineIsoAlgEquiv b (finiteAffineTransition h f) =
      finiteAffineTransition h' (finiteAffineIsoAlgEquiv a f) := by
  let e := adaptedToStandardCoordinates P Q h
  let e' := adaptedToStandardCoordinates P' Q' h'
  let p := finiteAffineIsoCoordinates a
  let q := adaptedCovariantCoordinates h h' b
  let z := stageTransition (finiteAffineDim H P) (finiteAffineComplementDim H P Q) f
  have hstep := stageTransition_affine_covariance p q (adaptedCovariantCoordinates_left h h' a b hab) f
  have hT : ∀ {P Q : FiniteAffineStage H} (h : P ≤ Q) (f : finiteAffineAlg P),
      finiteAffineTransition h f = stageOfAffineIso (adaptedToStandardCoordinates P Q h)
        (stageTransition (finiteAffineDim H P) (finiteAffineComplementDim H P Q) f) :=
    fun _ _ => rfl
  have hcomp : ∀ {m n k : ℕ} (u : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (v : RealVec n ≃ᵃⁱ[ℝ] RealVec k) (x : Stage m),
      stageOfAffineIso v (stageOfAffineIso u x) = stageOfAffineIso (u.trans v) x :=
    fun u v x => ((DFunLike.congr_fun (stageOfAffineIso_trans u v) x).trans (StarAlgEquiv.trans_apply _ _ _)).symm
  refine (congrArg (finiteAffineIsoAlgEquiv b) (hT h f)).trans (Eq.trans ?_ (hT h' _).symm)
  refine (hcomp e (finiteAffineIsoCoordinates b) z).trans ?_
  refine (congrArg (fun u => stageOfAffineIso u z) (adaptedCovariantCoordinates_comp h h' b)).trans ?_
  exact (hcomp q e' z).symm.trans (congrArg (stageOfAffineIso e') hstep)

variable {G : Type*} [Group G] (A : AffineData H G)

theorem finiteAffineTransition_move {P Q : FiniteAffineStage H} (h : P ≤ Q) (g : G) (f : finiteAffineAlg P) :
    finiteAffineMoveAlgEquiv A g Q (finiteAffineTransition h f) =
      finiteAffineTransition (finiteAffineMove_mono A g h) (finiteAffineMoveAlgEquiv A g P f) :=
  finiteAffineTransition_covariant h (finiteAffineMove_mono A g h)
    (finiteAffineMoveRestrict A g P) (finiteAffineMoveRestrict A g Q) (fun _ => rfl) f

end Bost.Amenable.HigsonKasparov
