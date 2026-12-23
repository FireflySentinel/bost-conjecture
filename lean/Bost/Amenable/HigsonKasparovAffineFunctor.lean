module

public import Bost.Amenable.HigsonKasparovAffineSplit
public import Bost.Amenable.HigsonKasparovTransitionIso

@[expose] public noncomputable section

open scoped ZeroAtInfty CStarAlgebra

namespace Bost.Amenable.HigsonKasparov

variable {m n k : ℕ}

def stageAffineEquiv (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) : Stage m ≃⋆ₐ[ℂ] Stage m :=
  StarAlgEquiv.ofNonUnitalStarAlgHom (stageAffineHom u b) (stageAffineHom u.symm (-u.symm b))
    (by
      apply NonUnitalStarAlgHom.ext
      intro f
      change stageAffineFunction u.symm (-u.symm b) (stageAffineFunction u b f) = f
      rw [stageAffineFunction_mul,add_neg_cancel,show u.symm*u = 1 from inv_mul_cancel u]
      exact stageAffineFunction_one f)
    (by
      apply NonUnitalStarAlgHom.ext
      intro f
      change stageAffineFunction u b (stageAffineFunction u.symm (-u.symm b) f) = f
      rw [stageAffineFunction_mul,map_neg,LinearIsometryEquiv.apply_symm_apply,neg_add_cancel,
        show u*u.symm = 1 from mul_inv_cancel u]
      exact stageAffineFunction_one f)

theorem stageAffineEquiv_apply (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) (f : Stage m) :
    stageAffineEquiv u b f = stageAffineFunction u b f := rfl

theorem norm_stageAffineFunction (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) (f : Stage m) :
    ‖stageAffineFunction u b f‖ = ‖f‖ := by
  let F := stageFiberAction u
  have hn (T : SpinOps m) : ‖F T‖ = ‖T‖ := by
    apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le (A:=SpinOps m) (B:=SpinOps m)
      F.toNonUnitalStarAlgHom T)
    have h := NonUnitalStarAlgHom.norm_apply_le (A:=SpinOps m) (B:=SpinOps m) F.symm.toNonUnitalStarAlgHom (F T)
    change ‖F.symm (F T)‖ ≤ ‖F T‖ at h
    rwa [StarAlgEquiv.symm_apply_apply] at h
  have h (x : StageSpace m) : ‖stageAffineFunction u b f x‖ = ‖f ((stageAffineHomeo u b).symm x)‖ := hn _
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
      (h x).trans_le (f.toBCF.norm_coe_le_norm _)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (stageAffineFunction u b f))).mpr
    intro x
    obtain ⟨z,rfl⟩ := (stageAffineHomeo u b).symm.surjective x
    exact (h z).symm.trans_le ((stageAffineFunction u b f).toBCF.norm_coe_le_norm _)

theorem isometry_stageAffineFunction (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) :
    Isometry (stageAffineFunction u b) := by
  change Isometry (stageAffineHom u b)
  exact AddMonoidHomClass.isometry_of_norm (stageAffineHom u b) (norm_stageAffineFunction u b)

def coordinateCast (h : m = n) : RealVec m ≃ᵃⁱ[ℝ] RealVec n := by
  subst n
  exact AffineIsometryEquiv.refl ℝ _

def stageCast (h : m = n) : Stage m ≃⋆ₐ[ℂ] Stage n := by
  subst n
  exact StarAlgEquiv.refl _ _

theorem dim_eq_of_affineIso (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) : m = n :=
  (finrank_euclideanSpace_fin (𝕜:=ℝ)).symm.trans
    (e.linearIsometryEquiv.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜:=ℝ)))

def stageOfAffineIso (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) : Stage m ≃⋆ₐ[ℂ] Stage n :=
  let h := dim_eq_of_affineIso e
  let E := (coordinateCast h.symm).trans e
  (stageCast h).trans (stageAffineEquiv E.linearIsometryEquiv (E 0))

theorem stageOfAffineIso_same (e : RealVec m ≃ᵃⁱ[ℝ] RealVec m) (f : Stage m) :
    stageOfAffineIso e f = stageAffineFunction e.linearIsometryEquiv (e 0) f := rfl

theorem stageOfAffineIso_refl (m : ℕ) :
    stageOfAffineIso (AffineIsometryEquiv.refl ℝ (RealVec m)) = StarAlgEquiv.refl ℂ (Stage m) := by
  apply StarAlgEquiv.ext
  exact fun f => stageAffineFunction_one f

theorem realAffineIso_apply (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (x : RealVec m) :
    e x = e.linearIsometryEquiv x + e 0 := by
  have h := e.map_vadd (0 : RealVec m) x
  simpa only [vadd_eq_add,add_zero] using h

theorem stageOfAffineIso_trans (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) (q : RealVec n ≃ᵃⁱ[ℝ] RealVec k) :
    stageOfAffineIso (e.trans q) = (stageOfAffineIso e).trans (stageOfAffineIso q) := by
  have h₁ := dim_eq_of_affineIso e
  have h₂ := dim_eq_of_affineIso q
  subst n
  subst k
  apply StarAlgEquiv.ext
  intro f
  change stageOfAffineIso (e.trans q) f = stageOfAffineIso q (stageOfAffineIso e f)
  rw [stageOfAffineIso_same,stageOfAffineIso_same,stageOfAffineIso_same,stageAffineFunction_mul]
  change stageAffineFunction (q.linearIsometryEquiv * e.linearIsometryEquiv) (q (e 0)) f =
    stageAffineFunction (q.linearIsometryEquiv * e.linearIsometryEquiv) (q.linearIsometryEquiv (e 0) + q 0) f
  rw [← realAffineIso_apply]

theorem stageTransition_afterAffineIso_isometry (e : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec k) :
    Isometry (fun f : Stage m => stageOfAffineIso e (stageTransition m n f)) := by
  have h := dim_eq_of_affineIso e
  subst k
  change Isometry (stageAffineFunction e.linearIsometryEquiv (e 0) ∘ stageTransition m n)
  exact (isometry_stageAffineFunction _ _).comp (isometry_stageTransition m n)

theorem norm_stageTransition_afterAffineIso (e : RealVec (m+n) ≃ᵃⁱ[ℝ] RealVec k) (f : Stage m) :
    ‖stageOfAffineIso e (stageTransition m n f)‖ = ‖f‖ := by
  have h := dim_eq_of_affineIso e
  subst k
  rw [stageOfAffineIso_same,norm_stageAffineFunction]
  exact (isometry_stageTransition m n).norm_map_of_map_zero (map_zero (stageTransition m n)) f

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev finiteAffineAlg (P : FiniteAffineStage H) :=
  Stage (finiteAffineDim H P)

def finiteAffineTransition {P Q : FiniteAffineStage H} (h : P ≤ Q) :
    finiteAffineAlg P →⋆ₙₐ[ℂ] finiteAffineAlg Q :=
  let e := (finiteAffineAdaptedChart H P Q h).trans (finiteAffineChart H Q).symm
  (stageOfAffineIso e).toNonUnitalStarAlgHom.comp
    (stageTransition (finiteAffineDim H P) (finiteAffineComplementDim H P Q))

theorem finiteAffineTransition_isometry {P Q : FiniteAffineStage H} (h : P ≤ Q) :
    Isometry (finiteAffineTransition h) :=
  stageTransition_afterAffineIso_isometry (m:=finiteAffineDim H P) (n:=finiteAffineComplementDim H P Q)
    (k:=finiteAffineDim H Q) ((finiteAffineAdaptedChart H P Q h).trans (finiteAffineChart H Q).symm)

theorem norm_finiteAffineTransition {P Q : FiniteAffineStage H} (h : P ≤ Q) (f : finiteAffineAlg P) :
    ‖finiteAffineTransition h f‖ = ‖f‖ :=
  norm_stageTransition_afterAffineIso (m:=finiteAffineDim H P) (n:=finiteAffineComplementDim H P Q)
    (k:=finiteAffineDim H Q) ((finiteAffineAdaptedChart H P Q h).trans (finiteAffineChart H Q).symm) f

variable {G : Type*} [Group G] (A : AffineData H G)

def finiteAffineMoveChart (g : G) (P : FiniteAffineStage H) :
    RealVec (finiteAffineDim H P) ≃ᵃⁱ[ℝ] RealVec (finiteAffineDim H (finiteAffineMove A g P)) :=
  ((finiteAffineChart H P).trans
    (P.val.isometryEquivMap (affineIsometry A g).toAffineIsometry)).trans
    (finiteAffineChart H (finiteAffineMove A g P)).symm

def finiteAffineMoveAlgEquiv (g : G) (P : FiniteAffineStage H) :
    finiteAffineAlg P ≃⋆ₐ[ℂ] finiteAffineAlg (finiteAffineMove A g P) :=
  stageOfAffineIso (finiteAffineMoveChart A g P)

end Bost.Amenable.HigsonKasparov
