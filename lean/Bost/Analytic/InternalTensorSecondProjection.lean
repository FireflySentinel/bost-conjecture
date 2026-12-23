module

public import Bost.Analytic.InternalTensorAmplification

@[expose] public section

noncomputable section
open OAI.LittleFinitistic UniformSpace Completion

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)
    (T : c.E.hilbert.adjointable) (hT : ∀ b, T.val * c.representation b = c.representation b * T.val)

local notation "X" => c.balancedTensor hunit M
local notation "S" => c.separatedTensor hunit M
local notation "Y" => c.completedTensor hunit M


def algebraicSecondAmplification : (X) →ₗ[ℂ] (X) := by
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  let k := BalancedTensor.mk ℂ B M.V c.E.hilbert.V
  let f : M.V →ₗ[ℂ] c.E.hilbert.V →ₗ[ℂ] (X) :=
    { toFun := fun x => (k x).comp T.val.toLinearMap
      map_add' := fun x y => by rw [map_add,LinearMap.add_comp]
      map_smul' := fun z x => by rw [map_smul,LinearMap.smul_comp,RingHom.id_apply] }
  exact BalancedTensor.lift f fun b x y => by
    change k (M.right b x) (T.val y) = k x (T.val (c.representation b y))
    exact (BalancedTensor.balance b x (T.val y)).trans
      (congrArg (k x) (congrArg (fun f : c.E.hilbert.V →L[ℂ] c.E.hilbert.V => f y) (hT b)).symm)

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem algebraicSecondAmplification_tmul (x : M.V) (y : c.E.hilbert.V) :
    c.algebraicSecondAmplification hunit M T hT (c.internalTmul hunit M x y) =
      c.internalTmul hunit M x (T.val y) := rfl

variable (hTstar : star T = T) (hTsq : T*T = T)

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
include hTsq in
private theorem algebraicSecondProjection_square (p : X) :
    c.algebraicSecondAmplification hunit M T hT (c.algebraicSecondAmplification hunit M T hT p) =
      c.algebraicSecondAmplification hunit M T hT p := by
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  induction p using BalancedTensor.induction_on with
  | hz => simp
  | ht x y =>
    change c.algebraicSecondAmplification hunit M T hT (c.algebraicSecondAmplification hunit M T hT (c.internalTmul hunit M x y)) =
      c.algebraicSecondAmplification hunit M T hT (c.internalTmul hunit M x y)
    simp only [c.algebraicSecondAmplification_tmul]
    exact congrArg (c.internalTmul hunit M x) (congrArg (fun r : c.E.hilbert.adjointable => r.val y) hTsq)
  | ha p q hp hq => simp only [map_add,hp,hq]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
include hTstar in
private theorem algebraicSecondProjection_pairing (p q : X) :
    c.internalPairing hunit M (c.algebraicSecondAmplification hunit M T hT p) q =
      c.internalPairing hunit M p (c.algebraicSecondAmplification hunit M T hT q) := by
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  induction p using BalancedTensor.induction_on with
  | hz => simp [internalPairing]
  | ht x y =>
    induction q using BalancedTensor.induction_on with
    | hz =>
      change c.internalPairing hunit M (c.algebraicSecondAmplification hunit M T hT (c.internalTmul hunit M x y)) 0 =
        c.internalPairing hunit M (c.internalTmul hunit M x y) (c.algebraicSecondAmplification hunit M T hT 0)
      simp
    | ht z w =>
      change c.internalPairing hunit M (c.algebraicSecondAmplification hunit M T hT (c.internalTmul hunit M x y))
        (c.internalTmul hunit M z w) = c.internalPairing hunit M (c.internalTmul hunit M x y)
          (c.algebraicSecondAmplification hunit M T hT (c.internalTmul hunit M z w))
      simp only [c.algebraicSecondAmplification_tmul,c.internalPairing_tmul_left,c.internalPairingOn_tmul]
      have hComm := congrArg (fun r : c.E.hilbert.V →L[ℂ] c.E.hilbert.V => r w) (hT (M.inner x z))
      rw [c.E.hilbert.isAdjoint_star T,hTstar]
      exact congrArg (c.E.hilbert.inner y) hComm
    | ha p q hp hq => rw [map_add,c.internalPairing_add_right,c.internalPairing_add_right,hp,hq]
  | ha p q hp hq => rw [map_add,c.internalPairing_add_left,c.internalPairing_add_left,hp,hq]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem internalPairing_sub_left' (p q r : X) :
    c.internalPairing hunit M (p-q) r = c.internalPairing hunit M p r - c.internalPairing hunit M q r := by
  rw [← c.internalPairing_star hunit M r (p-q),c.internalPairing_sub_right,
    star_sub,c.internalPairing_star,c.internalPairing_star]

include hTstar hTsq in
theorem algebraicSecondProjection_norm_le (p : X) :
    ‖(Submodule.Quotient.mk (c.algebraicSecondAmplification hunit M T hT p) : S)‖ ≤
      ‖(Submodule.Quotient.mk p : S)‖ := by
  let k := c.algebraicSecondAmplification hunit M T hT
  let h := c.internalPairing hunit M
  have h₀ := c.internalPairing_nonneg hunit M (p-k p)
  change 0 ≤ h (p-k p) (p-k p) at h₀
  have h₁ : h (k p) p = h (k p) (k p) :=
    (c.algebraicSecondProjection_pairing hunit M T hT hTstar p p).trans
      ((c.algebraicSecondProjection_pairing hunit M T hT hTstar p (k p)).trans
        (congrArg (h p) (c.algebraicSecondProjection_square hunit M T hT hTsq p))).symm
  have h₂ : h p (k p) = h (k p) (k p) :=
    (c.algebraicSecondProjection_pairing hunit M T hT hTstar p p).symm.trans h₁
  have h₃ : h (p-k p) (p-k p) = h p p-h (k p) (k p) := by
    unfold h
    rw [c.internalPairing_sub_left',c.internalPairing_sub_right,c.internalPairing_sub_right]
    change h p p-h p (k p)-(h (k p) p-h (k p) (k p)) = _
    rw [h₁,h₂,sub_self,sub_zero]
  have hOrd : h (k p) (k p) ≤ h p p := sub_nonneg.mp (h₃ ▸ h₀)
  have hNorm (v : X) : ‖(Submodule.Quotient.mk v : S)‖^2 = ‖h v v‖ := by
    refine (CStarModule.norm_sq_eq (A := Cᵐᵒᵖ) (x := (Submodule.Quotient.mk v : S))).trans ?_
    change ‖c.separatedPairing hunit M (Submodule.Quotient.mk v) (Submodule.Quotient.mk v)‖ = _
    rw [c.separatedPairing_mk]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hNorm,hNorm]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hOrd (c.internalPairing_nonneg hunit M _)

def separatedSecondProjection : S →L[ℂ] S := by
  let k := c.algebraicSecondAmplification hunit M T hT
  let Q := c.tensorRadical hunit M
  let L : S →ₗ[ℂ] S := Q.mapQ Q k (fun p hp => by
    change k p ∈ Q
    have h := c.algebraicSecondProjection_norm_le hunit M T hT hTstar hTsq p
    rw [(Submodule.Quotient.mk_eq_zero Q).mpr hp] at h
    exact (Submodule.Quotient.mk_eq_zero Q).mp (norm_le_zero_iff.mp (by simpa only [norm_zero] using h)))
  refine L.mkContinuous 1 (fun p => ?_)
  induction p using Submodule.Quotient.induction_on with
  | _ p =>
    rw [one_mul]
    exact c.algebraicSecondProjection_norm_le hunit M T hT hTstar hTsq p

def completedSecondProjectionOn : (Y) →L[ℂ] (Y) :=
  ((c.tensorInclusion hunit M).comp (c.separatedSecondProjection hunit M T hT hTstar hTsq)).extend
    (c.tensorInclusion hunit M)

@[simp] theorem completedSecondProjectionOn_coe (p : X) :
    c.completedSecondProjectionOn hunit M T hT hTstar hTsq ((Submodule.Quotient.mk p : S) : Y) =
      ((Submodule.Quotient.mk (c.algebraicSecondAmplification hunit M T hT p) : S) : Y) :=
  ContinuousLinearMap.extend_eq _ (c.dense_tensorInclusion hunit M) (c.isUniformInducing_tensorInclusion hunit M) _

theorem completedSecondProjectionOn_creation (x : M.V) (y : c.E.hilbert.V) :
    c.completedSecondProjectionOn hunit M T hT hTstar hTsq (c.tensorCreation hunit M x y) =
      c.tensorCreation hunit M x (T.val y) := by
  rw [c.tensorCreation_tmul,c.completedSecondProjectionOn_coe,c.algebraicSecondAmplification_tmul,c.tensorCreation_tmul]

theorem completedSecondProjectionOn_isAdjoint :
    (c.internalTensorHilbertModule hunit M).IsAdjoint
      (c.completedSecondProjectionOn hunit M T hT hTstar hTsq)
      (c.completedSecondProjectionOn hunit M T hT hTstar hTsq) := by
  let F := c.completedSecondProjectionOn hunit M T hT hTstar hTsq
  let h := c.completedPairing hunit M
  intro p q
  change h (F p) q = h p (F q)
  induction p, q using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq ((h.continuous.comp (F.continuous.comp continuous_fst)).clm_apply continuous_snd)
      ((h.continuous.comp continuous_fst).clm_apply (F.continuous.comp continuous_snd))
  | ih p q =>
    induction p using Submodule.Quotient.induction_on with | _ p =>
    induction q using Submodule.Quotient.induction_on with | _ q =>
    simp only [F,h,c.completedSecondProjectionOn_coe,c.completedPairing_coe,c.separatedPairing_mk,
      c.algebraicSecondProjection_pairing hunit M T hT hTstar]

def completedSecondProjection : (c.internalTensorHilbertModule hunit M).adjointable :=
  ⟨c.completedSecondProjectionOn hunit M T hT hTstar hTsq,
    c.completedSecondProjectionOn hunit M T hT hTstar hTsq,
    c.completedSecondProjectionOn_isAdjoint hunit M T hT hTstar hTsq⟩

theorem completedSecondProjection_isSelfAdjoint : IsSelfAdjoint (c.completedSecondProjection hunit M T hT hTstar hTsq) := by
  apply Subtype.ext
  exact ((c.internalTensorHilbertModule hunit M).isAdjoint_star _).unique
    (c.completedSecondProjectionOn_isAdjoint hunit M T hT hTstar hTsq)

theorem completedSecondProjection_square :
    c.completedSecondProjection hunit M T hT hTstar hTsq * c.completedSecondProjection hunit M T hT hTstar hTsq =
      c.completedSecondProjection hunit M T hT hTstar hTsq := by
  apply Subtype.ext
  apply c.tensorOperator_ext hunit M
  intro x y
  let P := c.completedSecondProjectionOn hunit M T hT hTstar hTsq
  change P (P (c.tensorCreation hunit M x y)) = P (c.tensorCreation hunit M x y)
  simp only [P,c.completedSecondProjectionOn_creation]
  exact congrArg (c.tensorCreation hunit M x) (congrArg (fun a : c.E.hilbert.adjointable => a.val y) hTsq)

end Bost.Analytic.KasparovCycle
