module

public import Bost.Almost.CliffordFibre
public import Bost.Almost.CliffordRelations

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Lafforgue
open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

section Algebra

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

private def gradedCommutant (P : R) (γ : R ≃⋆ₐ[ℂ] R) (hγ : Function.Involutive γ)
    (hP : γ P = -P) (hStar : star P = -P) : StarSubalgebra ℂ R where
  carrier := {a | P*a = γ a*P}
  zero_mem' := by change P*0=γ 0*P; simp
  one_mem' := by change P*1=γ 1*P; simp
  add_mem' := by
    intro a b ha hb
    change P*a=γ a*P at ha
    change P*b=γ b*P at hb
    change P*(a+b)=γ (a+b)*P
    rw [mul_add,map_add,add_mul,ha,hb]
  mul_mem' := by
    intro a b ha hb
    change P*a=γ a*P at ha
    change P*b=γ b*P at hb
    change P*(a*b)=γ (a*b)*P
    rw [← mul_assoc,ha,mul_assoc,hb,← mul_assoc,map_mul]
  algebraMap_mem' := by
    intro r
    change P*algebraMap ℂ R r=γ (algebraMap ℂ R r)*P
    rw [AlgHomClass.commutes,Algebra.commutes]
  star_mem' := by
    intro a ha
    change P*star a = γ (star a)*P
    change P*a=γ a*P at ha
    have h1 := congrArg γ ha
    rw [map_mul,map_mul,hγ,hP,neg_mul,mul_neg,neg_inj] at h1
    have h2 := congrArg star h1
    rw [star_mul,star_mul,hStar,← map_star,mul_neg,neg_mul,neg_inj] at h2
    exact h2.symm

private theorem star_sub_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) : star (A-star A)=-(A-star A) := by
  rw [star_sub,star_star,neg_sub]

private theorem grade_sub_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (γ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (A : H →L[ℂ] H) (h : γ A = -A) :
    γ (A-star A)=-(A-star A) := by
  rw [map_sub,map_star,h,star_neg,neg_sub_neg,neg_sub]

end Algebra

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def principalClifford (v : V) : Lam V →L[ℂ] Lam V := extC v - star (extC v)

private theorem principalClifford_mul_cliff (v w : V) :
    principalClifford v * cliff w = -(cliff w * principalClifford v) := by
  have h := principal_clifford_anticommute v w
  exact eq_neg_of_add_eq_zero_left h

private theorem lamGrading_conj_involutive :
    Function.Involutive (lamGrading V).conjStarAlgEquiv := by
  intro a
  have h : (lamGrading V).trans (lamGrading V) = LinearIsometryEquiv.refl ℂ (Lam V) :=
    LinearIsometryEquiv.ext lamGrading_square
  change ((lamGrading V).conjStarAlgEquiv.trans (lamGrading V).conjStarAlgEquiv) a = a
  rw [← LinearIsometryEquiv.conjStarAlgEquiv_trans,h,LinearIsometryEquiv.conjStarAlgEquiv_refl]
  rfl

private theorem principalClifford_mul_cliff_graded (v w : V) :
    principalClifford v * cliff w = (lamGrading V).conjStarAlgEquiv (cliff w) * principalClifford v := by
  rw [lamGrading_conj_cliff,neg_mul]
  exact principalClifford_mul_cliff v w

private theorem principalClifford_grade (v : V) :
    (lamGrading V).conjStarAlgEquiv (principalClifford v) = -principalClifford v :=
  grade_sub_self (H := Lam V) (lamGrading V).conjStarAlgEquiv (extC v) (lamGrading_conj_extC v)

private theorem principalClifford_star (v : V) : star (principalClifford v) = -principalClifford v :=
  star_sub_self (H := Lam V) (extC v)

private theorem principalClifford_graded_range (v : V) (T : Lam V →L[ℂ] Lam V)
    (hT : T ∈ Set.range (cliff (W := V))) :
    principalClifford v * T = (lamGrading V).conjStarAlgEquiv T * principalClifford v := by
  obtain ⟨w,hw⟩ := hT
  rw [← hw]
  exact principalClifford_mul_cliff_graded v w

private def principalCliffordCommutant (v : V) : StarSubalgebra ℂ (Lam V →L[ℂ] Lam V) :=
  gradedCommutant (principalClifford v) (lamGrading V).conjStarAlgEquiv
    lamGrading_conj_involutive (principalClifford_grade v) (principalClifford_star v)

private theorem clAlg_le_principalCliffordCommutant (v : V) : ClAlg V ≤ principalCliffordCommutant v := by
  apply StarAlgebra.adjoin_le
  intro T hT
  exact principalClifford_graded_range v T hT

private theorem principalClifford_graded_ambient (v : V) (T : Lam V →L[ℂ] Lam V) (hT : T ∈ ClAlg V) :
    principalClifford v * T = (lamGrading V).conjStarAlgEquiv T * principalClifford v := by
  have h : T ∈ principalCliffordCommutant v := clAlg_le_principalCliffordCommutant v hT
  exact h

theorem principalClifford_graded (v : V) (a : CliffordFibre V) :
    principalClifford v * a.val = (cliffordGrade V a).val * principalClifford v :=
  principalClifford_graded_ambient v a.val a.property

theorem principalClifford_graded_of_eq (p : Lam V →L[ℂ] Lam V) (v : V) (a : CliffordFibre V)
    (h : p = extC v) : (p-star p)*a.val = (cliffordGrade V a).val*(p-star p) := by
  subst p
  exact principalClifford_graded v a

end Bost.Lafforgue.Dirac
