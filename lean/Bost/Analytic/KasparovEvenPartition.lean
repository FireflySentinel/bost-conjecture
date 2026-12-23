module

public import Bost.Analytic.KasparovConnectionAnnihilator
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

def gradingEvenPart (Γ x : D) : D := (1/2 : ℝ) • (x+Γ*x*Γ)

theorem gradingEvenPart_nonneg {Γ x : D} (hΓ : IsSelfAdjoint Γ) (hx : 0 ≤ x) :
    0 ≤ gradingEvenPart Γ x := by
  unfold gradingEvenPart
  have h := star_right_conjugate_nonneg hx (c := Γ)
  rw [hΓ.star_eq] at h
  exact smul_nonneg (by norm_num) (add_nonneg hx h)

omit [PartialOrder D] [StarOrderedRing D] in
theorem gradingEvenPart_commute (Γ x : D) (hΓ : Γ*Γ=1) : Commute (gradingEvenPart Γ x) Γ := by
  unfold gradingEvenPart
  show ((1/2 : ℝ) • (x+Γ*x*Γ))*Γ = Γ*((1/2 : ℝ) • (x+Γ*x*Γ))
  have hL : Γ*x*Γ*Γ=Γ*x := by rw [mul_assoc (Γ*x),hΓ,mul_one]
  have hR : Γ*(Γ*x*Γ)=x*Γ := by rw [← mul_assoc,← mul_assoc,hΓ,one_mul]
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,hL,hR,add_comm]

omit [PartialOrder D] [StarOrderedRing D] in
theorem gradingEvenPart_add (Γ x y : D) : gradingEvenPart Γ (x+y)=gradingEvenPart Γ x+gradingEvenPart Γ y := by
  unfold gradingEvenPart
  rw [← smul_add,mul_add,add_mul]
  congr 1
  abel

omit [PartialOrder D] [StarOrderedRing D] in
theorem gradingEvenPart_one (Γ : D) (hΓ : Γ*Γ=1) : gradingEvenPart Γ 1=1 := by
  unfold gradingEvenPart
  rw [mul_one,hΓ,← two_smul ℝ,smul_smul,show (1/2 : ℝ)*2=1 by norm_num,one_smul]

variable {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

omit [PartialOrder D] [StarOrderedRing D] [PartialOrder R] [StarOrderedRing R] in
theorem map_gradingEvenPart (φ : D →⋆ₐ[ℂ] R) (Γ x : D) :
    φ (gradingEvenPart Γ x)=gradingEvenPart (φ Γ) (φ x) := by
  let f := φ.toAlgHom.toLinearMap.restrictScalars ℝ
  change f ((1/2 : ℝ) • (x+Γ*x*Γ))=(1/2 : ℝ) • (φ x+φ Γ*φ x*φ Γ)
  rw [map_smul]
  change (1/2 : ℝ) • φ (x+Γ*x*Γ)=(1/2 : ℝ) • (φ x+φ Γ*φ x*φ Γ)
  rw [map_add,map_mul,map_mul]

omit [PartialOrder D] [StarOrderedRing D] in
theorem gradingEvenPart_mul_eq_zero {Γ x y : D} (s : Bool) (hy : Γ*y=gradedSign s (y*Γ))
    (hxy : x*y=0) : gradingEvenPart Γ x*y=0 := by
  have h : (Γ*x*Γ)*y=0 := by
    rw [mul_assoc,hy]
    cases s with
    | false => simp only [gradedSign,ite_false,Bool.false_eq_true,← mul_assoc, mul_assoc Γ x,hxy,mul_zero,zero_mul]
    | true =>
      simp only [gradedSign,ite_true,mul_neg,← mul_assoc, mul_assoc Γ x,hxy,mul_zero,zero_mul,neg_zero]
  rw [gradingEvenPart,smul_mul_assoc,add_mul,hxy,h,add_zero,smul_zero]

omit [PartialOrder D] [StarOrderedRing D] in
theorem gradingEvenPart_commutesWith {Γ x y : D} (s : Bool)
    (hy : Γ*y=gradedSign s (y*Γ)) (hxy : Commute x y) : Commute (gradingEvenPart Γ x) y := by
  have h : Commute (Γ*x*Γ) y := by
    have hy' : y*Γ=gradedSign s (Γ*y) := by cases s <;> simp_all [gradedSign]
    show Γ*x*Γ*y=y*(Γ*x*Γ)
    have he : Γ*x*(y*Γ)=(Γ*y)*x*Γ := by
      rw [show Γ*x*(y*Γ)=Γ*(x*y)*Γ by noncomm_ring,hxy.eq]
      noncomm_ring
    calc
      _ = Γ*x*(Γ*y) := mul_assoc _ _ _
      _ = Γ*x*gradedSign s (y*Γ) := congrArg (Γ*x*·) hy
      _ = gradedSign s (Γ*x*(y*Γ)) := by cases s <;> simp [gradedSign]
      _ = gradedSign s ((Γ*y)*x*Γ) := congrArg (gradedSign s) he
      _ = (gradedSign s (Γ*y))*x*Γ := by cases s <;> simp [gradedSign]
      _ = (y*Γ)*x*Γ := congrArg (·*x*Γ) hy'.symm
      _ = _ := by noncomm_ring
  show gradingEvenPart Γ x*y=y*gradingEvenPart Γ x
  rw [gradingEvenPart,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,hxy.eq,h.eq]

end Bost.Analytic
