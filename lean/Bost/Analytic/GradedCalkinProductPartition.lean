module

public import Bost.Analytic.KasparovProductCalkin

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic

structure GradedCalkinProductPartition {G A D R : Type*} [CStarAlgebra D] [PartialOrder D]
    [CStarAlgebra R] (τ : G → D → D) (q : D →⋆ₐ[ℂ] R) (Γ P Q : D) (π : A → D) (K : Set D) where
  m : D
  n : D
  m_nonneg : 0 ≤ m
  n_nonneg : 0 ≤ n
  sum_eq_one : m+n=1
  m_grade : Commute m Γ
  n_grade : Commute n Γ
  m_first : Commute (q m) (q P)
  n_first : Commute (q n) (q P)
  m_second : Commute (q m) (q Q)
  n_second : Commute (q n) (q Q)
  m_left (a : A) : Commute (q m) (q (π a))
  n_left (a : A) : Commute (q n) (q (π a))
  first_commutator (a : A) : q m*(q P*q (π a)-q (π a)*q P) = 0
  second_commutator (a : A) : q n*(q Q*q (π a)-q (π a)*q Q) = 0
  first_square (a : A) : q m*((q P*q P-1)*q (π a)) = 0
  second_square (a : A) : q n*((q Q*q Q-1)*q (π a)) = 0
  mixed_anticommutator : q n*(q P*q Q+q Q*q P) = 0
  m_equivariant (g : G) : q (τ g m) = q m
  n_equivariant (g : G) : q (τ g n) = q n
  first_equivariance (g : G) (a : A) : q m*((q (τ g P)-q P)*q (π a))=0
  second_equivariance (g : G) (a : A) : q n*((q (τ g Q)-q Q)*q (π a))=0
  m_amplifiedCompact (x : D) (hx : x ∈ K) : q m*q x = 0

end Bost.Analytic

namespace Bost.Analytic.GradedCalkinProductPartition

variable {G A D R : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {τ : G → D → D} {q : D →⋆ₐ[ℂ] R} {Γ P Q : D} {π : A → D} {K : Set D}
    (w : GradedCalkinProductPartition τ q Γ P Q π K)

local notation "half" => ((1/2 : ℝ) : ℂ)

def rawOperator : D := kasparovProductOperator w.m w.n P Q

def operator : D := half • (w.rawOperator+star w.rawOperator)

omit [PartialOrder R] [StarOrderedRing R] in
theorem operator_selfAdjoint : IsSelfAdjoint w.operator := by
  show star w.operator=w.operator
  rw [operator,star_smul,Complex.star_def,Complex.conj_ofReal,star_add,star_star,add_comm]

theorem operator_quotient_eq_raw (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) : q w.operator=q w.rawOperator := by
  have h : IsSelfAdjoint (q w.rawOperator) := by
    unfold rawOperator
    rw [map_kasparovProductOperator q w.m_nonneg w.n_nonneg]
    exact kasparovProductOperator_selfAdjoint (starAlgHom_preserves_nonneg q w.m_nonneg)
      (starAlgHom_preserves_nonneg q w.n_nonneg) (hP.map q) (hQ.map q) w.m_first w.n_second
  rw [operator,map_smul,map_add,map_star,h.star_eq,← two_smul ℂ,smul_smul,show half*(2 : ℂ)=1 by norm_num,one_smul]

theorem operator_quotient (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) :
    q w.operator=kasparovProductOperator (q w.m) (q w.n) (q P) (q Q) :=
  (w.operator_quotient_eq_raw hP hQ).trans (map_kasparovProductOperator q w.m_nonneg w.n_nonneg P Q)

omit [PartialOrder R] [StarOrderedRing R] in
theorem operator_odd (hΓ : IsSelfAdjoint Γ) (hP : Γ*P=-(P*Γ)) (hQ : Γ*Q=-(Q*Γ)) :
    Γ*w.operator=-(w.operator*Γ) := by
  have h : Γ*w.rawOperator=-(w.rawOperator*Γ) :=
    kasparovProductOperator_odd w.m_nonneg w.n_nonneg w.m_grade w.n_grade hP hQ
  have he := congrArg star h
  rw [star_mul,star_neg,star_mul,hΓ.star_eq] at he
  have hs : Γ*star w.rawOperator=-(star w.rawOperator*Γ) := by rw [he,neg_neg]
  rw [operator,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,h,hs,← smul_neg]
  abel_nf

theorem operator_quotient_commutator (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (a : A) :
    q (w.operator*π a-π a*w.operator)=0 := by
  rw [map_sub,map_mul,map_mul,w.operator_quotient hP hQ]
  exact sub_eq_zero.mpr (kasparovProductOperator_commute (starAlgHom_preserves_nonneg q w.m_nonneg)
    (starAlgHom_preserves_nonneg q w.n_nonneg) (w.m_left a) (w.n_left a)
    (w.first_commutator a) (w.second_commutator a)).eq

theorem operator_quotient_square (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (a : A) :
    q ((w.operator*w.operator-1)*π a)=0 := by
  have hsum : q w.m + q w.n = 1 := by rw [← map_add,w.sum_eq_one,map_one]
  rw [map_mul,map_sub,map_mul,map_one,w.operator_quotient hP hQ]
  exact kasparovProductOperator_square_local (starAlgHom_preserves_nonneg q w.m_nonneg)
    (starAlgHom_preserves_nonneg q w.n_nonneg) hsum w.m_first w.m_second w.n_first w.n_second
    w.mixed_anticommutator (w.first_square a) (w.second_square a)

theorem operator_quotient_equivariance (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (g : G)
    (τ' : R →⋆ₐ[ℂ] R) (hτ' : ∀ z, τ' (q z)=q (τ g z)) (a : A) :
    q ((τ g w.operator-w.operator)*π a)=0 := by
  have he : q (τ g w.operator)=kasparovProductOperator (q w.m) (q w.n) (q (τ g P)) (q (τ g Q)) := by
    rw [← hτ',w.operator_quotient hP hQ,
      map_kasparovProductOperator τ' (starAlgHom_preserves_nonneg q w.m_nonneg)
        (starAlgHom_preserves_nonneg q w.n_nonneg),hτ',hτ',hτ',hτ',w.m_equivariant g,w.n_equivariant g]
  rw [map_mul,map_sub,he,w.operator_quotient hP hQ]
  exact kasparovProductOperator_local_eq (starAlgHom_preserves_nonneg q w.m_nonneg)
    (starAlgHom_preserves_nonneg q w.n_nonneg) (w.first_equivariance g a) (w.second_equivariance g a)

theorem operator_quotient_positive (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (a : A) :
    0 ≤ q (star (π a)*(P*w.operator+w.operator*P)*π a) := by
  simp only [map_mul,map_add,map_star,w.operator_quotient hP hQ]
  exact kasparovProductOperator_positive (starAlgHom_preserves_nonneg q w.m_nonneg)
    (starAlgHom_preserves_nonneg q w.n_nonneg) (hP.map q) w.m_first w.n_first w.mixed_anticommutator

end Bost.Analytic.GradedCalkinProductPartition
