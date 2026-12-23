module

public import Bost.KK.Graded.AutomorphismProductPartition
public import Bost.KK.Graded.ConnectionAnnihilator
public import Bost.Analytic.KasparovEvenPartition

@[expose] public noncomputable section

namespace Bost.KK.Graded

open Bost.Analytic

variable {G A D R : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

def evenPart (Γ : D →⋆ₐ[ℂ] D) (x : D) : D := (1/2:ℂ) • (x+Γ x)

theorem evenPart_fixed (Γ : D →⋆ₐ[ℂ] D) (hΓ : Function.Involutive Γ) (x : D) :
    Γ (evenPart Γ x)=evenPart Γ x := by
  unfold evenPart
  rw [map_smul,map_add,hΓ,add_comm]

theorem evenPart_nonneg (Γ : D →⋆ₐ[ℂ] D) {x : D} (hx : 0 ≤ x) :
    0≤evenPart Γ x := by
  have hp := add_nonneg hx (starAlgHom_preserves_nonneg Γ hx)
  obtain ⟨a,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr
  refine ⟨(Real.sqrt (1/2:ℝ):ℂ) • a,?_⟩
  unfold evenPart
  rw [ha,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_smul,
    ← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤1/2)]
  norm_num

omit [PartialOrder R] [StarOrderedRing R] in
theorem evenPart_commute (Γ : R →⋆ₐ[ℂ] R) (n x : R) (s : Bool)
    (hx : Γ x=gradedSign s x) (h : Commute n x) : Commute (evenPart Γ n) x := by
  have h' := congrArg Γ h.eq
  rw [map_mul,map_mul,hx] at h'
  have h₁ : Commute (Γ n) x := by
    cases s <;> simpa [gradedSign,Commute,SemiconjBy] using h'
  unfold evenPart
  exact (h.add_left h₁).smul_left _

omit [PartialOrder R] [StarOrderedRing R] in
theorem evenPart_mul_zero (Γ : R →⋆ₐ[ℂ] R) (n x : R) (s : Bool)
    (hx : Γ x=gradedSign s x) (h : n*x=0) : evenPart Γ n*x=0 := by
  have h' := congrArg Γ h
  rw [map_mul,map_zero,hx] at h'
  have h₁ : Γ n*x=0 := by cases s <;> simpa [gradedSign] using h'
  unfold evenPart
  rw [smul_mul_assoc,add_mul,h,h₁,add_zero,smul_zero]

variable (τ : G → D →⋆ₐ[ℂ] D) (q : D →⋆ₐ[ℂ] R)
    (Γ : D →⋆ₐ[ℂ] D) (Γ' : R →⋆ₐ[ℂ] R)
    (P Q : D) (π : A → D) (K : Set D)
    (hΓ : Function.Involutive Γ) (hΓq : ∀ x, q (Γ x)=Γ' (q x))
    (hΓg : ∀ g x, τ g (Γ x)=Γ (τ g x))

include Γ' hΓ hΓq hΓg in
theorem evenPartition (m n : D) (hm : 0 ≤ m) (hn : 0 ≤ n) (hOne : m+n=1)
    (hmEq : ∀ g, q (τ g m)=q m) (hnEq : ∀ g, q (τ g n)=q n)
    (hK : ∀ k ∈ K, q m*q k=0) (hShift : ∀ k ∈ K, Γ k∈K)
    (hP : Γ P=-P) (hQ : Γ Q=-Q) (hπ : ∀ a, Γ (π a)=π a)
    (hCommP : Commute (q n) (q P)) (hCommQ : Commute (q n) (q Q))
    (hCommπ : ∀ a, Commute (q n) (q (π a)))
    (hPComm : ∀ a, ∃ k ∈ K, P*π a-π a*P=k)
    (hPSq : ∀ a, ∃ k ∈ K, (P*P-1)*π a=k)
    (hPEq : ∀ g a, ∃ k ∈ K, (τ g P-P)*π a=k)
    (hQComm : ∀ a, q n*q (Q*π a-π a*Q)=0)
    (hQSq : q n*q (Q*Q-1)=0)
    (hMixed : q n*q (P*Q+Q*P)=0)
    (hQEq : ∀ g, q n*q (τ g Q-Q)=0) :
    ∃ w : AutomorphismProductPartition (fun g => (τ g : D → D)) q Γ P Q π K,
      w.m=evenPart Γ m ∧ w.n=evenPart Γ n := by
  let u := evenPart Γ m
  let v := evenPart Γ n
  have hsum : u+v=1 := by
    unfold u v evenPart
    rw [← smul_add,show m+Γ m+(n+Γ n)=m+n+(Γ m+Γ n) by abel,←map_add,hOne,map_one]
    module
  have hmap (x : D) : q (evenPart Γ x)=evenPart Γ' (q x) := by
    unfold evenPart
    rw [map_smul,map_add,hΓq]
  have hK' (k : D) (hk : k∈K) : q u*q k=0 := by
    have hz := congrArg Γ' (hK (Γ k) (hShift k hk))
    rw [map_mul,map_zero,←hΓq,←hΓq,hΓ k] at hz
    change q (evenPart Γ m)*q k=0
    rw [hmap,evenPart,smul_mul_assoc,add_mul,hK k hk,← hΓq m, hz,add_zero,smul_zero]
  have hEq (x : D) (g : G) (hx : q (τ g x)=q x) :
      q (τ g (evenPart Γ x))=q (evenPart Γ x) := by
    calc
      q (τ g (evenPart Γ x)) = q (evenPart Γ (τ g x)) := by
        unfold evenPart
        simp only [map_smul,map_add,hΓg]
      _ = evenPart Γ' (q (τ g x)) := hmap _
      _ = q (evenPart Γ x) := (congrArg (evenPart Γ') hx).trans (hmap x).symm
  have hComm (x : D) (s : Bool) (hx : Γ x=gradedSign s x) (hnx : Commute (q n) (q x)) :
      Commute (q v) (q x) := by
    rw [show q v=evenPart Γ' (q n) from hmap n]
    apply evenPart_commute _ _ _ s _ hnx
    cases s <;> simpa only [gradedSign,ite_true,ite_false,Bool.false_eq_true,map_neg] using (hΓq x).symm.trans (congrArg q hx)
  have hL (x : D) (hx : Commute (q v) (q x)) : Commute (q u) (q x) := by
    have he : q u=1-q v := eq_sub_of_add_eq (by rw [← map_add,hsum,map_one])
    rw [he]
    exact (Commute.one_left _).sub_left hx
  have hvP := hComm P true hP hCommP
  have hvQ := hComm Q true hQ hCommQ
  have hvπ (a : A) := hComm (π a) false (hπ a) (hCommπ a)
  have hB (x : D) (s : Bool) (hx : Γ x=gradedSign s x) (hnx : q n*q x=0) :
      q v*q x=0 := by
    rw [show q v=evenPart Γ' (q n) from hmap n]
    apply evenPart_mul_zero _ _ _ s _ hnx
    cases s <;> simpa only [gradedSign,ite_true,ite_false,Bool.false_eq_true,map_neg] using (hΓq x).symm.trans (congrArg q hx)
  have hSq : Γ (Q*Q-1)=Q*Q-1 := by rw [map_sub,map_mul,map_one,hQ,neg_mul_neg]
  have hMix : Γ (P*Q+Q*P)=P*Q+Q*P := by rw [map_add,map_mul,map_mul,hP,hQ,neg_mul_neg,neg_mul_neg]
  refine ⟨{
    m := u
    n := v
    m_nonneg := evenPart_nonneg Γ hm
    n_nonneg := evenPart_nonneg Γ hn
    sum_eq_one := hsum
    m_grade := evenPart_fixed Γ hΓ m
    n_grade := evenPart_fixed Γ hΓ n
    m_first := hL _ hvP
    n_first := hvP
    m_second := hL _ hvQ
    n_second := hvQ
    m_left := fun a => hL _ (hvπ a)
    n_left := hvπ
    m_equivariant := fun g => hEq m g (hmEq g)
    n_equivariant := fun g => hEq n g (hnEq g)
    first_commutator := fun a => ?_
    second_commutator := fun a => ?_
    first_square := fun a => ?_
    second_square := fun a => ?_
    mixed_anticommutator := by simpa only [map_mul,map_add] using hB _ false hMix hMixed
    first_equivariance := fun g a => ?_
    second_equivariance := fun g a => ?_
    m_amplifiedCompact := hK'},rfl,rfl⟩
  · obtain ⟨k,hk,he⟩ := hPComm a
    simpa only [map_mul,map_sub] using (congrArg (fun x => q u*q x) he).trans (hK' k hk)
  · have hOdd : Γ (Q*π a-π a*Q)=-(Q*π a-π a*Q) := by
      rw [map_sub,map_mul,map_mul,hQ,hπ,neg_mul,mul_neg]; abel
    simpa only [map_mul,map_sub] using hB _ true hOdd (hQComm a)
  · obtain ⟨k,hk,he⟩ := hPSq a
    simpa only [map_mul,map_sub,map_one] using (congrArg (fun x => q u*q x) he).trans (hK' k hk)
  · have h := hB _ false hSq hQSq
    simpa only [map_sub,map_mul,map_one,mul_assoc,zero_mul] using congrArg (·*q (π a)) h
  · obtain ⟨k,hk,he⟩ := hPEq g a
    simpa only [map_mul,map_sub] using (congrArg (fun x => q u*q x) he).trans (hK' k hk)
  · have hOdd : Γ (τ g Q-Q)=-(τ g Q-Q) := by
      rw [map_sub,←hΓg,hQ,map_neg]; abel
    have h := hB _ true hOdd (hQEq g)
    simpa only [map_sub,mul_assoc,zero_mul] using congrArg (·*q (π a)) h

end Bost.KK.Graded
