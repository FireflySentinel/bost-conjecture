module

public import Bost.Analytic.GradedCalkinProductPartition
public import Bost.Analytic.KasparovEvenPartition

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic

variable {G A D R : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

variable (τ : G → D →⋆ₐ[ℂ] D) (q : D →⋆ₐ[ℂ] R)
    (Γ P Q : D) (π : A → D) (K : Set D)

omit [PartialOrder R] [StarOrderedRing R] in
theorem evenPartitionOfWeights (m n : D) (hm : 0≤m) (hn : 0≤n) (hOne : m+n=1)
    (hΓ : IsSelfAdjoint Γ) (hΓ₂ : Γ*Γ=1)
    (hΓg : ∀ g, τ g Γ=Γ)
    (hmEq : ∀ g, q (τ g m)=q m) (hnEq : ∀ g, q (τ g n)=q n)
    (hK : ∀ k ∈ K, q m*q k=0)
    (hShift : ∀ k ∈ K, ∃ k' ∈ K, Γ*k=k'*Γ)
    (hP : Γ*P=-(P*Γ)) (hQ : Γ*Q=-(Q*Γ)) (hπ : ∀ a, Γ*π a=π a*Γ)
    (hCommP : Commute (q n) (q P)) (hCommQ : Commute (q n) (q Q))
    (hCommπ : ∀ a, Commute (q n) (q (π a)))
    (hPComm : ∀ a, ∃ k ∈ K, P*π a-π a*P=k)
    (hPSq : ∀ a, ∃ k ∈ K, (P*P-1)*π a=k)
    (hPEq : ∀ g a, ∃ k ∈ K, (τ g P-P)*π a=k)
    (hQComm : ∀ a, q n*q (Q*π a-π a*Q)=0)
    (hQSq : q n*q (Q*Q-1)=0)
    (hMixed : q n*q (P*Q+Q*P)=0)
    (hQEq : ∀ g, q n*q (τ g Q-Q)=0) :
    ∃ w : GradedCalkinProductPartition (fun g => (τ g : D → D)) q Γ P Q π K,
      w.m=gradingEvenPart Γ m ∧ w.n=gradingEvenPart Γ n := by
  let u := gradingEvenPart Γ m
  let v := gradingEvenPart Γ n
  have hsum : u+v=1 := by
    change gradingEvenPart Γ m+gradingEvenPart Γ n=1
    rw [← gradingEvenPart_add,hOne,gradingEvenPart_one _ hΓ₂]
  have hK' (k : D) (hk : k ∈ K) : q u*q k=0 := by
    obtain ⟨k',hk',he⟩ := hShift k hk
    have he' : q Γ*q k=q k'*q Γ := by simpa only [map_mul] using congrArg q he
    have hProd : (q Γ*q m*q Γ)*q k=0 := by
      calc
        _ = (q Γ*q m)*(q Γ*q k) := mul_assoc _ _ _
        _ = (q Γ*(q m*q k'))*q Γ := by rw [he']; noncomm_ring
        _ = _ := by rw [hK k' hk',mul_zero,zero_mul]
    change q (gradingEvenPart Γ m)*q k=0
    rw [map_gradingEvenPart,gradingEvenPart,smul_mul_assoc,add_mul,hK k hk,hProd,add_zero,smul_zero]
  have hEq' (x : D) (g : G) (hx : q (τ g x)=q x) :
      q (τ g (gradingEvenPart Γ x))=q (gradingEvenPart Γ x) := by
    rw [map_gradingEvenPart,hΓg,map_gradingEvenPart,map_gradingEvenPart,hx]
  have hComm (x : D) (s : Bool) (hx : Γ*x=Analytic.gradedSign s (x*Γ)) (hnx : Commute (q n) (q x)) :
      Commute (q v) (q x) := by
    have hx' : q Γ*q x=Analytic.gradedSign s (q x*q Γ) := by
      cases s <;> simpa only [Analytic.gradedSign,ite_true,ite_false,Bool.false_eq_true,map_mul,map_neg] using congrArg q hx
    change Commute (q (gradingEvenPart Γ n)) (q x)
    rw [map_gradingEvenPart]
    exact gradingEvenPart_commutesWith s hx' hnx
  have hL (x : D) (hx : Commute (q v) (q x)) : Commute (q u) (q x) := by
    have he : q u=1-q v := eq_sub_of_add_eq (by rw [← map_add,hsum,map_one])
    rw [he]
    exact (Commute.one_left _).sub_left hx
  have hvP : Commute (q v) (q P) := hComm P true hP hCommP
  have hvQ : Commute (q v) (q Q) := hComm Q true hQ hCommQ
  have hvπ (a : A) : Commute (q v) (q (π a)) := hComm (π a) false (hπ a) (hCommπ a)
  have hB (x : D) (s : Bool) (hx : Γ*x=Analytic.gradedSign s (x*Γ)) (hnx : q n*q x=0) :
      q v*q x=0 := by
    have hx' : q Γ*q x=Analytic.gradedSign s (q x*q Γ) := by
      cases s <;> simpa only [Analytic.gradedSign,ite_true,ite_false,Bool.false_eq_true,map_mul,map_neg] using congrArg q hx
    change q (gradingEvenPart Γ n)*q x=0
    rw [map_gradingEvenPart]
    exact gradingEvenPart_mul_eq_zero s hx' hnx
  have hOddEven (x y : D) (hx : Γ*x=-(x*Γ)) (hy : Γ*y=y*Γ) :
      Γ*(x*y-y*x)=-((x*y-y*x)*Γ) := by
    calc
      _ = (Γ*x)*y-(Γ*y)*x := by noncomm_ring
      _ = -(x*(Γ*y))-y*(Γ*x) := by rw [hx,hy,neg_mul,mul_assoc,mul_assoc y,hy,hx]
      _ = _ := by rw [hx,hy,mul_neg]; noncomm_ring
  have hProd (x y : D) (hx : Γ*x=-(x*Γ)) (hy : Γ*y=-(y*Γ)) :
      Γ*(x*y)=(x*y)*Γ := by rw [← mul_assoc,hx,neg_mul,mul_assoc,hy,mul_neg,neg_neg,← mul_assoc]
  have hSq : Γ*(Q*Q-1)=(Q*Q-1)*Γ := by rw [mul_sub,sub_mul,hProd Q Q hQ hQ,mul_one,one_mul]
  have hMix : Γ*(P*Q+Q*P)=(P*Q+Q*P)*Γ := by rw [mul_add,add_mul,hProd P Q hP hQ,hProd Q P hQ hP]
  refine ⟨{
    m := u
    n := v
    m_nonneg := gradingEvenPart_nonneg hΓ hm
    n_nonneg := gradingEvenPart_nonneg hΓ hn
    sum_eq_one := hsum
    m_grade := gradingEvenPart_commute _ _ hΓ₂
    n_grade := gradingEvenPart_commute _ _ hΓ₂
    m_first := hL _ hvP
    n_first := hvP
    m_second := hL _ hvQ
    n_second := hvQ
    m_left := fun a => hL _ (hvπ a)
    n_left := hvπ
    m_equivariant := fun g => hEq' m g (hmEq g)
    n_equivariant := fun g => hEq' n g (hnEq g)
    first_commutator := fun a => ?_
    second_commutator := fun a => ?_
    first_square := fun a => ?_
    second_square := fun a => ?_
    mixed_anticommutator := by simpa only [map_mul,map_add] using hB _ false hMix hMixed
    first_equivariance := fun g a => ?_
    second_equivariance := fun g a => ?_
    m_amplifiedCompact := hK'},rfl,rfl⟩
  · obtain ⟨k,hk,he⟩ := hPComm a
    have h := (congrArg (fun x => q u*q x) he).trans (hK' k hk)
    simpa only [map_mul,map_sub] using h
  · simpa only [map_mul,map_sub] using hB _ true (hOddEven Q (π a) hQ (hπ a)) (hQComm a)
  · obtain ⟨k,hk,he⟩ := hPSq a
    have h := (congrArg (fun x => q u*q x) he).trans (hK' k hk)
    simpa only [map_mul,map_sub,map_one] using h
  · have h := hB _ false hSq hQSq
    have h' := congrArg (·*q (π a)) h
    simpa only [map_sub,map_mul,map_one,mul_assoc,zero_mul] using h'
  · obtain ⟨k,hk,he⟩ := hPEq g a
    have h := (congrArg (fun x => q u*q x) he).trans (hK' k hk)
    simpa only [map_mul,map_sub] using h
  · have he : Γ*(τ g Q)= -((τ g Q)*Γ) := by
      simpa only [map_mul,map_neg,hΓg] using congrArg (τ g) hQ
    have ho : Γ*(τ g Q-Q)=-( (τ g Q-Q)*Γ) := by rw [mul_sub,sub_mul,he,hQ]; abel
    have hh := hB _ true ho (hQEq g)
    have h' := congrArg (·*q (π a)) hh
    simpa only [map_sub,mul_assoc,zero_mul] using h'

end Bost.KK.Existence
