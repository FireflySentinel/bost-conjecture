module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

def kasparovProductOperator (m n P Q : D) : D :=
  CFC.sqrt m * P + CFC.sqrt n * Q

private theorem commute_sqrt_left {m P : D} (hm : 0 ≤ m) (h : Commute m P) :
    Commute (CFC.sqrt m) P := by
  rw [CFC.sqrt_eq_real_sqrt m hm,cfcₙ_eq_cfc (hf0 := by simp)]
  exact h.cfc_real _

theorem sqrt_mul_eq_zero_of_mul_eq_zero {m z : D} (hm : 0 ≤ m) (h : m*z=0) :
    CFC.sqrt m*z=0 := by
  let r := CFC.sqrt m
  have hr : star r=r := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg m)).star_eq
  have hrsq : r*r=m := CFC.sqrt_mul_sqrt_self m hm
  apply star_mul_self_eq_zero.mp
  change star (r*z)*(r*z)=0
  calc
    _ = star z*((r*r)*z) := by rw [star_mul,hr]; simp only [mul_assoc]
    _ = 0 := by rw [hrsq,h,mul_zero]

theorem sqrt_sub_one_mul_eq_zero_of_sub_one_mul_eq_zero {n z : D} (hn : 0 ≤ n)
    (h : (n-1)*z=0) : (CFC.sqrt n-1)*z=0 := by
  let s := CFC.sqrt n
  have hSq : s*s=n := CFC.sqrt_mul_sqrt_self n hn
  have hS : 1 ≤ 1+s := le_add_of_nonneg_right (CFC.sqrt_nonneg n)
  obtain ⟨u,hu⟩ := CStarAlgebra.isUnit_of_le 1 hS
  have hProd : (1+s)*((s-1)*z)=0 := calc
    _ = (s*s-1)*z := by noncomm_ring
    _ = 0 := by rw [hSq,h]
  have hInv : (↑u⁻¹ : D)*(1+s)=1 := by rw [← hu,Units.inv_mul]
  calc
    _ = ((↑u⁻¹ : D)*(1+s))*((s-1)*z) := by rw [hInv,one_mul]
    _ = 0 := by rw [mul_assoc,hProd,mul_zero]

theorem kasparovProductOperator_selfAdjoint {m n P Q : D}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (hMP : Commute m P) (hNQ : Commute n Q) :
    IsSelfAdjoint (kasparovProductOperator m n P Q) := by
  show star (kasparovProductOperator m n P Q) = _
  unfold kasparovProductOperator
  rw [star_add,star_mul,star_mul,hP.star_eq,hQ.star_eq,
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg m)).star_eq,
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg n)).star_eq,
    (commute_sqrt_left hm hMP).eq.symm,(commute_sqrt_left hn hNQ).eq.symm]

theorem kasparovProductOperator_odd {m n P Q d : D}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hmD : Commute m d) (hnD : Commute n d)
    (hP : d*P=-(P*d)) (hQ : d*Q=-(Q*d)) :
    d*kasparovProductOperator m n P Q=-(kasparovProductOperator m n P Q*d) := by
  unfold kasparovProductOperator
  let r := CFC.sqrt m
  let s := CFC.sqrt n
  have hr : d*r=r*d := (commute_sqrt_left hm hmD).eq.symm
  have hs : d*s=s*d := (commute_sqrt_left hn hnD).eq.symm
  change d*(r*P+s*Q) = -((r*P+s*Q)*d)
  calc
    _ = r*(d*P)+s*(d*Q) := by rw [mul_add,← mul_assoc d r,← mul_assoc d s,hr,hs,mul_assoc,mul_assoc]
    _ = _ := by rw [hP,hQ,mul_neg,mul_neg,add_mul]; simp only [mul_assoc]; abel

theorem kasparovProductOperator_commute {m n P Q a : D}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hmA : Commute m a) (hnA : Commute n a)
    (hP : m*(P*a-a*P)=0) (hQ : n*(Q*a-a*Q)=0) :
    Commute (kasparovProductOperator m n P Q) a := by
  let r := CFC.sqrt m
  let s := CFC.sqrt n
  have hr : r*a=a*r := (commute_sqrt_left hm hmA).eq
  have hs : s*a=a*s := (commute_sqrt_left hn hnA).eq
  change (r*P+s*Q)*a = a*(r*P+s*Q)
  apply sub_eq_zero.mp
  calc
    _ = r*(P*a-a*P)+s*(Q*a-a*Q) := by
      simp only [mul_sub]
      rw [← mul_assoc r a,← mul_assoc s a,hr,hs]
      noncomm_ring
    _ = 0 := by rw [sqrt_mul_eq_zero_of_mul_eq_zero hm hP,sqrt_mul_eq_zero_of_mul_eq_zero hn hQ,zero_add]

omit [PartialOrder D] [StarOrderedRing D] in
private theorem product_reorder {x y P Q : D} (h : Commute y P) :
    (x*P)*(y*Q) = (x*y)*(P*Q) := by
  calc
    _ = x*(P*y)*Q := by simp only [mul_assoc]
    _ = _ := by rw [h.eq.symm]; simp only [mul_assoc]

theorem kasparovProductOperator_square {m n P Q : D}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hmn : m+n=1)
    (hmP : Commute m P) (hmQ : Commute m Q) (hnP : Commute n P) (hnQ : Commute n Q)
    (hPQ : n*(P*Q+Q*P)=0) :
    kasparovProductOperator m n P Q * kasparovProductOperator m n P Q = m*(P*P)+n*(Q*Q) := by
  let r := CFC.sqrt m
  let s := CFC.sqrt n
  have hMN : Commute m n := by
    have he : n=1-m := calc
      _ = (m+n)-m := by abel
      _ = _ := congrArg (·-m) hmn
    rw [he]
    exact (Commute.one_right m).sub_right (Commute.refl m)
  have hRS : Commute r s := commute_sqrt_left hm (commute_sqrt_left hn hMN.symm).symm
  have hCross : (r*s)*(P*Q)+(s*r)*(Q*P)=0 := by
    rw [hRS.eq.symm,← mul_add,mul_assoc,sqrt_mul_eq_zero_of_mul_eq_zero hn hPQ,mul_zero]
  have hr : r*r=m := CFC.sqrt_mul_sqrt_self _ hm
  have hs : s*s=n := CFC.sqrt_mul_sqrt_self _ hn
  change (r*P+s*Q)*(r*P+s*Q) = _
  calc
    _ = (r*P)*(r*P)+(r*P)*(s*Q)+(s*Q)*(r*P)+(s*Q)*(s*Q) := by noncomm_ring
    _ = m*(P*P)+((r*s)*(P*Q)+(s*r)*(Q*P))+n*(Q*Q) := by
      rw [product_reorder (commute_sqrt_left hm hmP),product_reorder (commute_sqrt_left hn hnP),
        product_reorder (commute_sqrt_left hm hmQ),product_reorder (commute_sqrt_left hn hnQ),hr,hs]
      abel
    _ = _ := by rw [hCross,add_zero]

theorem kasparovProductOperator_square_local {m n P Q a : D}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hmn : m+n=1)
    (hmP : Commute m P) (hmQ : Commute m Q) (hnP : Commute n P) (hnQ : Commute n Q)
    (hPQ : n*(P*Q+Q*P)=0) (hP : m*((P*P-1)*a)=0) (hQ : n*((Q*Q-1)*a)=0) :
    (kasparovProductOperator m n P Q * kasparovProductOperator m n P Q-1)*a=0 := by
  rw [kasparovProductOperator_square hm hn hmn hmP hmQ hnP hnQ hPQ]
  calc
    _ = (m*(P*P)+n*(Q*Q)-(m+n))*a := by rw [hmn]
    _ = m*((P*P-1)*a)+n*((Q*Q-1)*a) := by noncomm_ring
    _ = 0 := by rw [hP,hQ,zero_add]

theorem kasparovProductOperator_positive {m n P Q a : D}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hP : IsSelfAdjoint P)
    (hmP : Commute m P) (hnP : Commute n P) (hPQ : n*(P*Q+Q*P)=0) :
    0 ≤ star a * (P*kasparovProductOperator m n P Q+kasparovProductOperator m n P Q*P) * a := by
  let r := CFC.sqrt m
  let s := CFC.sqrt n
  let v := CFC.sqrt r
  have hComm := commute_sqrt_left hm hmP
  have hVComm := commute_sqrt_left (CFC.sqrt_nonneg m) hComm
  have hVStar : star v=v := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg r)).star_eq
  have hVSq : v*v=r := CFC.sqrt_mul_sqrt_self r (CFC.sqrt_nonneg m)
  have hPos : 0 ≤ r*(P*P) := by
    have h : star (v*P)*(v*P)=r*(P*P) := by
      rw [star_mul,hVStar,hP.star_eq,hVComm.eq.symm,product_reorder hVComm,hVSq]
    exact h ▸ star_mul_self_nonneg (v*P)
  have hCross : s*(P*Q+Q*P)=0 := sqrt_mul_eq_zero_of_mul_eq_zero hn hPQ
  have hExpanded : P*(r*P+s*Q)+(r*P+s*Q)*P = r*(P*P)+r*(P*P)+s*(P*Q+Q*P) := by
    rw [mul_add,← mul_assoc P r,← mul_assoc P s,hComm.eq.symm,(commute_sqrt_left hn hnP).eq.symm]
    noncomm_ring
  change 0 ≤ star a*(P*(r*P+s*Q)+(r*P+s*Q)*P)*a
  rw [hExpanded,hCross,add_zero]
  exact star_left_conjugate_nonneg (add_nonneg hPos hPos) a

theorem kasparovProductOperator_local_eq {m n P Q P' Q' a : D}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hP : m*((P'-P)*a)=0) (hQ : n*((Q'-Q)*a)=0) :
    (kasparovProductOperator m n P' Q'-kasparovProductOperator m n P Q)*a=0 := by
  unfold kasparovProductOperator
  calc
    _ = CFC.sqrt m*((P'-P)*a)+CFC.sqrt n*((Q'-Q)*a) := by noncomm_ring
    _ = 0 := by rw [sqrt_mul_eq_zero_of_mul_eq_zero hm hP,sqrt_mul_eq_zero_of_mul_eq_zero hn hQ,zero_add]

variable {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

theorem starAlgHom_preserves_nonneg (φ : D →⋆ₐ[ℂ] R) {x : D} (hx : 0 ≤ x) : 0 ≤ φ x := by
  obtain ⟨y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  rw [map_mul,map_star]
  exact star_mul_self_nonneg _

theorem starAlgHom_map_sqrt (φ : D →⋆ₐ[ℂ] R) {x : D} (hx : 0 ≤ x) :
    φ (CFC.sqrt x)=CFC.sqrt (φ x) := by
  symm
  apply CFC.sqrt_unique _ (starAlgHom_preserves_nonneg φ (CFC.sqrt_nonneg _))
  rw [← map_mul,CFC.sqrt_mul_sqrt_self _ hx]

theorem map_kasparovProductOperator (φ : D →⋆ₐ[ℂ] R) {m n : D} (hm : 0 ≤ m) (hn : 0 ≤ n) (P Q : D) :
    φ (kasparovProductOperator m n P Q) = kasparovProductOperator (φ m) (φ n) (φ P) (φ Q) := by
  simp only [kasparovProductOperator,map_add,map_mul,starAlgHom_map_sqrt φ hm,starAlgHom_map_sqrt φ hn]

end Bost.Analytic
