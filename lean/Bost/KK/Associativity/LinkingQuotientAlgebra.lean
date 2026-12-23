module

public import Bost.KK.Associativity.LinkingTriple
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public noncomputable section

namespace Bost.KK.Associativity

theorem linking_map_anticommutator {R S : Type*} [Ring R] [StarRing R] [Algebra ℝ R]
    [Ring S] [StarRing S] [Algebra ℝ S] (q : R →⋆ₐ[ℝ] S) (a x y : R) :
    q a*(q x*q y+q y*q x)*star (q a)=q (a*(x*y+y*x)*star a) := by
  simp only [map_mul,map_add,map_star]

theorem linking_weighted_positive {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (m a X Y L P : R) (hm : 0 ≤ m) (hP : 0 ≤ P) (hL : IsSelfAdjoint L)
    (hX : Commute m X) (hY : Commute m Y) (hA : Commute m a)
    (hDef : L=a*(X*Y+Y*X)*star a) (hKill : m*(P-L)=0) :
    0 ≤ a*(m*(X*Y+Y*X))*star a := by
  have hEq : m*P=m*L := sub_eq_zero.mp (by simpa only [mul_sub] using hKill)
  have hAS : Commute m (star a) := by
    have hs := congrArg star hA.eq
    rw [star_mul,star_mul,hm.isSelfAdjoint.star_eq] at hs
    exact hs.symm
  have hC : Commute m L := by
    rw [hDef]
    exact (hA.mul_right ((hX.mul_right hY).add_right (hY.mul_right hX))).mul_right hAS
  have hCP : Commute m P := by
    have hs := congrArg star hEq
    rw [star_mul,star_mul,hm.isSelfAdjoint.star_eq,hP.isSelfAdjoint.star_eq,hL.star_eq] at hs
    change m*P=P*m
    rw [hEq,hs,hC.eq]
  have hp : 0 ≤ m*L := hEq ▸ hCP.mul_nonneg hm hP
  have he : m*L=a*(m*(X*Y+Y*X))*star a := by
    rw [hDef]
    calc
      m*(a*(X*Y+Y*X)*star a) = (m*a)*(X*Y+Y*X)*star a := by simp only [mul_assoc]
      _ = (a*m)*(X*Y+Y*X)*star a := by rw [hA.eq]
      _ = a*(m*(X*Y+Y*X))*star a := by simp only [mul_assoc]
  exact he ▸ hp

end Bost.KK.Associativity
