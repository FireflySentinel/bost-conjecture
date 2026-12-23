module
public import Bost.KK.Descent.Factorization.ComparisonMatrix

@[expose] public section
namespace Bost.KK.Factorization

theorem comparisonOperator_map_defect {R : Type*} [Ring R] [StarRing R] (f : R →+* R)
    (hstar : ∀ x, f (star x)=star (f x)) (p F T a b c d : R) (hp : f p=p) :
    ((comparisonOperator p (F*(1-p))).map f - comparisonOperator p (F*(1-p))) *
      comparisonRep T a b c d =
    !![0,star ((f F-F)*(1-p))*c,star ((f F-F)*(1-p))*d;0,0,0;((f F-F)*(1-p))*T,0,0] := by
  rw [comparisonOperator_map f hstar,map_mul,map_sub,map_one,hp,comparisonOperator_product_diff]
  simp only [sub_mul]

theorem comparisonGrade_map {R : Type*} [Ring R] [StarRing R] (f : R →+* R) :
    (comparisonGrade : Matrix (Fin 3) (Fin 3) R).map f=comparisonGrade := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [comparisonGrade]

end Bost.KK.Factorization
