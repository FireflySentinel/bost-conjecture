module
public import Bost.KK.Descent.Factorization.ComparisonMatrix

@[expose] public section
namespace Bost.KK.Factorization

theorem comparisonRep_congr {R : Type*} [Ring R] [StarRing R]
    {a a' b b' c c' d d' e e' : R}
    (h₁ : a=a') (h₂ : b=b') (h₃ : c=c') (h₄ : d=d') (h₅ : e=e') :
    comparisonRep a b c d e = comparisonRep a' b' c' d' e' := by
  rw [h₁,h₂,h₃,h₄,h₅]

end Bost.KK.Factorization
