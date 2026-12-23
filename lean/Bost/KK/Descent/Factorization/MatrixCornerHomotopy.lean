module

public import Bost.KK.Group.Inverse
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

open TopologicalSpace
open scoped unitInterval BigOperators

namespace Bost.KK.Factorization

open KK.Group

variable {𝕜 : Type} [RCLike 𝕜] {B R : Type*}
  [NonUnitalNormedRing B] [StarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [NonUnitalNormedRing R] [StarRing R] [NormedSpace 𝕜 R] [StarModule 𝕜 R]
  [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

structure MatrixCornerSystem where
  entry : Fin 2 → Fin 2 → B →L[𝕜] R
  entry_star : ∀ i j a, star (entry i j a) = entry j i (star a)
  entry_mul : ∀ i j k l a b, entry i j a * entry k l b = if j=k then entry i l (a*b) else 0

namespace MatrixCornerSystem

variable (E : MatrixCornerSystem (𝕜:=𝕜) (B:=B) (R:=R))


omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [StarModule 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] in
theorem sum_mul (A C : Fin 2 → Fin 2 → B) :
    (∑ i : Fin 2, ∑ j : Fin 2, E.entry i j (∑ k : Fin 2, A i k*C k j)) =
      (∑ i : Fin 2, ∑ j : Fin 2, E.entry i j (A i j)) *
      (∑ i : Fin 2, ∑ j : Fin 2, E.entry i j (C i j)) := by
  simp [Fin.sum_univ_two,map_add,mul_add,add_mul,E.entry_mul]
  abel

def weight (t : I) (i : Fin 2) : 𝕜 := if i=0 then rotCos t else rotSin t

theorem weight_star (t : I) (i : Fin 2) : star (weight (𝕜:=𝕜) t i)=weight t i := by
  fin_cases i <;> simp [weight,rotCos,rotSin,RCLike.star_def,RCLike.conj_ofReal]

theorem weight_sq (t : I) : weight (𝕜:=𝕜) t 0*weight t 0+weight t 1*weight t 1=1 := by
  simpa [weight] using rot_sum_squares (𝕜:=𝕜) t

theorem continuous_weight (i : Fin 2) : Continuous (fun t : I => weight (𝕜:=𝕜) t i) := by
  fin_cases i
  · simpa [weight] using continuous_rotCos (𝕜:=𝕜)
  · simpa [weight] using continuous_rotSin (𝕜:=𝕜)

def hom (t : I) : B →⋆ₙₐ[𝕜] R where
  toFun a := ∑ i : Fin 2, ∑ j : Fin 2, E.entry i j ((weight (𝕜:=𝕜) t i * weight t j) • a)
  map_zero' := by simp
  map_add' a b := by simp only [smul_add,map_add,Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (weight (𝕜:=𝕜) t i * weight t j) r a,map_smul]
    rfl
  map_mul' a b := by
    calc
      _ = ∑ i : Fin 2, ∑ j : Fin 2, E.entry i j
          (∑ k : Fin 2, ((weight (𝕜:=𝕜) t i*weight t k) • a)*((weight t k*weight t j) • b)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (E.entry i j) ?_
        simp only [Fin.sum_univ_two,smul_mul_smul_comm,← add_smul]
        congr 1
        calc
          _ = (weight (𝕜:=𝕜) t i * weight t j) *
              (weight t 0 * weight t 0 + weight t 1 * weight t 1) := by rw [weight_sq,mul_one]
          _ = _ := by ring
      _ = _ := E.sum_mul _ _
  map_star' a := by
    simp [Fin.sum_univ_two,star_add,E.entry_star,star_smul,star_mul,weight_star,mul_comm]
    abel

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] in
theorem hom_apply (t : I) (a : B) : E.hom t a =
    ∑ i : Fin 2, ∑ j : Fin 2, E.entry i j ((weight (𝕜:=𝕜) t i*weight t j) • a) := rfl

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] in
theorem hom_zero (a : B) : E.hom 0 a = E.entry 0 0 a := by
  simp [hom_apply,weight,rotCos,rotSin,Fin.sum_univ_two]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] in
theorem hom_one (a : B) : E.hom 1 a = E.entry 1 1 a := by
  simp [hom_apply,weight,rotCos,rotSin,Fin.sum_univ_two]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] in
theorem hom_continuous : Continuous (fun p : I × B => E.hom p.1 p.2) := by
  have h (i j : Fin 2) : Continuous (fun p : I × B => E.entry i j ((weight (𝕜:=𝕜) p.1 i*weight p.1 j) • p.2)) :=
    (E.entry i j).continuous.comp ((((continuous_weight i).comp continuous_fst).mul
      ((continuous_weight j).comp continuous_fst)).smul continuous_snd)
  refine (((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))).congr fun p => ?_
  simp only [hom_apply,Fin.sum_univ_two]
  rfl

end MatrixCornerSystem

end Bost.KK.Factorization
