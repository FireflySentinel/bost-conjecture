module

public import Bost.KK.Associativity.CreationCorner

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.Factorization

open Analytic KK.Group Associativity Statement

variable {𝕜 : Type} [RCLike 𝕜] {B C : Type*} [NonUnitalRing B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  (M N : HilbertModule 𝕜 C)

local notation "S" => sumModule M N

variable (A : B → M.V →L[𝕜] M.V) (Z : B → N.V →L[𝕜] N.V)
  (U : B → N.V →L[𝕜] M.V) (L : B → M.V →L[𝕜] N.V)


def blockOp (i j : Fin 2) (a : B) : (S).V →L[𝕜] (S).V :=
  if i=0 then if j=0 then diagOp M N (A a) 0 else upperCorner M N (U a)
  else if j=0 then lowerCorner M N (L a) else diagOp M N 0 (Z a)

omit [NonUnitalRing B] in
theorem blockOp_fst (i j : Fin 2) (a : B) (z : (S).V) :
    (blockOp M N A Z U L i j a z).1 =
      if i=0 then if j=0 then A a z.1 else U a z.2 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

omit [NonUnitalRing B] in
theorem blockOp_snd (i j : Fin 2) (a : B) (z : (S).V) :
    (blockOp M N A Z U L i j a z).2 =
      if i=0 then 0 else if j=0 then L a z.1 else Z a z.2 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem blockOp_mul
    (hAA : ∀ a b x, A a (A b x) = A (a*b) x)
    (hZZ : ∀ a b x, Z a (Z b x) = Z (a*b) x)
    (hAU : ∀ a b x, A a (U b x) = U (a*b) x)
    (hUZ : ∀ a b x, U a (Z b x) = U (a*b) x)
    (hLA : ∀ a b x, L a (A b x) = L (a*b) x)
    (hZL : ∀ a b x, Z a (L b x) = L (a*b) x)
    (hUL : ∀ a b x, U a (L b x) = A (a*b) x)
    (hLU : ∀ a b x, L a (U b x) = Z (a*b) x)
    (i j k l : Fin 2) (a b : B) :
    blockOp M N A Z U L i j a * blockOp M N A Z U L k l b =
      if j=k then blockOp M N A Z U L i l (a*b) else 0 := by
  apply ContinuousLinearMap.ext
  intro z
  change blockOp M N A Z U L i j a (blockOp M N A Z U L k l b z) =
    (if j=k then blockOp M N A Z U L i l (a*b) else 0) z
  apply SumSpace.ext
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [blockOp_fst,blockOp_snd] <;>
      first | exact hAA _ _ _ | exact hAU _ _ _ | exact hUZ _ _ _ | exact hUL _ _ _ | rfl
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [blockOp_fst,blockOp_snd] <;>
      first | exact hZZ _ _ _ | exact hLA _ _ _ | exact hZL _ _ _ | exact hLU _ _ _ | rfl

end Bost.KK.Factorization
