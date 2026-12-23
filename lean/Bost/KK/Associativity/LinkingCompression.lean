module

public import Bost.KK.Associativity.LinkingTriple

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M N P : HilbertModule 𝕜 B)

local notation "L" => sumModule M N
local notation "H" => sumModule (L) P


def compressAdj (T : (L).adjointable) : M.adjointable :=
  ⟨firstCompression M N T.val,firstCompression M N (star T).val,by
    intro x y
    have hh := (L).isAdjoint_star T (sumMk M N x 0) (sumMk M N y 0)
    change M.inner (T.val (sumMk M N x 0)).1 y+N.inner (T.val (sumMk M N x 0)).2 0 =
      M.inner x ((star T).val (sumMk M N y 0)).1+N.inner 0 ((star T).val (sumMk M N y 0)).2 at hh
    rw [N.inner_zero_right,N.inner_zero_left,add_zero,add_zero] at hh
    exact hh⟩

theorem compressAdj_star (T : (L).adjointable) : star (compressAdj M N T)=compressAdj M N (star T) := by
  apply Subtype.ext
  exact (M.isAdjoint_star _).unique (by
    intro x y
    have hh := (L).isAdjoint_star T (sumMk M N x 0) (sumMk M N y 0)
    change M.inner (T.val (sumMk M N x 0)).1 y+N.inner (T.val (sumMk M N x 0)).2 0 =
      M.inner x ((star T).val (sumMk M N y 0)).1+N.inner 0 ((star T).val (sumMk M N y 0)).2 at hh
    rwa [N.inner_zero_right,N.inner_zero_left,add_zero,add_zero] at hh)

def compress3 (T : (H).adjointable) : M.adjointable := compressAdj M N (compressAdj (L) P T)

theorem compress3_star (T : (H).adjointable) : star (compress3 M N P T)=compress3 M N P (star T) := by
  unfold compress3
  rw [compressAdj_star,compressAdj_star]

theorem compress3_continuous : Continuous (compress3 M N P) := by
  apply Continuous.subtype_mk
  exact ((firstCompression M N).continuous.comp (firstCompression (L) P).continuous).comp continuous_subtype_val

theorem compress3_diag (a : M.adjointable) (b : N.adjointable) (c : P.adjointable) :
    compress3 M N P (diag3 M N P a b c)=a := by
  apply Subtype.ext
  ext x
  rfl

theorem compress3_mem_compact {T : (H).adjointable} (hT : T.val ∈ (H).compactOperators) :
    (compress3 M N P T).val ∈ M.compactOperators :=
  firstCompression_mem_compact M N (firstCompression_mem_compact (L) P hT)

theorem compress3CLM_mem_compact {T : (H).V →L[𝕜] (H).V} (hT : T ∈ (H).compactOperators) :
    firstCompression M N (firstCompression (L) P T) ∈ M.compactOperators :=
  firstCompression_mem_compact M N (firstCompression_mem_compact (L) P hT)

theorem compress3CLM_positive {T : (H).V →L[𝕜] (H).V}
    (hT : KasparovCycle.IsPositiveOperator (M := (H)) T) :
    KasparovCycle.IsPositiveOperator (M := M) (firstCompression M N (firstCompression (L) P T)) :=
  firstCompression_positive M N (firstCompression_positive (L) P hT)

theorem diag3_compress (T : (H).adjointable) :
    diag3 M N P (compress3 M N P T) 0 0=diag3 M N P 1 0 0*T*diag3 M N P 1 0 0 := by
  apply Subtype.ext
  ext z
  apply SumSpace.ext
  · apply SumSpace.ext <;> rfl
  · rfl

end Bost.KK.Associativity
