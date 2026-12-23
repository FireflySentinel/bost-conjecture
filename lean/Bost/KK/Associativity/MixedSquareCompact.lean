module

public import Bost.KK.Associativity.CreationCorner
public import Bost.KK.Associativity.MixedAmplification
public import Bost.KK.Existence.RealProductAssembly

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Existence Bost.KK.RealCStar ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (Bost.Statement.IsCStar 𝕜 B)] (M N : HilbertModule 𝕜 B)

local notation "S" => sumModule M N


def upperRestriction : ((S).V →L[𝕜] (S).V) →L[𝕜] (N.V →L[𝕜] M.V) :=
  let L := (ContinuousLinearMap.fst 𝕜 M.V N.V).comp (sumToProd M N)
  let R := (prodToSum M N).comp (ContinuousLinearMap.inr 𝕜 M.V N.V)
  ((ContinuousLinearMap.compL 𝕜 N.V (S).V M.V) L).comp
    ((ContinuousLinearMap.compL 𝕜 N.V (S).V (S).V).flip R)

theorem upperRestriction_mem_mixedCompact {T : (S).V →L[𝕜] (S).V} (hT : T ∈ (S).compactOperators) :
    upperRestriction M N T ∈ N.mixedCompactOperators M := by
  let L := upperRestriction M N
  have hSpan : Submodule.span 𝕜 (Set.range fun p : (S).V × (S).V => (S).rankOne p.1 p.2) ≤
      (N.mixedCompactOperators M).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : L ((S).rankOne x y)=N.mixedRankOne M x.1 y.2 := by
      ext z
      change M.right (M.inner y.1 0+N.inner y.2 z) x.1=M.right (N.inner y.2 z) x.1
      rw [M.inner_zero_right,zero_add]
    change L ((S).rankOne x y) ∈ N.mixedCompactOperators M
    rw [h]
    exact N.mixedRankOne_mem_compact M _ _
  exact closure_minimal hSpan ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hT

theorem upperRestriction_corner (T : N.V →L[𝕜] M.V) : upperRestriction M N (upperCorner M N T)=T := by
  ext x
  rfl

theorem mixedCorner_star_val (T : N.V →L[𝕜] M.V) (T' : M.V →L[𝕜] N.V)
    (h : ∀ x y, M.inner (T x) y=N.inner x (T' y)) :
    (star (mixedCornerAdjointable M N T T' h)).val=lowerCorner M N T' := by
  apply ((S).isAdjoint_star _).unique
  intro x y
  change M.inner (T x.2) y.1 + N.inner 0 y.2 = M.inner x.1 0+N.inner x.2 (T' y.1)
  rw [M.inner_zero_right,N.inner_zero_left,zero_add,add_zero,h]

end Bost.KK.Associativity
