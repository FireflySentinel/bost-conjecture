module

public import Bost.KK.Group.DirectSum
public import Bost.Analytic.HilbertModuleMixedCompact
public import Bost.KK.Relations

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.Statement
open ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)] (M N : HilbertModule 𝕜 B)

local notation "S" => sumModule M N

def upperCorner (T : N.V →L[𝕜] M.V) : (S).V →L[𝕜] (S).V :=
  (prodToSum M N).comp ((ContinuousLinearMap.inl 𝕜 M.V N.V).comp
    (T.comp ((ContinuousLinearMap.snd 𝕜 M.V N.V).comp (sumToProd M N))))

def lowerCorner (T : M.V →L[𝕜] N.V) : (S).V →L[𝕜] (S).V :=
  (prodToSum M N).comp ((ContinuousLinearMap.inr 𝕜 M.V N.V).comp
    (T.comp ((ContinuousLinearMap.fst 𝕜 M.V N.V).comp (sumToProd M N))))

def mixedCornerAdjointable (T : N.V →L[𝕜] M.V) (T' : M.V →L[𝕜] N.V)
    (h : ∀ x y, M.inner (T x) y=N.inner x (T' y)) : (S).adjointable :=
  ⟨upperCorner M N T,lowerCorner M N T',by
    intro x y
    change M.inner (T x.2) y.1 + N.inner 0 y.2 = M.inner x.1 0+N.inner x.2 (T' y.1)
    rw [M.inner_zero_right,N.inner_zero_left,zero_add,add_zero,h]⟩

theorem upperCorner_compact {T : N.V →L[𝕜] M.V} (hT : T ∈ N.mixedCompactOperators M) :
    upperCorner M N T ∈ (S).compactOperators := by
  let L := (prodToSum M N).comp (ContinuousLinearMap.inl 𝕜 M.V N.V)
  let R := (ContinuousLinearMap.snd 𝕜 M.V N.V).comp (sumToProd M N)
  let C := ((ContinuousLinearMap.compL 𝕜 (S).V M.V (S).V) L).comp
    ((ContinuousLinearMap.compL 𝕜 (S).V N.V M.V).flip R)
  have h (x : M.V) (y : N.V) :
      C (N.mixedRankOne M x y)=(S).rankOne (sumMk M N x 0) (sumMk M N 0 y) := by
    ext z
    apply SumSpace.ext
    · change M.right (N.inner y z.2) x=M.right (M.inner 0 z.1+N.inner y z.2) x
      rw [M.inner_zero_left,zero_add]
    · change 0=N.right (M.inner 0 z.1+N.inner y z.2) 0
      rw [map_zero]
  have hSpan : Submodule.span 𝕜 (Set.range fun p : M.V × N.V => N.mixedRankOne M p.1 p.2) ≤
      (S).compactOperators.comap C.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change C (N.mixedRankOne M x y) ∈ (S).compactOperators
    rw [h]
    exact (S).rankOne_mem_compact _ _
  exact closure_minimal hSpan ((S).isClosed_compactOperators.preimage C.continuous) hT

def firstCompression :
    ((S).V →L[𝕜] (S).V) →L[𝕜] (M.V →L[𝕜] M.V) :=
  let L := (ContinuousLinearMap.fst 𝕜 M.V N.V).comp (sumToProd M N)
  let R := (prodToSum M N).comp (ContinuousLinearMap.inl 𝕜 M.V N.V)
  ((ContinuousLinearMap.compL 𝕜 M.V (S).V M.V) L).comp
    ((ContinuousLinearMap.compL 𝕜 M.V (S).V (S).V).flip R)

theorem firstCompression_mem_compact {T : (S).V →L[𝕜] (S).V}
    (hT : T ∈ (S).compactOperators) : firstCompression M N T ∈ M.compactOperators := by
  let L := firstCompression M N
  have hSpan : Submodule.span 𝕜 (Set.range fun p : (S).V × (S).V => (S).rankOne p.1 p.2) ≤
      M.compactOperators.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : L ((S).rankOne x y)=M.rankOne x.1 y.1 := by
      ext z
      change M.right (M.inner y.1 z+N.inner y.2 0) x.1=M.right (M.inner y.1 z) x.1
      rw [N.inner_zero_right,add_zero]
    change L ((S).rankOne x y) ∈ M.compactOperators
    rw [h]
    exact M.rankOne_mem_compact _ _
  exact closure_minimal hSpan (M.isClosed_compactOperators.preimage L.continuous) hT

theorem firstCompression_positive {T : (S).V →L[𝕜] (S).V}
    (hT : KasparovCycle.IsPositiveOperator (M := (S)) T) :
    KasparovCycle.IsPositiveOperator (M := M) (firstCompression M N T) := by
  intro z
  obtain ⟨b,hb⟩ := hT (sumMk M N z 0)
  refine ⟨b,?_⟩
  change M.inner z (T (sumMk M N z 0)).1 = star b*b
  have he := hb
  change M.inner z (T (sumMk M N z 0)).1 + N.inner 0 (T (sumMk M N z 0)).2 = star b*b at he
  rwa [N.inner_zero_left,add_zero] at he

end Bost.KK.Associativity
