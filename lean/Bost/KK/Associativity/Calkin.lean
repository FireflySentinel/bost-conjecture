module

public import Bost.KK.Relations
public import Bost.KK.RealCStar

@[expose] public section

noncomputable section

namespace Bost.KK.Associativity

open Analytic Statement

variable {𝕜 : Type} [RCLike 𝕜] {C : Type*} [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
  [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  (M : HilbertModule 𝕜 C)

def PosModK (X : M.V →L[𝕜] M.V) : Prop :=
  ∃ k ∈ M.compactOperators, KasparovCycle.IsPositiveOperator (M := M) (X + k)

variable {M}

omit [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem PosModK.add_compact {X k : M.V →L[𝕜] M.V} (h : PosModK M X) (hk : k ∈ M.compactOperators) :
    PosModK M (X + k) := by
  obtain ⟨k', hk', hp⟩ := h
  refine ⟨k' - k, M.compactOperators.sub_mem hk' hk, ?_⟩
  simpa [add_assoc, add_sub_cancel] using hp

omit [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem PosModK.of_sub_compact {X Y : M.V →L[𝕜] M.V} (h : PosModK M X)
    (hk : Y - X ∈ M.compactOperators) : PosModK M Y := by
  simpa using h.add_compact hk

theorem PosModK.add (hC : IsCStar 𝕜 C) {X Y : M.V →L[𝕜] M.V} (hX : PosModK M X) (hY : PosModK M Y) :
    PosModK M (X + Y) := by
  obtain ⟨k, hk, hp⟩ := hX
  obtain ⟨k', hk', hq⟩ := hY
  refine ⟨k + k', M.compactOperators.add_mem hk hk', fun v => ?_⟩
  obtain ⟨c, hc⟩ := hp v
  obtain ⟨c', hc'⟩ := hq v
  have h := RealCStar.IsPos.add hC ⟨c, hc⟩ ⟨c', hc'⟩
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  have e : X + Y + (k + k') = (X + k) + (Y + k') := by abel
  rw [e, add_apply, M.inner_add]
  exact hd

omit [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem PosModK.conj {X : M.V →L[𝕜] M.V} (h : PosModK M X) (S : M.adjointable) :
    PosModK M ((star S).val * X * S.val) := by
  obtain ⟨k, hk, hp⟩ := h
  have hk' : (star S).val * k * S.val ∈ M.compactOperators :=
    M.mul_adjointable_mem_compact S (M.adjointable_mul_mem_compact (star S) hk)
  refine ⟨(star S).val * k * S.val, hk', fun v => ?_⟩
  obtain ⟨c, hc⟩ := hp (S.val v)
  refine ⟨c, ?_⟩
  have e : (star S).val * X * S.val + (star S).val * k * S.val = (star S).val * (X + k) * S.val := by
    noncomm_ring
  rw [e]
  change M.inner v ((star S).val ((X + k) (S.val v))) = _
  rw [← M.isAdjoint_star S v ((X + k) (S.val v))]
  exact hc

end Bost.KK.Associativity
