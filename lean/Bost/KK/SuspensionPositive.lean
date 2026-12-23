module

public import Bost.KK.SuspensionCycle
public import Bost.KK.RealCStar.Adjointable
public import Bost.KK.RealCStar.Abs
public import Bost.KK.Associativity.Calkin
public import Bost.KK.Uniqueness.SelfAdjoint
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open scoped ZeroAtInfty BoundedContinuousFunction
open Set Filter Topology

namespace Bost.KK.Suspension

open Analytic Statement RealCStar


variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  (M : HilbertModule 𝕜 B)

local notation "D" => M.adjointable

theorem exists_positive_compact_perturbation (hB : IsCStar 𝕜 B) {T : D} (hT : IsSelfAdjoint T)
    (hP : Associativity.PosModK M T.val) :
    ∃ Q : D, IsPos Q ∧ (Q-T).val ∈ M.compactOperators := by
  let : Fact (IsCStar 𝕜 B) := ⟨hB⟩
  obtain ⟨k,hk,hp⟩ := hP
  let K : D := ⟨k, M.compactOperators_le_adjointable hk⟩
  let H := T+K
  let Q := (((1/2 : ℝ) : 𝕜) • (H + star H))
  have hQ : IsSelfAdjoint Q := by
    rw [IsSelfAdjoint]
    dsimp [Q]
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal, star_add, star_star, add_comm]
  have hinner (v : M.V) : M.inner v (H.val v) = M.inner v ((star H).val v) := by
    have h := M.isAdjoint_star H v v
    have h' : IsPos (M.inner v (H.val v)) := hp v
    obtain ⟨c, hc⟩ := h'
    have hs : star (M.inner v (H.val v)) = M.inner v (H.val v) := by rw [hc, star_mul, star_star]
    rw [← M.inner_star v (H.val v), hs] at h
    exact h
  refine ⟨Q,(adjointable_isPos_iff_inner M Q hQ).2 ?_, ?_⟩
  · intro v
    change IsPos (M.inner v ((((1/2 : ℝ) : 𝕜) • (H.val + (star H).val)) v))
    rw [_root_.smul_apply, M.inner_smul, _root_.add_apply, M.inner_add,
      ← hinner, ← two_smul 𝕜, smul_smul]
    have he : (((1/2 : ℝ) : 𝕜) * 2) = 1 := by
      rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
      field_simp
    rw [he, one_smul]
    exact hp v
  · have he : Q-T = (((1/2 : ℝ) : 𝕜) • (K + star K)) := by
      dsimp only [Q,H]
      rw [star_add, hT.star_eq]
      module
    rw [he]
    exact M.compactOperators.smul_mem _ (M.compactOperators.add_mem hk (Uniqueness.star_val_mem_compact M (T := K) hk))

theorem abs_sub_mem_compact (hB : IsCStar 𝕜 B) {T S : D} (hT : IsSelfAdjoint T)
    (hS : IsPos S) (hSS : S*S=T*T) (hP : Associativity.PosModK M T.val) :
    (S-T).val ∈ M.compactOperators := by
  let : Fact (IsCStar 𝕜 B) := ⟨hB⟩
  let K : Submodule 𝕜 D := M.compactOperators.comap M.adjointable.toSubmodule.subtype
  have hK : IsClosed (K : Set D) := M.isClosed_compactOperators.preimage continuous_subtype_val
  have hleft (r k : D) (hk : k ∈ K) : r*k ∈ K := M.adjointable_mul_mem_compact r hk
  have hright (r k : D) (hk : k ∈ K) : k*r ∈ K := M.mul_adjointable_mem_compact r hk
  obtain ⟨Q,hQ,hQT⟩ := exists_positive_compact_perturbation M hB hT hP
  have hTQ : T-Q ∈ K := by simpa only [neg_sub] using K.neg_mem (show Q-T ∈ K from hQT)
  have hSQ : S*S-Q*Q ∈ K := by
    rw [hSS, show T*T-Q*Q = T*(T-Q)+(T-Q)*Q by rw [mul_sub, sub_mul, sub_add_sub_cancel]]
    exact K.add_mem (hleft _ _ hTQ) (hright _ _ hTQ)
  have hS' := hS.sqrt_sub_mem (adjointable_isCStar M) K hK hleft hright hQ hSQ
  have he : S-T = (S-Q)+(Q-T) := by abel
  rw [he]
  exact K.add_mem hS' hQT

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

def rawField (S : C₀(Y, D)) : C₀(Y, M.V →L[𝕜] M.V) :=
  ofBound (fun t => (S t).val) (continuous_subtype_val.comp S.continuous) S 1
    fun t => by simp only [one_mul]; exact le_rfl

theorem posModK_field (hB : IsCStar 𝕜 B) (T : C₀(Y, D)) (hT : IsSelfAdjoint T)
    (hP : ∀ t, Associativity.PosModK M (T t).val) :
    Associativity.PosModK (c0Module hB M Y) (field (toBCFCLM (𝕜 := 𝕜) (rawField M T))) := by
  let : Fact (IsCStar 𝕜 B) := ⟨hB⟩
  have hD := adjointable_isCStar M
  obtain ⟨S,hS,hSS,-,hPos⟩ := exists_pos_abs (isCStar_c0 hD) hT
  let K := ((1/2 : ℝ) : 𝕜) • (S-T)
  have hK (t : Y) : (K t).val ∈ M.compactOperators := by
    apply M.compactOperators.smul_mem
    apply abs_sub_mem_compact M hB
    · exact congrArg (fun f : C₀(Y,D) => f t) hT.star_eq
    · obtain ⟨R,hR⟩ := hS
      exact ⟨R t, congrArg (fun f : C₀(Y,D) => f t) hR⟩
    · exact congrArg (fun f : C₀(Y,D) => f t) hSS
    · exact hP t
  refine ⟨field (toBCFCLM (𝕜 := 𝕜) (rawField M K)), field_mem_compact hB _ hK, ?_⟩
  intro v
  apply isPos_of_forall hB
  intro t
  change IsPos (M.inner (v t) ((T t).val (v t) + (K t).val (v t)))
  have hPt : IsPos (T t + K t) := by
    have he : T+K = ((1/2 : ℝ) : 𝕜) • (S+T) := by dsimp [K]; module
    have h := hPos.smul_real (𝕜 := 𝕜) (r := 1/2) (by norm_num)
    rw [← he] at h
    obtain ⟨R,hR⟩ := h
    exact ⟨R t, congrArg (fun f : C₀(Y,D) => f t) hR⟩
  obtain ⟨Q,hQ⟩ := hPt
  change IsPos (M.inner (v t) ((T t + K t).val (v t)))
  rw [hQ, inner_mul_star_self]
  exact M.inner_positive _

end Bost.KK.Suspension
