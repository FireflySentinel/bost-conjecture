module

public import Bost.Lafforgue.Banach.TensorPair

@[expose] public section

noncomputable section

open scoped TensorProduct
open UniformSpace Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

section ModPair

variable {𝒞 : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞] (E : BanachPair ℂ 𝒞)

def modPair : Submodule ℂ E.Operator := (commSub E.left E.left).prod (commSub E.right E.right)

theorem mem_modPair {S : E.Operator} :
    S ∈ modPair E ↔ S.1 ∈ commSub E.left E.left ∧ S.2 ∈ commSub E.right E.right :=
  Submodule.mem_prod

theorem mem_modPair_of_isModuleOperator {S : E.Operator} (h : E.IsModuleOperator S) :
    S ∈ modPair E :=
  (mem_modPair E).mpr ⟨fun b v => h.left_linear b v, fun b v => h.right_linear b v⟩

theorem mem_modPair_of_compact {S : E.Operator} (h : S ∈ E.compactOperators) : S ∈ modPair E :=
  mem_modPair_of_isModuleOperator E (E.compact_isModuleOperator h)

theorem compose_mem_modPair {S S' : E.Operator} (h : S ∈ modPair E) (h' : S' ∈ modPair E) :
    composeOperator S S' ∈ modPair E := by
  rw [mem_modPair] at h h' ⊢
  refine ⟨fun b v => ?_, fun b v => ?_⟩
  · change S'.1 (S.1 (E.left b v)) = E.left b (S'.1 (S.1 v))
    rw [h.1 b v, h'.1 b]
  · change S.2 (S'.2 (E.right b v)) = E.right b (S.2 (S'.2 v))
    rw [h'.2 b v, h.2 b]

def modLL : modPair E →L[ℂ] commSub E.left E.left :=
  ((ContinuousLinearMap.fst ℂ _ _).comp (modPair E).subtypeL).codRestrict _
    fun S => ((mem_modPair E).mp S.2).1

def modRL : modPair E →L[ℂ] commSub E.right E.right :=
  ((ContinuousLinearMap.snd ℂ _ _).comp (modPair E).subtypeL).codRestrict _
    fun S => ((mem_modPair E).mp S.2).2

def modId : modPair E := ⟨operatorId E, mem_modPair_of_isModuleOperator E (isModuleOperator_id E)⟩

@[simp] theorem modId_coe : (modId E : E.Operator) = operatorId E := rfl

def modCompose (S S' : modPair E) : modPair E :=
  ⟨composeOperator (S : E.Operator) S', compose_mem_modPair E S.2 S'.2⟩

@[simp] theorem modCompose_coe (S S' : modPair E) :
    (modCompose E S S' : E.Operator) = composeOperator (S : E.Operator) S' := rfl

end ModPair

namespace CoeffData

variable {𝒞 N 𝒟 : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
  [NonUnitalNormedRing N] [NormedSpace ℂ N] [IsScalarTower ℂ N N] [SMulCommClass ℂ N N]
  [NonUnitalNormedRing 𝒟] [NormedSpace ℂ 𝒟] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
  [CompleteSpace 𝒟]
  (D : CoeffData 𝒞 N 𝒟) (E : BanachPair ℂ 𝒞) (hL : ∀ v, E.left D.e v = v)
  (hR : ∀ v, E.right D.e v = v)

@[simp] theorem tensorPair_left_tm (φ : 𝒞) (m : N) (v : E.Left) (n : N) :
    (D.tensorPair E hL hR).left (D.ι φ m) (D.sideTm E.left v n) =
      D.sideTm E.left (E.left φ v) (m * n) :=
  D.actL_tm E hL φ m v n

@[simp] theorem tensorPair_right_tm (φ : 𝒞) (m : N) (v : E.Right) (n : N) :
    (D.tensorPair E hL hR).right (D.ι φ m) (D.sideTm E.right v n) =
      D.sideTm E.right (E.right φ v) (n * m) :=
  D.actR_tm E hR φ m v n

@[simp] theorem tensorPair_pairing_tm (v : E.Left) (m : N) (w : E.Right) (n : N) :
    (D.tensorPair E hL hR).pairing (D.sideTm E.left v m) (D.sideTm E.right w n) =
      D.ι (E.pairing v w) (m * n) :=
  D.tensorPairing_tm E v m w n

theorem tensorOp_ext {X Y : (D.tensorPair E hL hR).Operator}
    (h1 : ∀ v n, X.1 (D.sideTm E.left v n) = Y.1 (D.sideTm E.left v n))
    (h2 : ∀ v n, X.2 (D.sideTm E.right v n) = Y.2 (D.sideTm E.right v n)) : X = Y :=
  Prod.ext (D.side_ext E.left _ _ h1) (D.side_ext E.right _ _ h2)

def tensorOpL (T₁ T₂ : N →L[ℂ] N) : modPair E →L[ℂ] (D.tensorPair E hL hR).Operator :=
  ((D.sideMapL E.left E.left T₁).comp (modLL E)).prod ((D.sideMapL E.right E.right T₂).comp (modRL E))

def tensorOp (S : modPair E) (T₁ T₂ : N →L[ℂ] N) : (D.tensorPair E hL hR).Operator :=
  D.tensorOpL E hL hR T₁ T₂ S

theorem tensorOpL_apply (T₁ T₂ : N →L[ℂ] N) (S : modPair E) :
    D.tensorOpL E hL hR T₁ T₂ S = D.tensorOp E hL hR S T₁ T₂ := rfl

@[simp] theorem tensorOp_fst_tm (S : modPair E) (T₁ T₂ : N →L[ℂ] N) (v : E.Left) (n : N) :
    (D.tensorOp E hL hR S T₁ T₂).1 (D.sideTm E.left v n) =
      D.sideTm E.left ((S : E.Operator).1 v) (T₁ n) :=
  D.sideMap_tm _ _ _ _ v n

@[simp] theorem tensorOp_snd_tm (S : modPair E) (T₁ T₂ : N →L[ℂ] N) (v : E.Right) (n : N) :
    (D.tensorOp E hL hR S T₁ T₂).2 (D.sideTm E.right v n) =
      D.sideTm E.right ((S : E.Operator).2 v) (T₂ n) :=
  D.sideMap_tm _ _ _ _ v n

theorem tensorOp_id :
    D.tensorOp E hL hR (modId E) (ContinuousLinearMap.id ℂ N) (ContinuousLinearMap.id ℂ N) =
      operatorId (D.tensorPair E hL hR) :=
  Prod.ext (D.sideMap_id E.left) (D.sideMap_id E.right)

theorem compose_tensorOp (S S' : modPair E) (T₁ T₂ T₁' T₂' : N →L[ℂ] N) :
    composeOperator (D.tensorOp E hL hR S T₁ T₂) (D.tensorOp E hL hR S' T₁' T₂') =
      D.tensorOp E hL hR (modCompose E S S') (T₁'.comp T₁) (T₂.comp T₂') :=
  Prod.ext (D.sideMap_comp E.left E.left E.left (modLL E S) (modLL E S') T₁ T₁')
    (D.sideMap_comp E.right E.right E.right (modRL E S') (modRL E S) T₂' T₂)

theorem tensorOp_sub (S S' : modPair E) (T₁ T₂ : N →L[ℂ] N) :
    D.tensorOp E hL hR (S - S') T₁ T₂ = D.tensorOp E hL hR S T₁ T₂ - D.tensorOp E hL hR S' T₁ T₂ :=
  map_sub (D.tensorOpL E hL hR T₁ T₂) S S'

theorem tensorOp_eq_of_coe (S S' : modPair E) (h : (S : E.Operator) = S') (T₁ T₂ : N →L[ℂ] N) :
    D.tensorOp E hL hR S T₁ T₂ = D.tensorOp E hL hR S' T₁ T₂ := by
  rw [Subtype.ext h]

theorem tensorOp_neg (S : modPair E) (T₁ T₂ : N →L[ℂ] N) :
    D.tensorOp E hL hR (-S) T₁ T₂ = -D.tensorOp E hL hR S T₁ T₂ :=
  map_neg (D.tensorOpL E hL hR T₁ T₂) S

theorem tensorOp_sub_mul (S : modPair E) (c c' : N) :
    D.tensorOp E hL hR S (mulR N (c - c')) (mulL N (c - c')) =
      D.tensorOp E hL hR S (mulR N c) (mulL N c) - D.tensorOp E hL hR S (mulR N c') (mulL N c') :=
  Prod.ext
    ((congrArg (D.sideMap E.left E.left (modLL E S)) (map_sub (mulR N) c c')).trans
      (D.sideMap_sub_right E.left E.left _ _ _))
    ((congrArg (D.sideMap E.right E.right (modRL E S)) (map_sub (mulL N) c c')).trans
      (D.sideMap_sub_right E.right E.right _ _ _))

theorem norm_tensorOp_mul_le (S : modPair E) (c : N) :
    ‖D.tensorOp E hL hR S (mulR N c) (mulL N c)‖ ≤ ‖(S : E.Operator)‖ * ‖c‖ := by
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · exact (D.norm_sideMap_le _ _ _ _).trans
      (mul_le_mul (norm_fst_le (S : E.Operator)) (norm_mulR_le c) (norm_nonneg _) (norm_nonneg _))
  · exact (D.norm_sideMap_le _ _ _ _).trans
      (mul_le_mul (norm_snd_le (S : E.Operator)) (norm_mulL_le c) (norm_nonneg _) (norm_nonneg _))

theorem isModuleOperator_tensorOp (S : modPair E) (hmod : E.IsModuleOperator S)
    (T₁ T₂ : N →L[ℂ] N) (h₁ : ∀ m n, T₁ (m * n) = m * T₁ n)
    (h₂ : ∀ m n, T₂ (n * m) = T₂ n * m) (h₁₂ : ∀ m n, T₁ m * n = m * T₂ n) :
    (D.tensorPair E hL hR).IsModuleOperator (D.tensorOp E hL hR S T₁ T₂) where
  left_linear a x :=
    D.sideMap_sideAct_apply E.left E.left (mulL N) hL norm_mulL_le hL _ T₁
      (ContinuousLinearMap.id ℂ 𝒟) id (fun _ _ => rfl) (fun m n => h₁ m n) a x
  right_linear a x :=
    D.sideMap_sideAct_apply E.right E.right (mulR N) hR norm_mulR_le hR _ T₂
      (ContinuousLinearMap.id ℂ 𝒟) id (fun _ _ => rfl) (fun m n => h₂ m n) a x
  pairing x y := by
    have key : (D.tensorPairing E).comp (D.tensorOp E hL hR S T₁ T₂).1 =
        ((ContinuousLinearMap.compL ℂ (D.Side E.right) (D.Side E.right) 𝒟).flip
          (D.tensorOp E hL hR S T₁ T₂).2).comp (D.tensorPairing E) :=
      D.pair_ext E _ _ fun v m w n => by
        show D.tensorPairing E ((D.tensorOp E hL hR S T₁ T₂).1 (D.sideTm E.left v m))
            (D.sideTm E.right w n) =
          D.tensorPairing E (D.sideTm E.left v m) ((D.tensorOp E hL hR S T₁ T₂).2 (D.sideTm E.right w n))
        rw [tensorOp_fst_tm, tensorOp_snd_tm, tensorPairing_tm, tensorPairing_tm, hmod.pairing, h₁₂]
    exact congrArg (fun F : D.Side E.left →L[ℂ] D.Side E.right →L[ℂ] 𝒟 => F x y) key

theorem tensorOp_rankOne (x : E.Right) (y : E.Left) (h : E.rankOne x y ∈ modPair E) (n m : N) :
    D.tensorOp E hL hR ⟨E.rankOne x y, h⟩ (mulR N (n * m)) (mulL N (n * m)) =
      (D.tensorPair E hL hR).rankOne (D.sideTm E.right x n) (D.sideTm E.left y m) :=
  D.tensorOp_ext E hL hR
    (fun v k => by
      rw [tensorOp_fst_tm]
      show D.sideTm E.left (E.left (E.pairing v x) y) (k * (n * m)) =
        (D.tensorPair E hL hR).left ((D.tensorPair E hL hR).pairing (D.sideTm E.left v k)
          (D.sideTm E.right x n)) (D.sideTm E.left y m)
      rw [tensorPair_pairing_tm, tensorPair_left_tm, mul_assoc])
    (fun v k => by
      rw [tensorOp_snd_tm]
      show D.sideTm E.right (E.right (E.pairing y v) x) (n * m * k) =
        (D.tensorPair E hL hR).right ((D.tensorPair E hL hR).pairing (D.sideTm E.left y m)
          (D.sideTm E.right v k)) (D.sideTm E.right x n)
      rw [tensorPair_pairing_tm, tensorPair_right_tm, mul_assoc])

theorem tensorOp_mem_compact
    (hr : ∀ (b : N) (ε : ℝ), 0 < ε → ∃ e : N, ‖e‖ ≤ 1 ∧ ‖b * e - b‖ < ε)
    (S : modPair E) (hS : (S : E.Operator) ∈ E.compactOperators) (c : N) :
    D.tensorOp E hL hR S (mulR N c) (mulL N c) ∈ (D.tensorPair E hL hR).compactOperators := by
  have hrank : ∀ (x : E.Right) (y : E.Left) (h : E.rankOne x y ∈ modPair E),
      D.tensorOp E hL hR ⟨E.rankOne x y, h⟩ (mulR N c) (mulL N c) ∈
        (D.tensorPair E hL hR).compactOperators := by
    intro x y h
    rw [← SetLike.mem_coe, ← (D.tensorPair E hL hR).isClosed_compactOperators.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨u, -, hu⟩ := hr c _ (show 0 < ε / (‖E.rankOne x y‖ + 1) by positivity)
    refine ⟨D.tensorOp E hL hR ⟨E.rankOne x y, h⟩ (mulR N (c * u)) (mulL N (c * u)), ?_, ?_⟩
    · rw [D.tensorOp_rankOne]
      exact (D.tensorPair E hL hR).rankOne_mem_compact _ _
    · rw [dist_eq_norm, ← D.tensorOp_sub_mul]
      have h1 := D.norm_tensorOp_mul_le E hL hR ⟨E.rankOne x y, h⟩ (c - c * u)
      have h2 : ‖E.rankOne x y‖ * ‖c - c * u‖ ≤ ‖E.rankOne x y‖ * (ε / (‖E.rankOne x y‖ + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hu.le) (norm_nonneg _)
      have h3 : ‖E.rankOne x y‖ * (ε / (‖E.rankOne x y‖ + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (E.rankOne x y)]
      exact (h1.trans h2).trans_lt h3
  have hle : Submodule.span ℂ (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤ modPair E :=
    Submodule.span_le.mpr (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact mem_modPair_of_isModuleOperator E (E.rankOne_isModuleOperator x y))
  let F := D.tensorOpL E hL hR (mulR N c) (mulL N c)
  have hspan : ∀ T ∈ Submodule.span ℂ (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2),
      ∀ h : T ∈ modPair E, F ⟨T, h⟩ ∈ (D.tensorPair E hL hR).compactOperators := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hT
      intro h
      exact hrank x y h
    | zero =>
      intro h
      have : F ⟨0, h⟩ = 0 := map_zero F
      rw [this]
      exact zero_mem _
    | add T T' hT hT' ihT ihT' =>
      intro h
      have : F ⟨T + T', h⟩ = F ⟨T, hle hT⟩ + F ⟨T', hle hT'⟩ := by
        rw [← map_add]
        rfl
      rw [this]
      exact add_mem (ihT _) (ihT' _)
    | smul a T hT ihT =>
      intro h
      have : F ⟨a • T, h⟩ = a • F ⟨T, hle hT⟩ := by
        rw [← map_smul]
        rfl
      rw [this]
      exact Submodule.smul_mem _ a (ihT _)
  have hmem : S ∈ closure {M : modPair E | (M : E.Operator) ∈
        Submodule.span ℂ (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2)} := by
    rw [closure_subtype]
    refine closure_mono ?_ hS
    intro T hT
    exact ⟨⟨T, hle hT⟩, hT, rfl⟩
  have := map_mem_closure F.continuous hmem (fun M hM => hspan M.1 hM M.2)
  rw [(D.tensorPair E hL hR).isClosed_compactOperators.closure_eq] at this
  exact this

end CoeffData

end Bost.Lafforgue
