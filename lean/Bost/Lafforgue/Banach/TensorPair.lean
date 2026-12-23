module

public import Bost.Lafforgue.Banach.TensorSide
public import Bost.Lafforgue.Banach.Cycle

@[expose] public section

noncomputable section

open scoped TensorProduct
open UniformSpace Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

section Mul

variable (N : Type*) [NonUnitalNormedRing N] [NormedSpace ℂ N] [IsScalarTower ℂ N N]
  [SMulCommClass ℂ N N]

def mulL : N →L[ℂ] N →L[ℂ] N := ContinuousLinearMap.mul ℂ N

def mulR : N →L[ℂ] N →L[ℂ] N := (ContinuousLinearMap.mul ℂ N).flip

variable {N}

@[simp] theorem mulL_apply (m n : N) : mulL N m n = m * n := rfl

@[simp] theorem mulR_apply (m n : N) : mulR N m n = n * m := rfl

theorem norm_mulL_le (m : N) : ‖mulL N m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) fun n => by
    rw [mulL_apply]
    exact norm_mul_le m n

theorem norm_mulR_le (m : N) : ‖mulR N m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) fun n => by
    rw [mulR_apply, mul_comm ‖m‖]
    exact norm_mul_le n m

end Mul

namespace CoeffData

variable {𝒞 N 𝒟 : Type*} [NonUnitalNormedRing 𝒞] [NormedSpace ℂ 𝒞]
  [NonUnitalNormedRing N] [NormedSpace ℂ N] [IsScalarTower ℂ N N] [SMulCommClass ℂ N N]
  [NonUnitalNormedRing 𝒟] [NormedSpace ℂ 𝒟] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
  [CompleteSpace 𝒟]
  (D : CoeffData 𝒞 N 𝒟) (E : BanachPair ℂ 𝒞)

def actL (hL : ∀ v, E.left D.e v = v) : 𝒟 →L[ℂ] (D.Side E.left →L[ℂ] D.Side E.left) :=
  D.sideAct E.left (mulL N) hL norm_mulL_le

def actR (hR : ∀ v, E.right D.e v = v) : 𝒟 →L[ℂ] (D.Side E.right →L[ℂ] D.Side E.right) :=
  D.sideAct E.right (mulR N) hR norm_mulR_le

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
@[simp] theorem actL_tm (hL : ∀ v, E.left D.e v = v) (φ : 𝒞) (m : N) (v : E.Left) (n : N) :
    D.actL E hL (D.ι φ m) (D.sideTm E.left v n) = D.sideTm E.left (E.left φ v) (m * n) :=
  D.sideAct_tm _ _ _ _ φ m v n

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
@[simp] theorem actR_tm (hR : ∀ v, E.right D.e v = v) (φ : 𝒞) (m : N) (v : E.Right) (n : N) :
    D.actR E hR (D.ι φ m) (D.sideTm E.right v n) = D.sideTm E.right (E.right φ v) (n * m) :=
  D.sideAct_tm _ _ _ _ φ m v n

omit [CompleteSpace 𝒟] in
theorem actL_mul (hL : ∀ v, E.left D.e v = v) (a b : 𝒟) :
    D.actL E hL (a * b) = (D.actL E hL a).comp (D.actL E hL b) :=
  D.sideAct_mul E.left (mulL N) hL norm_mulL_le (fun φ ψ v => E.left_mul φ ψ v)
    (fun m n k => by simp [mul_assoc]) a b

omit [CompleteSpace 𝒟] in
theorem actR_mul (hR : ∀ v, E.right D.e v = v) (a b : 𝒟) :
    D.actR E hR (a * b) = (D.actR E hR b).comp (D.actR E hR a) :=
  D.sideAct_mul_rev E.right (mulR N) hR norm_mulR_le (fun φ ψ v => E.right_mul φ ψ v)
    (fun m n k => by simp [mul_assoc]) a b

def pairAlg : E.Left ⊗[ℂ] N →ₗ[ℂ] E.Right ⊗[ℂ] N →ₗ[ℂ] 𝒟 :=
  TensorProduct.curry (D.ιt ∘ₗ TensorProduct.map
    (TensorProduct.lift ((ContinuousLinearMap.coeLM ℂ).comp E.pairing.toLinearMap))
    (TensorProduct.lift (LinearMap.mul ℂ N)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℂ E.Left N E.Right N).toLinearMap)

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
@[simp] theorem pairAlg_tmul (v : E.Left) (m : N) (w : E.Right) (n : N) :
    D.pairAlg E (v ⊗ₜ[ℂ] m) (w ⊗ₜ[ℂ] n) = D.ι (E.pairing v w) (m * n) := by
  simp [pairAlg]

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
theorem χD_pairAlg_left (t : D.J) :
    ∀ k ∈ D.sideK E.left t, ∀ y, D.χD t (D.pairAlg E k y) = 0 := by
  intro k hk
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨b, v, m, hb, rfl⟩ := hk
    intro y
    induction y with
    | tmul w n => rw [pairAlg_tmul, D.χD_ι, E.pairing_left, D.χ_mul, hb, zero_mul, zero_smul]
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', add_zero]
  | zero => intro y; simp
  | add k k' _ _ hk hk' => intro y; rw [map_add, LinearMap.add_apply, map_add, hk, hk', add_zero]
  | smul c k _ hk => intro y; rw [map_smul, LinearMap.smul_apply, map_smul, hk, smul_zero]

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
theorem χD_pairAlg_right (t : D.J) :
    ∀ k ∈ D.sideK E.right t, ∀ x, D.χD t (D.pairAlg E x k) = 0 := by
  intro k hk
  induction hk using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨b, w, n, hb, rfl⟩ := hk
    intro x
    induction x with
    | tmul v m => rw [pairAlg_tmul, D.χD_ι, E.pairing_right, D.χ_mul, hb, mul_zero, zero_smul]
    | add x x' hx hx' => rw [map_add, LinearMap.add_apply, map_add, hx, hx', add_zero]
  | zero => intro x; simp
  | add k k' _ _ hk hk' => intro x; rw [map_add, map_add, hk, hk', add_zero]
  | smul c k _ hk => intro x; rw [map_smul, map_smul, hk, smul_zero]

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
theorem norm_χD_pairAlg_tmul_le (t : D.J) (v : E.Left) (m : N) (w : E.Right) (n : N) :
    ‖D.χD t (D.pairAlg E (v ⊗ₜ[ℂ] m) (w ⊗ₜ[ℂ] n))‖ ≤ (‖v‖ * ‖m‖) * (‖w‖ * ‖n‖) := by
  rw [pairAlg_tmul, D.χD_ι, norm_smul]
  calc ‖D.χ t (E.pairing v w)‖ * ‖m * n‖ ≤ (‖v‖ * ‖w‖) * (‖m‖ * ‖n‖) :=
        mul_le_mul ((D.norm_χ t _).trans (E.pairing_bound v w)) (norm_mul_le m n) (norm_nonneg _)
          (by positivity)
    _ = (‖v‖ * ‖m‖) * (‖w‖ * ‖n‖) := by ring

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
theorem norm_χD_pairAlg_le (t : D.J) (x : E.Left ⊗[ℂ] N) (y : E.Right ⊗[ℂ] N) :
    ‖D.χD t (D.pairAlg E x y)‖ ≤
      fiberNorm (D.sideK E.left t) x * fiberNorm (D.sideK E.right t) y := by
  have h1 : ∀ v m, ‖D.χD t (D.pairAlg E (v ⊗ₜ[ℂ] m) y)‖ ≤
      (‖v‖ * ‖m‖) * fiberNorm (D.sideK E.right t) y := fun v m =>
    norm_le_fiberNorm (D.sideK E.right t) ((D.χD t).toLinearMap ∘ₗ D.pairAlg E (v ⊗ₜ[ℂ] m))
      (fun k hk => D.χD_pairAlg_right E t k hk _) (by positivity)
      (fun w n => D.norm_χD_pairAlg_tmul_le E t v m w n) y
  exact (norm_le_fiberNorm (D.sideK E.left t) ((D.χD t).toLinearMap ∘ₗ (D.pairAlg E).flip y)
    (fun k hk => D.χD_pairAlg_left E t k hk y) (fiberNorm_nonneg _ _)
    (fun v m => (h1 v m).trans_eq (mul_comm _ _)) x).trans_eq (mul_comm _ _)

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] [CompleteSpace 𝒟] in
theorem norm_pairAlg_le (x : E.Left ⊗[ℂ] N) (y : E.Right ⊗[ℂ] N) :
    ‖D.pairAlg E x y‖ ≤ D.sideNorm E.left x * D.sideNorm E.right y :=
  D.norm_le _ _ (mul_nonneg (familyNorm_nonneg _ _) (familyNorm_nonneg _ _)) fun t =>
    (D.norm_χD_pairAlg_le E t x y).trans (mul_le_mul (fiberNorm_le_familyNorm _ t x)
      (fiberNorm_le_familyNorm _ t y) (fiberNorm_nonneg _ _) (familyNorm_nonneg _ _))

def pairRow (x : E.Left ⊗[ℂ] N) : D.Side E.right →L[ℂ] 𝒟 :=
  semiInto (D.sideNorm E.right) (D.pairAlg E x) (D.sideNorm E.left x) (D.norm_pairAlg_le E x)

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] in
theorem pairRow_emb (x : E.Left ⊗[ℂ] N) (y : E.Right ⊗[ℂ] N) :
    D.pairRow E x (semiEmb (D.sideNorm E.right) y) = D.pairAlg E x y :=
  semiInto_emb _ _ _ _ _

def pairRowL : E.Left ⊗[ℂ] N →ₗ[ℂ] (D.Side E.right →L[ℂ] 𝒟) where
  toFun := D.pairRow E
  map_add' x x' := semi_ext _ _ _ fun y => by
    rw [add_apply, pairRow_emb, pairRow_emb, pairRow_emb, map_add,
      LinearMap.add_apply]
  map_smul' c x := semi_ext _ _ _ fun y => by
    rw [smul_apply, pairRow_emb, pairRow_emb, map_smul, LinearMap.smul_apply,
      RingHom.id_apply]

def tensorPairing : D.Side E.left →L[ℂ] D.Side E.right →L[ℂ] 𝒟 :=
  semiInto (D.sideNorm E.left) (D.pairRowL E) 1 (fun x => by
    rw [one_mul]
    exact norm_semiInto_le _ _ (apply_nonneg _ _) _)

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] in
@[simp] theorem tensorPairing_tm (v : E.Left) (m : N) (w : E.Right) (n : N) :
    D.tensorPairing E (D.sideTm E.left v m) (D.sideTm E.right w n) = D.ι (E.pairing v w) (m * n) := by
  have h1 : D.tensorPairing E (D.sideTm E.left v m) = D.pairRow E (v ⊗ₜ[ℂ] m) :=
    semiInto_emb _ _ _ _ _
  rw [h1]
  exact (D.pairRow_emb E _ _).trans (D.pairAlg_tmul E v m w n)

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] in
theorem norm_tensorPairing_le : ‖D.tensorPairing E‖ ≤ 1 :=
  norm_semiInto_le _ _ zero_le_one _

omit [IsScalarTower ℂ N N] [SMulCommClass ℂ N N] [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟]
    [CompleteSpace 𝒟] in
theorem pair_ext {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (f g : D.Side E.left →L[ℂ] D.Side E.right →L[ℂ] Z)
    (h : ∀ v m w n, f (D.sideTm E.left v m) (D.sideTm E.right w n) =
      g (D.sideTm E.left v m) (D.sideTm E.right w n)) : f = g :=
  D.side_ext E.left f g fun v m => D.side_ext E.right _ _ fun w n => h v m w n

theorem tensorPairing_actL (hL : ∀ v, E.left D.e v = v) (a : 𝒟) (x : D.Side E.left)
    (y : D.Side E.right) : D.tensorPairing E (D.actL E hL a x) y = a * D.tensorPairing E x y := by
  have key : (D.tensorPairing E).comp (D.actL E hL a) =
      (ContinuousLinearMap.compL ℂ (D.Side E.right) 𝒟 𝒟 (ContinuousLinearMap.mul ℂ 𝒟 a)).comp
        (D.tensorPairing E) := by
    refine D.induction ?_ ?_ ?_ ?_ ?_ a
    · exact isClosed_eq (continuous_const.clm_comp (D.actL E hL).continuous)
        (((ContinuousLinearMap.compL ℂ (D.Side E.right) 𝒟 𝒟).continuous.comp
          (ContinuousLinearMap.mul ℂ 𝒟).continuous).clm_comp continuous_const)
    · simp
    · intro a b ha hb
      simp only [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ha, hb]
    · intro c a ha
      simp only [map_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ha]
    · intro φ m
      refine D.pair_ext E _ _ fun v k w n => ?_
      simp [D.ι_mul, E.pairing_left, mul_assoc]
  exact congrArg (fun F : D.Side E.left →L[ℂ] D.Side E.right →L[ℂ] 𝒟 => F x y) key

theorem tensorPairing_actR (hR : ∀ v, E.right D.e v = v) (a : 𝒟) (x : D.Side E.left)
    (y : D.Side E.right) : D.tensorPairing E x (D.actR E hR a y) = D.tensorPairing E x y * a := by
  have key : ((ContinuousLinearMap.compL ℂ (D.Side E.right) (D.Side E.right) 𝒟).flip
      (D.actR E hR a)).comp (D.tensorPairing E) =
      (ContinuousLinearMap.compL ℂ (D.Side E.right) 𝒟 𝒟 ((ContinuousLinearMap.mul ℂ 𝒟).flip a)).comp
        (D.tensorPairing E) := by
    refine D.induction ?_ ?_ ?_ ?_ ?_ a
    · exact isClosed_eq
        (((ContinuousLinearMap.compL ℂ (D.Side E.right) (D.Side E.right) 𝒟).flip.continuous.comp
          (D.actR E hR).continuous).clm_comp continuous_const)
        (((ContinuousLinearMap.compL ℂ (D.Side E.right) 𝒟 𝒟).continuous.comp
          (ContinuousLinearMap.mul ℂ 𝒟).flip.continuous).clm_comp continuous_const)
    · simp
    · intro a b ha hb
      simp only [map_add, ContinuousLinearMap.add_comp, ha, hb]
    · intro c a ha
      simp only [map_smul, ContinuousLinearMap.smul_comp, ha]
    · intro φ m
      refine D.pair_ext E _ _ fun v k w n => ?_
      simp [D.ι_mul, E.pairing_right, mul_assoc]
  exact congrArg (fun F : D.Side E.left →L[ℂ] D.Side E.right →L[ℂ] 𝒟 => F x y) key

omit [IsScalarTower ℂ 𝒟 𝒟] [SMulCommClass ℂ 𝒟 𝒟] in
theorem norm_tensorPairing_apply_le (x : D.Side E.left) (y : D.Side E.right) :
    ‖D.tensorPairing E x y‖ ≤ ‖x‖ * ‖y‖ :=
  calc ‖D.tensorPairing E x y‖ ≤ ‖D.tensorPairing E x‖ * ‖y‖ := (D.tensorPairing E x).le_opNorm y
    _ ≤ (‖D.tensorPairing E‖ * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right ((D.tensorPairing E).le_opNorm x) (norm_nonneg _)
    _ ≤ (1 * ‖x‖) * ‖y‖ := by gcongr; exact D.norm_tensorPairing_le E
    _ = ‖x‖ * ‖y‖ := by ring

def tensorPair (hL : ∀ v, E.left D.e v = v) (hR : ∀ v, E.right D.e v = v) : BanachPair ℂ 𝒟 where
  Left := D.Side E.left
  Right := D.Side E.right
  left := D.actL E hL
  right := D.actR E hR
  pairing := D.tensorPairing E
  left_mul a b x := by rw [D.actL_mul E hL a b]; rfl
  right_mul a b x := by rw [D.actR_mul E hR a b]; rfl
  pairing_left a x y := D.tensorPairing_actL E hL a x y
  pairing_right a x y := D.tensorPairing_actR E hR a x y
  pairing_bound x y := D.norm_tensorPairing_apply_le E x y

end CoeffData

end Bost.Lafforgue
