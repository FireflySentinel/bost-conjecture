module

public import Bost.Lafforgue.Banach.Cycle

@[expose] public section

noncomputable section
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

universe w

variable {κ : Type} [Fintype κ] [DecidableEq κ]

section Diag

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def l1Proj (k : κ) : PiLp 1 (fun _ : κ => X) →L[ℂ] X := PiLp.proj 1 (fun _ : κ => X) k

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem l1Proj_apply (k : κ) (ξ : PiLp 1 (fun _ : κ => X)) : l1Proj k ξ = ξ k := rfl

def l1Single (k : κ) : X →L[ℂ] PiLp 1 (fun _ : κ => X) :=
  (PiLp.continuousLinearEquiv 1 ℂ (fun _ : κ => X)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : κ => X) k)

omit [Fintype κ] in
@[simp] theorem l1Single_apply (k l : κ) (x : X) :
    l1Single k x l = (Pi.single k x : κ → X) l := rfl

def l1Diag (T : X →L[ℂ] X) : PiLp 1 (fun _ : κ => X) →L[ℂ] PiLp 1 (fun _ : κ => X) :=
  (PiLp.continuousLinearEquiv 1 ℂ (fun _ : κ => X)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.piMap fun _ => T).comp
      (PiLp.continuousLinearEquiv 1 ℂ (fun _ : κ => X)).toContinuousLinearMap)

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem l1Diag_apply (T : X →L[ℂ] X) (ξ : PiLp 1 (fun _ : κ => X)) (k : κ) :
    l1Diag T ξ k = T (ξ k) := rfl

omit [DecidableEq κ] in
theorem norm_l1Diag_le (T : X →L[ℂ] X) : ‖l1Diag (κ := κ) T‖ ≤ ‖T‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun ξ => ?_
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => T.le_opNorm (ξ k)

def l1DiagL : (X →L[ℂ] X) →L[ℂ] (PiLp 1 (fun _ : κ => X) →L[ℂ] PiLp 1 (fun _ : κ => X)) :=
  LinearMap.mkContinuous
    { toFun := l1Diag
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => PiLp.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => PiLp.ext fun _ => rfl } 1
    fun T => by
      rw [one_mul]
      exact norm_l1Diag_le T

omit [DecidableEq κ] in
@[simp] theorem l1DiagL_apply (T : X →L[ℂ] X) :
    (l1DiagL : (X →L[ℂ] X) →L[ℂ] (PiLp 1 (fun _ : κ => X) →L[ℂ] PiLp 1 (fun _ : κ => X))) T =
      l1Diag T := rfl

def supDiag (T : X →L[ℂ] X) : (κ → X) →L[ℂ] (κ → X) := ContinuousLinearMap.piMap fun _ => T

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem supDiag_apply (T : X →L[ℂ] X) (v : κ → X) (k : κ) : supDiag T v k = T (v k) := rfl

omit [DecidableEq κ] in
theorem norm_supDiag_le (T : X →L[ℂ] X) : ‖supDiag (κ := κ) T‖ ≤ ‖T‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  exact (T.le_opNorm (v k)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (norm_nonneg _))

def supDiagL : (X →L[ℂ] X) →L[ℂ] ((κ → X) →L[ℂ] (κ → X)) :=
  LinearMap.mkContinuous
    { toFun := supDiag
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    fun T => by
      rw [one_mul]
      exact norm_supDiag_le T

omit [DecidableEq κ] in
@[simp] theorem supDiagL_apply (T : X →L[ℂ] X) :
    (supDiagL : (X →L[ℂ] X) →L[ℂ] ((κ → X) →L[ℂ] (κ → X))) T = supDiag T := rfl

end Diag

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]

abbrev powPair (Z : BanachPair.{0, _, w, w} ℂ B) (κ : Type) [Fintype κ] [DecidableEq κ] :
    BanachPair.{0, _, w, w} ℂ B where
  Left := PiLp 1 (fun _ : κ => Z.Left)
  Right := κ → Z.Right
  left := l1DiagL.comp Z.left
  right := supDiagL.comp Z.right
  pairing := ∑ k, Z.pairing.bilinearComp (l1Proj k) (ContinuousLinearMap.proj k)
  left_mul a b x := PiLp.ext fun k => Z.left_mul a b (x k)
  right_mul a b x := funext fun k => Z.right_mul a b (x k)
  pairing_left a x y := by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, l1DiagL_apply, sum_apply,
      bilinearComp_apply, l1Proj_apply, l1Diag_apply, ContinuousLinearMap.proj_apply,
      Z.pairing_left, Finset.mul_sum]
  pairing_right a x y := by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, supDiagL_apply, sum_apply,
      bilinearComp_apply, l1Proj_apply, supDiag_apply, ContinuousLinearMap.proj_apply,
      Z.pairing_right, Finset.sum_mul]
  pairing_bound x y := by
    simp only [sum_apply, bilinearComp_apply, l1Proj_apply, ContinuousLinearMap.proj_apply]
    rw [PiLp.norm_eq_of_L1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact (Z.pairing_bound _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm y k) (norm_nonneg _))

variable {Z : BanachPair.{0, _, w, w} ℂ B}

@[simp] theorem powPair_left_apply (b : B) (ξ : (powPair Z κ).Left) (k : κ) :
    (powPair Z κ).left b ξ k = Z.left b (ξ k) := rfl

@[simp] theorem powPair_right_apply (b : B) (v : (powPair Z κ).Right) (k : κ) :
    (powPair Z κ).right b v k = Z.right b (v k) := rfl

theorem powPair_pairing_apply (ξ : (powPair Z κ).Left) (v : (powPair Z κ).Right) :
    (powPair Z κ).pairing ξ v = ∑ k, Z.pairing (ξ k) (v k) := by
  simp only [powPair, sum_apply, bilinearComp_apply, l1Proj_apply, ContinuousLinearMap.proj_apply]

def elemOpL (k l : κ) : Z.Operator →L[ℂ] (powPair Z κ).Operator :=
  (((compL ℂ (PiLp 1 (fun _ : κ => Z.Left)) Z.Left (PiLp 1 (fun _ : κ => Z.Left))
      (l1Single l)).comp
    ((compL ℂ (PiLp 1 (fun _ : κ => Z.Left)) Z.Left Z.Left).flip (l1Proj k))).comp
      (ContinuousLinearMap.fst ℂ (Z.Left →L[ℂ] Z.Left) (Z.Right →L[ℂ] Z.Right))).prod
    (((compL ℂ (κ → Z.Right) Z.Right (κ → Z.Right)
      (ContinuousLinearMap.single ℂ (fun _ : κ => Z.Right) k)).comp
      ((compL ℂ (κ → Z.Right) Z.Right Z.Right).flip (ContinuousLinearMap.proj l))).comp
        (ContinuousLinearMap.snd ℂ (Z.Left →L[ℂ] Z.Left) (Z.Right →L[ℂ] Z.Right)))

def matOp (M : Matrix κ κ Z.Operator) : (powPair Z κ).Operator := ∑ k, ∑ l, elemOpL k l (M k l)

theorem elemOpL_left_apply (k l : κ) (T : Z.Operator) (ξ : (powPair Z κ).Left) (j : κ) :
    (elemOpL k l T).1 ξ j = (Pi.single l (T.1 (ξ k)) : κ → Z.Left) j := rfl

theorem elemOpL_right_apply (k l : κ) (T : Z.Operator) (v : (powPair Z κ).Right) (j : κ) :
    (elemOpL k l T).2 v j = (Pi.single k (T.2 (v l)) : κ → Z.Right) j := rfl

theorem matOp_left_apply (M : Matrix κ κ Z.Operator) (ξ : (powPair Z κ).Left) (l : κ) :
    (matOp M).1 ξ l = ∑ k, (M k l).1 (ξ k) := by
  simp only [matOp, Prod.fst_sum, _root_.sum_apply]
  change l1Proj l (∑ k, ∑ j, (elemOpL k j (M k j)).1 ξ) = _
  simp only [map_sum, l1Proj_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    (∑ j, (elemOpL k j (M k j)).1 ξ l) =
        ∑ j, (Pi.single j ((M k j).1 (ξ k)) : κ → Z.Left) l :=
      Finset.sum_congr rfl fun j _ => elemOpL_left_apply k j (M k j) ξ l
    _ = _ := by
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp

theorem matOp_right_apply (M : Matrix κ κ Z.Operator) (v : (powPair Z κ).Right) (k : κ) :
    (matOp M).2 v k = ∑ l, (M k l).2 (v l) := by
  simp only [matOp, Prod.snd_sum, _root_.sum_apply, Finset.sum_apply]
  calc
    (∑ j, ∑ l, (elemOpL j l (M j l)).2 v k) =
        ∑ j, ∑ l, (Pi.single j ((M j l).2 (v l)) : κ → Z.Right) k :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => elemOpL_right_apply j l (M j l) v k
    _ = _ := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp

theorem continuous_matOp : Continuous (matOp (Z := Z) (κ := κ)) :=
  continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
    (elemOpL k l).continuous.comp ((continuous_apply l).comp (continuous_apply k))

theorem matOp_sub (M N : Matrix κ κ Z.Operator) : matOp (M - N) = matOp M - matOp N := by
  simp only [matOp, Matrix.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem compose_matOp (M N : Matrix κ κ Z.Operator) :
    composeOperator (matOp M) (matOp N) =
      matOp (fun k l => ∑ m, composeOperator (M k m) (N m l)) := by
  let MN : Matrix κ κ Z.Operator := fun k l => ∑ m, composeOperator (M k m) (N m l)
  change composeOperator (matOp M) (matOp N) = matOp MN
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro ξ
    apply PiLp.ext
    intro l
    change (matOp N).1 ((matOp M).1 ξ) l = (matOp MN).1 ξ l
    rw [matOp_left_apply N, matOp_left_apply MN]
    simp only [matOp_left_apply M, MN, composeOperator, mul_apply_eq_comp, Prod.fst_sum,
      _root_.sum_apply, map_sum]
    exact Finset.sum_comm
  · apply ContinuousLinearMap.ext
    intro v
    funext k
    change (matOp M).2 ((matOp N).2 v) k = (matOp MN).2 v k
    rw [matOp_right_apply M, matOp_right_apply MN]
    simp only [matOp_right_apply N, MN, composeOperator, mul_apply_eq_comp, Prod.snd_sum,
      _root_.sum_apply, map_sum]
    exact Finset.sum_comm

theorem isModuleOperator_matOp {M : Matrix κ κ Z.Operator} (h : ∀ k l, Z.IsModuleOperator (M k l)) :
    (powPair Z κ).IsModuleOperator (matOp M) where
  left_linear b ξ := by
    apply PiLp.ext
    intro l
    change (matOp M).1 ((powPair Z κ).left b ξ) l =
      (powPair Z κ).left b ((matOp M).1 ξ) l
    rw [matOp_left_apply M]
    change (∑ k, (M k l).1 (Z.left b (ξ k))) = Z.left b ((matOp M).1 ξ l)
    rw [matOp_left_apply M, map_sum]
    exact Finset.sum_congr rfl fun k _ => (h k l).left_linear b (ξ k)
  right_linear b v := by
    funext k
    change (matOp M).2 ((powPair Z κ).right b v) k =
      (powPair Z κ).right b ((matOp M).2 v) k
    rw [matOp_right_apply M]
    change (∑ l, (M k l).2 (Z.right b (v l))) = Z.right b ((matOp M).2 v k)
    rw [matOp_right_apply M, map_sum]
    exact Finset.sum_congr rfl fun l _ => (h k l).right_linear b (v l)
  pairing ξ v := by
    change (powPair Z κ).pairing ((matOp M).1 ξ) v =
      (powPair Z κ).pairing ξ ((matOp M).2 v)
    rw [powPair_pairing_apply, powPair_pairing_apply]
    simp only [matOp_left_apply M, matOp_right_apply M, map_sum,
      _root_.sum_apply, (h _ _).pairing]
    exact Finset.sum_comm

theorem elemOpL_rankOne (k l : κ) (x : Z.Right) (y : Z.Left) :
    elemOpL k l (Z.rankOne x y) = (powPair Z κ).rankOne (Pi.single k x : κ → Z.Right) (l1Single l y) := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro ξ
    apply PiLp.ext
    intro j
    rw [elemOpL_left_apply, (powPair Z κ).rankOne_left, powPair_left_apply, powPair_pairing_apply,
      l1Single_apply, Finset.sum_eq_single k]
    · by_cases hj : j = l
      · subst j
        simp
      · simp [hj]
    · intro b _ hb
      simp [hb]
    · simp
  · apply ContinuousLinearMap.ext
    intro v
    funext j
    rw [elemOpL_right_apply, (powPair Z κ).rankOne_right, powPair_right_apply, powPair_pairing_apply,
      Finset.sum_eq_single l]
    · by_cases hj : j = k
      · subst j
        simp
      · simp [hj]
    · intro b _ hb
      simp [l1Single_apply, hb]
    · simp

theorem elemOpL_mem_compact (k l : κ) {T : Z.Operator} (hT : T ∈ Z.compactOperators) :
    elemOpL k l T ∈ (powPair Z κ).compactOperators := by
  apply closure_minimal _ ((powPair Z κ).isClosed_compactOperators.preimage (elemOpL k l).continuous) hT
  intro S hS
  change S ∈ Submodule.span ℂ (Set.range fun p : Z.Right × Z.Left => Z.rankOne p.1 p.2) at hS
  change elemOpL k l S ∈ (powPair Z κ).compactOperators
  induction hS using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hS
    rw [elemOpL_rankOne]
    exact (powPair Z κ).rankOne_mem_compact _ _
  | zero => rw [map_zero]; exact (powPair Z κ).compactOperators.zero_mem
  | add S T _ _ hS hT => rw [map_add]; exact (powPair Z κ).compactOperators.add_mem hS hT
  | smul c S _ hS => rw [map_smul]; exact (powPair Z κ).compactOperators.smul_mem c hS

theorem matOp_mem_compact {M : Matrix κ κ Z.Operator} (h : ∀ k l, M k l ∈ Z.compactOperators) :
    matOp M ∈ (powPair Z κ).compactOperators :=
  (powPair Z κ).compactOperators.sum_mem fun k _ =>
    (powPair Z κ).compactOperators.sum_mem fun l _ => elemOpL_mem_compact k l (h k l)

end Bost.Lafforgue
