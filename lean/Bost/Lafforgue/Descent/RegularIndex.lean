module

public import Bost.Lafforgue.Descent.IndexMain
public import Bost.Lafforgue.Descent.IndexEquivalence
public import Bost.Lafforgue.Descent.Pow
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.TopK Bost.Spec Matrix

namespace Bost.Lafforgue.RegularIndex

set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [CompleteSpace B]
  {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

local notation "D" => BanachUnitization ℂ B
local notation "Z" => powPair (regularPair ℂ B) κ
local notation "K" => κ ⊕ σ

omit [CompleteSpace B] in
theorem includeIdeal_idealPart (d : D) (hd : scalarQuotient ℂ d = 0) :
    includeIdeal ℂ (idealPart d) = d := by
  apply ofLp_injective 1
  apply Unitization.ext
  · exact (includeIdeal_fst _).trans hd.symm
  · exact includeIdeal_second ℂ _

omit [CompleteSpace B] in
theorem includeIdeal_inj (x y : B) (h : includeIdeal ℂ x = (includeIdeal ℂ y : D)) : x = y :=
  congrArg idealPart h

omit [CompleteSpace B] in
theorem unit_mul_include (d : D) (b : B) :
    d * includeIdeal ℂ b = includeIdeal ℂ ((ofLp d).fst • b + (ofLp d).snd * b) := by
  apply ofLp_injective 1
  apply Unitization.ext
  · rw [unitization_mul, Unitization.fst_mul, includeIdeal_fst, includeIdeal_fst, mul_zero]
  · rw [unitization_mul, Unitization.snd_mul, includeIdeal_second, includeIdeal_fst, includeIdeal_second,
      zero_smul, add_zero]

def regEntry (d : D) : (regularPair ℂ B).Operator :=
  scalarQuotient ℂ d • operatorId (regularPair ℂ B) + regularOperator ℂ B (idealPart d)

def regMat (P : Matrix κ κ D) : (Z).Operator :=
  matOp fun i j => regEntry (P i j)

theorem regMat_right (P : Matrix κ κ D) (v : (Z).Right) (i : κ) :
    (regMat P).2 v i = ∑ j, (regEntry (P i j)).2 (v j) :=
  matOp_right_apply _ v i

def vecOp {n m : Type} [Fintype n] (M : Matrix m n D) : (n → D) →L[ℂ] (m → D) :=
  ContinuousLinearMap.pi fun i => ∑ j, (ContinuousLinearMap.mul ℂ D (M i j)).comp
    (ContinuousLinearMap.proj j)

omit [CompleteSpace B] in
theorem vecOp_apply {n m : Type} [Fintype n] (M : Matrix m n D) (v : n → D) (i : m) :
    vecOp M v i = (M *ᵥ v) i := by
  simp [vecOp, Matrix.mulVec, dotProduct, _root_.sum_apply]

omit [DecidableEq κ] [DecidableEq σ] [CompleteSpace B] in
theorem vecOp_mul (M N : Matrix K K D) :
    vecOp (M * N) = vecOp M * vecOp N := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  rw [mul_apply_eq_comp, vecOp_apply, vecOp_apply]
  have h : vecOp N v = N *ᵥ v := funext (vecOp_apply N v)
  rw [h, mulVec_mulVec]

omit [DecidableEq κ] [DecidableEq σ] [CompleteSpace B] in
theorem vecOp_add (M N : Matrix K K D) : vecOp (M + N) = vecOp M + vecOp N := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  simp only [_root_.add_apply, Pi.add_apply, vecOp_apply, Matrix.add_mulVec]

omit [DecidableEq κ] [DecidableEq σ] [CompleteSpace B] in
theorem vecOp_sub (M N : Matrix K K D) : vecOp (M - N) = vecOp M - vecOp N := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  simp only [_root_.sub_apply, Pi.sub_apply, vecOp_apply, Matrix.sub_mulVec]

omit [DecidableEq κ] [DecidableEq σ] [CompleteSpace B] in
theorem vecOp_zero : vecOp (0 : Matrix K K D) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  simp [vecOp_apply]

def encR : YR Z σ →L[ℂ] (K → D) :=
  ContinuousLinearMap.pi fun i => Sum.elim
    (fun k => inrL.comp ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ _ _)))
    (fun k => (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ _ _)) i

def encL (ξ : YL Z σ) : K → D :=
  Sum.elim (fun i => includeIdeal ℂ (ξ.1 i)) ξ.2

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem encR_inl (w : YR Z σ) (i : κ) : encR w (Sum.inl i) = includeIdeal ℂ (w.1 i) := rfl
omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem encR_inr (w : YR Z σ) (i : σ) : encR w (Sum.inr i) = w.2 i := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem encR_injective : Function.Injective (encR (B := B) (κ := κ) (σ := σ)) := by
  intro w z h
  apply Prod.ext
  · funext i
    exact includeIdeal_inj _ _ (congrFun h (Sum.inl i))
  · funext i
    exact congrFun h (Sum.inr i)

omit [DecidableEq σ] in
theorem ypair_enc (ξ : YL Z σ) (w : YR Z σ) :
    ypair ξ w = encL ξ ⬝ᵥ encR w := by
  rw [ypair_apply, dpairL_apply, powPair_pairing_apply, dotProduct, Fintype.sum_sum_type, map_sum]
  simp only [encL, Sum.elim_inl, Sum.elim_inr, encR_inl, encR_inr]
  congr 1
  exact Finset.sum_congr rfl fun i _ => map_mul (includeIdeal ℂ) (ξ.1 i) (w.1 i)

omit [DecidableEq σ] in
theorem encR_yact (w : YR Z σ) (d : D) (i : K) :
    encR (yact w d) i = encR w i * d := by
  rcases i with i | i
  · rw [encR_inl, encR_inl, includeIdeal_mul_unit]
    change includeIdeal ℂ ((ractL Z d w.1) i) = _
    rw [ractL_apply]
    simp
  · rfl

omit [DecidableEq σ] in
theorem intw_rank (y : YR Z σ) (ξ : YL Z σ) :
    Intw encR (yrank y ξ) (vecOp (fun i j : K => encR y i * encL ξ j)) := fun w => by
  funext i
  rw [vecOp_apply, yrank_apply, encR_yact, ypair_enc, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
  simp only [mul_assoc]

omit [DecidableEq σ] in
theorem intw_emb (P : Matrix κ κ D) :
    Intw encR (embZ (regMat P).2) (vecOp (Matrix.fromBlocks P 0 0 (0 : Matrix σ σ D))) := fun w => by
  funext i
  rw [vecOp_apply]
  rcases i with i | i
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, encR_inl, embZ_apply, unit_mul_include]
    rw [regMat_right P w.1 i, map_sum]
    rfl
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp

theorem intw_iota :
    Intw (encR (B := B) (κ := κ) (σ := σ)) iotaD
      (vecOp (Matrix.fromBlocks 0 0 0 (1 : Matrix σ σ D))) := fun w => by
  funext i
  rw [vecOp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rcases i with i | i
  · simp
    change (0 : D) = includeIdeal ℂ (0 : B)
    exact (map_zero _).symm
  · simp [Matrix.one_apply]

def Represents (T : YR Z σ →L[ℂ] YR Z σ) (M : Matrix K K D) : Prop :=
  Intw encR T (vecOp M)

omit [DecidableEq σ] in
theorem Represents.add {T S : YR Z σ →L[ℂ] YR Z σ} {M N : Matrix K K D}
    (hT : Represents T M) (hS : Represents S N) : Represents (T + S) (M + N) := by
  unfold Represents at *
  rw [vecOp_add]
  exact hT.add hS

omit [DecidableEq σ] in
theorem Represents.sub {T S : YR Z σ →L[ℂ] YR Z σ} {M N : Matrix K K D}
    (hT : Represents T M) (hS : Represents S N) : Represents (T - S) (M - N) := by
  unfold Represents at *
  rw [vecOp_sub]
  exact hT.sub hS

omit [DecidableEq σ] in
theorem Represents.mul {T S : YR Z σ →L[ℂ] YR Z σ} {M N : Matrix K K D}
    (hT : Represents T M) (hS : Represents S N) : Represents (T * S) (M * N) := by
  unfold Represents at *
  rw [vecOp_mul]
  exact hT.mul hS

omit [DecidableEq σ] in
theorem Represents.eq_zero {T : YR Z σ →L[ℂ] YR Z σ} (hT : Represents T (0 : Matrix K K D)) :
    T = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  apply encR_injective
  have h := hT w
  rw [vecOp_zero, _root_.zero_apply] at h
  exact h.symm.trans (by simp)

omit [DecidableEq σ] in
theorem Represents.eq_of_same {T S : YR Z σ →L[ℂ] YR Z σ} {M : Matrix K K D}
    (hT : Represents T M) (hS : Represents S M) : T = S := by
  apply ContinuousLinearMap.ext
  intro w
  apply encR_injective
  exact (hT w).symm.trans (hS w)

def rowMatrix (y : σ → (Z).Right) : Matrix K K D :=
  Matrix.fromBlocks 0 (fun i j => includeIdeal ℂ (y j i)) 0 0

def colMatrix (ξ : σ → (Z).Left) : Matrix K K D :=
  Matrix.fromBlocks 0 0 (fun i j => includeIdeal ℂ (ξ i j)) 0

theorem rep_row (y : σ → (Z).Right) : Represents (rowOp y) (rowMatrix y) := fun w => by
  funext i
  rw [vecOp_apply, rowOp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rcases i with i | i
  · simp only [rowMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add, encR_inl, encR_inr, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [includeIdeal_mul_unit, ractL_apply]
      simp
  · simp [rowMatrix]

theorem rep_col (ξ : σ → (Z).Left) : Represents (colOp ξ) (colMatrix ξ) := fun w => by
  funext i
  rw [vecOp_apply, colOp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rcases i with i | i
  · simp [colMatrix]
    change (0 : D) = includeIdeal ℂ (0 : B)
    exact (map_zero _).symm
  · simp only [colMatrix, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, encR_inl, encR_inr]
    rw [dpairL_apply, powPair_pairing_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul (includeIdeal ℂ) ((ξ i) j) (w.1 j)).symm

omit [DecidableEq σ] in
theorem rep_emb (P : Matrix κ κ D) :
    Represents (embZ (regMat P).2) (Matrix.fromBlocks P 0 0 (0 : Matrix σ σ D)) := intw_emb P

theorem rep_iota :
    Represents (iotaD : YR Z σ →L[ℂ] YR Z σ) (Matrix.fromBlocks 0 0 0 (1 : Matrix σ σ D)) := intw_iota

def columns (b : Matrix κ κ D) : κ → (Z).Right := fun j i => idealPart (b i j)

def rows (b : Matrix κ κ D) : κ → (Z).Left := fun i => toLp 1 (fun j => idealPart (b i j))

theorem continuous_columns : Continuous (columns (B := B) (κ := κ)) :=
  continuous_pi fun j => continuous_pi fun i => idealPart.continuous.comp
    ((continuous_apply j).comp (continuous_apply i))

theorem continuous_rows : Continuous (rows (B := B) (κ := κ)) :=
  continuous_pi fun i => (PiLp.continuousLinearEquiv 1 ℂ (fun _ : κ => B)).symm.continuous.comp
    (continuous_pi fun j => idealPart.continuous.comp ((continuous_apply j).comp (continuous_apply i)))

theorem rowMatrix_columns (b : Matrix κ κ D) (hb : ∀ i j, scalarQuotient ℂ (b i j) = 0) :
    rowMatrix (σ := κ) (columns b) = Matrix.fromBlocks 0 b 0 0 := by
  unfold rowMatrix
  congr 1
  apply Matrix.ext
  intro i j
  exact includeIdeal_idealPart _ (hb _ _)

theorem colMatrix_rows (b : Matrix κ κ D) (hb : ∀ i j, scalarQuotient ℂ (b i j) = 0) :
    colMatrix (σ := κ) (rows b) = Matrix.fromBlocks 0 0 b 0 := by
  unfold colMatrix
  congr 1
  apply Matrix.ext
  intro i j
  exact includeIdeal_idealPart _ (hb _ _)

omit [CompleteSpace B] in
theorem norm_zero_yr (Z₀ : BanachPair ℂ B) (τ : Type) [Fintype τ] :
    ‖(0 : YR Z₀ τ →L[ℂ] YR Z₀ τ)‖ = 0 := _root_.norm_zero

section ExactIndex

local notation "N" => κ ⊕ κ

def embM (P : Matrix κ κ D) : Matrix N N D := Matrix.fromBlocks P 0 0 0

def freeM : Matrix N N D := Matrix.fromBlocks 0 0 0 1

def rowM (b : Matrix κ κ D) : Matrix N N D := Matrix.fromBlocks 0 b 0 0

def colM (b : Matrix κ κ D) : Matrix N N D := Matrix.fromBlocks 0 0 b 0

def E (P : Matrix κ κ D) : Matrix N N D := embM P + freeM

def F (P Q : Matrix κ κ D) : Matrix N N D := embM Q * (embM P + rowM (P - Q))

def G (P Q : Matrix κ κ D) : Matrix N N D := (embM P + colM (P - Q)) * embM Q

def qM (P Q : Matrix κ κ D) : Matrix N N D := E P - G P Q * F P Q

omit [CompleteSpace B] [Fintype κ] [DecidableEq κ] in
theorem fromBlocks_sub_eq (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Matrix κ κ D) :
    Matrix.fromBlocks A₁ A₂ A₃ A₄ - Matrix.fromBlocks B₁ B₂ B₃ B₄ =
      Matrix.fromBlocks (A₁ - B₁) (A₂ - B₂) (A₃ - B₃) (A₄ - B₄) := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> rfl

omit [CompleteSpace B] in
theorem residual_zero (P Q : Matrix κ κ D) (hp : P * P = P) (hq : Q * Q = Q) :
    embM Q * (embM Q - embM Q * embM P * embM Q - rowM (P - Q) * colM (P - Q)) * embM Q = 0 := by
  have hp' (x : Matrix κ κ D) : P * (P * x) = P * x := by rw [← mul_assoc, hp]
  have hq' (x : Matrix κ κ D) : Q * (Q * x) = Q * x := by rw [← mul_assoc, hq]
  have h : Q * (Q - Q * P * Q - (P - Q) * (P - Q)) * Q = 0 := by
    noncomm_ring [hp, hq, hp', hq']
  simp only [embM, rowM, colM, fromBlocks_sub_eq, Matrix.fromBlocks_multiply, zero_mul, mul_zero, add_zero,
    zero_add, sub_zero, h]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

omit [CompleteSpace B] in
theorem E_idem (P : Matrix κ κ D) (hp : P * P = P) : E P * E P = E P := by
  simp [E, embM, freeM, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, hp]

omit [CompleteSpace B] in
theorem F_formula (P Q : Matrix κ κ D) : F P Q = Matrix.fromBlocks (Q * P) (Q * (P - Q)) 0 0 := by
  simp [F, embM, rowM, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]

omit [CompleteSpace B] in
theorem G_formula (P Q : Matrix κ κ D) : G P Q = Matrix.fromBlocks (P * Q) 0 ((P - Q) * Q) 0 := by
  simp [G, embM, colM, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]

omit [CompleteSpace B] in
theorem FG_eq (P Q : Matrix κ κ D) (hp : P * P = P) (hq : Q * Q = Q) :
    F P Q * G P Q = embM Q := by
  have h : Q * P * (P * Q) + Q * (P - Q) * ((P - Q) * Q) = Q := by
    have hp' (x : Matrix κ κ D) : P * (P * x) = P * x := by rw [← mul_assoc, hp]
    have hq' (x : Matrix κ κ D) : Q * (Q * x) = Q * x := by rw [← mul_assoc, hq]
    noncomm_ring [hp, hq, hp', hq']
  simp [F_formula, G_formula, embM, Matrix.fromBlocks_multiply, h]

omit [CompleteSpace B] in
theorem EG_eq (P Q : Matrix κ κ D) (hp : P * P = P) : E P * G P Q = G P Q := by
  simp [E, embM, freeM, G_formula, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, ← mul_assoc, hp]

omit [CompleteSpace B] in
theorem FE_eq (P Q : Matrix κ κ D) (hp : P * P = P) : F P Q * E P = F P Q := by
  simp [E, embM, freeM, F_formula, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, mul_assoc, hp]

omit [CompleteSpace B] in
theorem QF_eq (P Q : Matrix κ κ D) (hq : Q * Q = Q) : embM Q * F P Q = F P Q := by
  simp [embM, F_formula, Matrix.fromBlocks_multiply, ← mul_assoc, hq]

omit [CompleteSpace B] in
theorem GQ_eq (P Q : Matrix κ κ D) (hq : Q * Q = Q) : G P Q * embM Q = G P Q := by
  simp [embM, G_formula, Matrix.fromBlocks_multiply, mul_assoc, hq]

omit [CompleteSpace B] in
theorem qM_idem (P Q : Matrix κ κ D) (hp : P * P = P) (hq : Q * Q = Q) :
    qM P Q * qM P Q = qM P Q := by
  have h₁ : E P * (G P Q * F P Q) = G P Q * F P Q := by rw [← mul_assoc, EG_eq _ _ hp]
  have h₂ : G P Q * F P Q * E P = G P Q * F P Q := by rw [mul_assoc, FE_eq _ _ hp]
  have h₃ : G P Q * F P Q * (G P Q * F P Q) = G P Q * F P Q := by
    rw [mul_assoc, ← mul_assoc (F P Q), FG_eq _ _ hp hq, QF_eq _ _ hq]
  simp only [qM, sub_mul, mul_sub, E_idem _ hp, h₁, h₂, h₃]
  abel

omit [CompleteSpace B] in
theorem qM_boundary (Q : Matrix κ κ D) (hq : Q * Q = Q) : qM Q Q = freeM := by
  simp [qM, E, F_formula, G_formula, embM, freeM, Matrix.fromBlocks_add, fromBlocks_sub_eq,
    Matrix.fromBlocks_multiply, hq]

omit [CompleteSpace B] in
theorem qM_formula (P Q : Matrix κ κ D) :
    qM P Q = Matrix.fromBlocks (P - P * Q * (Q * P)) (-(P * Q * (Q * (P - Q))))
      (-((P - Q) * Q * (Q * P))) (1 - (P - Q) * Q * (Q * (P - Q))) := by
  simp [qM, E, embM, freeM, F_formula, G_formula, Matrix.fromBlocks_add,
    Matrix.fromBlocks_multiply, fromBlocks_sub_eq]

omit [CompleteSpace B] [Fintype κ] [DecidableEq κ] in
theorem scalar_map_blocks (A₁ A₂ A₃ A₄ : Matrix κ κ D) :
    (Matrix.fromBlocks A₁ A₂ A₃ A₄).map (scalarQuotient ℂ (I := B)) =
      Matrix.fromBlocks (A₁.map (scalarQuotient ℂ (I := B))) (A₂.map (scalarQuotient ℂ (I := B)))
        (A₃.map (scalarQuotient ℂ (I := B))) (A₄.map (scalarQuotient ℂ (I := B))) := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> rfl

omit [CompleteSpace B] in
theorem scalar_qM (P Q : Matrix κ κ D) (hq : Q * Q = Q)
    (hscalar : P.map (scalarQuotient ℂ (I := B)) = Q.map (scalarQuotient ℂ (I := B))) :
    (qM P Q).map (scalarQuotient ℂ (I := B)) = (freeM (B := B) (κ := κ)).map (scalarQuotient ℂ (I := B)) := by
  let φ : Matrix κ κ D →+* Matrix κ κ ℂ := (scalarQuotient ℂ (I := B)).toRingHom.mapMatrix
  change φ P = φ Q at hscalar
  have hq' : φ Q * φ Q = φ Q := by rw [← map_mul, hq]
  rw [qM_formula, scalar_map_blocks, freeM, scalar_map_blocks]
  change Matrix.fromBlocks (φ (P - P * Q * (Q * P))) (φ (-(P * Q * (Q * (P - Q)))))
    (φ (-((P - Q) * Q * (Q * P)))) (φ (1 - (P - Q) * Q * (Q * (P - Q)))) =
      Matrix.fromBlocks (φ 0) (φ 0) (φ 0) (φ 1)
  simp only [map_sub, map_mul, map_neg, map_one, map_zero, hscalar,
    sub_self, zero_mul, mul_zero, sub_zero, neg_zero, hq']

def decodeR (w : N → D) : YR Z κ :=
  (fun i => idealPart (w (Sum.inl i)), fun i => w (Sum.inr i))

def decodeL (w : N → D) : YL Z κ :=
  (toLp 1 (fun i => idealPart (w (Sum.inl i))), fun i => w (Sum.inr i))

theorem encR_decodeR (w : N → D) (h : ∀ i : κ, scalarQuotient ℂ (w (Sum.inl i)) = 0) :
    encR (decodeR w) = w := by
  funext i
  rcases i with i | i
  · exact includeIdeal_idealPart _ (h i)
  · rfl

theorem encL_decodeL (w : N → D) (h : ∀ i : κ, scalarQuotient ℂ (w (Sum.inl i)) = 0) :
    encL (decodeL w) = w := by
  funext i
  rcases i with i | i
  · exact includeIdeal_idealPart _ (h i)
  · rfl

theorem continuous_decodeR : Continuous (decodeR (κ := κ) (B := B)) :=
  (continuous_pi fun i => idealPart.continuous.comp (continuous_apply (Sum.inl i))).prodMk
    (continuous_pi fun i => continuous_apply (Sum.inr i))

theorem continuous_decodeL : Continuous (decodeL (κ := κ) (B := B)) :=
  ((PiLp.continuousLinearEquiv 1 ℂ (fun _ : κ => B)).symm.continuous.comp
    (continuous_pi fun i => idealPart.continuous.comp (continuous_apply (Sum.inl i)))).prodMk
    (continuous_pi fun i => continuous_apply (Sum.inr i))

variable {X : Type*} [TopologicalSpace X] {A : Set X} (π : IndexProblem (powPair (regularPair ℂ B) κ) X A)
  (p q : C(X, Idempotent (BanachUnitization ℂ B) κ))

def differenceMat (x : X) : Matrix κ κ D := (p x).val - (q x).val

omit [CompleteSpace B] [DecidableEq κ] in
theorem continuous_differenceMat : Continuous (differenceMat p q) :=
  p.continuous.subtype_val.sub q.continuous.subtype_val

variable (hP : ∀ (x : X), (π.P x).2 = (regMat (κ := κ) (p x).val).2)
  (hQ : ∀ (x : X), (π.Q x).2 = (regMat (κ := κ) (q x).val).2)
  (hscalar : ∀ x i j, scalarQuotient ℂ ((p x).val i j) = scalarQuotient ℂ ((q x).val i j))
  (hboundary : ∀ x ∈ A, p x = q x)

include hscalar in
omit [CompleteSpace B] [DecidableEq κ] in
theorem scalar_differenceMat (x : X) (i j : κ) :
    scalarQuotient ℂ (differenceMat p q x i j) = 0 := by
  change scalarQuotient ℂ ((p x).val i j - (q x).val i j) = 0
  rw [map_sub, hscalar x i j, sub_self]

include hP hQ hscalar in
theorem exact_residual (x : X) :
    embZ (π.Q x).2 *
      (kOp (π.P x).2 (π.Q x).2 - rowOp (columns (differenceMat p q x)) * colOp (rows (differenceMat p q x))) *
        embZ (π.Q x).2 = 0 := by
  rw [hP x, hQ x]
  have hp := rep_emb (σ := κ) (p x).val
  have hq := rep_emb (σ := κ) (q x).val
  have hy := rep_row (columns (differenceMat p q x))
  have hξ := rep_col (rows (differenceMat p q x))
  rw [rowMatrix_columns _ (scalar_differenceMat p q hscalar x)] at hy
  rw [colMatrix_rows _ (scalar_differenceMat p q hscalar x)] at hξ
  have h := (hq.mul ((hq.sub ((hq.mul hp).mul hq)).sub (hy.mul hξ))).mul hq
  change Represents _ (embM (q x).val * (embM (q x).val -
    embM (q x).val * embM (p x).val * embM (q x).val -
      rowM ((p x).val - (q x).val) * colM ((p x).val - (q x).val)) * embM (q x).val) at h
  rw [residual_zero _ _ (p x).property (q x).property] at h
  exact h.eq_zero

def exactStep (hP : ∀ (x : X), (π.P x).2 = (regMat (κ := κ) (p x).val).2)
    (hQ : ∀ (x : X), (π.Q x).2 = (regMat (κ := κ) (q x).val).2)
    (hscalar : ∀ x i j, scalarQuotient ℂ ((p x).val i j) = scalarQuotient ℂ ((q x).val i j))
    (hboundary : ∀ x ∈ A, p x = q x) : StepOne π κ where
  y x := columns (differenceMat p q x)
  ξ x := rows (differenceMat p q x)
  continuous_y := continuous_columns.comp (continuous_differenceMat p q)
  continuous_ξ := continuous_rows.comp (continuous_differenceMat p q)
  small_v x := by
    rw [exact_residual π p q hP hQ hscalar x]
    calc
      ‖(0 : YR Z κ →L[ℂ] YR Z κ)‖ = 0 := norm_zero_yr Z κ
      _ < 1 := one_pos
  boundary_y x hx := by
    rw [differenceMat, hboundary x hx, sub_self]
    funext i j
    simp [columns]
    rfl
  boundary_ξ x hx := by
    rw [differenceMat, hboundary x hx, sub_self]
    funext i
    apply PiLp.ext
    intro j
    simp [rows]

theorem exactStep_rep (x : X) :
    Represents ((exactStep π p q hP hQ hscalar hboundary).q x) (qM (p x).val (q x).val) := by
  let s := exactStep π p q hP hQ hscalar hboundary
  have hv : vOp (π.P x).2 (π.Q x).2 (s.y x) (s.ξ x) = 1 := by
    change 1 - embZ (π.Q x).2 * (kOp (π.P x).2 (π.Q x).2 -
      rowOp (columns (differenceMat p q x)) * colOp (rows (differenceMat p q x))) * embZ (π.Q x).2 = 1
    rw [exact_residual π p q hP hQ hscalar x, sub_zero]
  have hp := rep_emb (σ := κ) (p x).val
  have hq := rep_emb (σ := κ) (q x).val
  have hy := rep_row (columns (differenceMat p q x))
  have hξ := rep_col (rows (differenceMat p q x))
  rw [rowMatrix_columns _ (scalar_differenceMat p q hscalar x)] at hy
  rw [colMatrix_rows _ (scalar_differenceMat p q hscalar x)] at hξ
  change Represents (qOp (π.P x).2 (π.Q x).2 (s.y x) (s.ξ x)) _
  rw [qOp, gOp, fOp, hv, Ring.inverse_one, mul_one, hP x, hQ x]
  exact (hp.add rep_iota).sub (((hp.add hξ).mul hq).mul (hq.mul (hp.add hy)))

def matrixFamily : C(X, Idempotent D N) :=
  ⟨fun x => ⟨qM (p x).val (q x).val, qM_idem _ _ (p x).property (q x).property⟩, by
    have hp := p.continuous.subtype_val
    have hq := q.continuous.subtype_val
    have hd := continuous_differenceMat p q
    have hm : Continuous fun x => qM (p x).val (q x).val := by
      simp only [qM_formula]
      exact Continuous.matrix_fromBlocks (hp.sub ((hp.mul hq).mul (hq.mul hp)))
        (((hp.mul hq).mul (hq.mul hd)).neg)
        (((hd.mul hq).mul (hq.mul hp)).neg)
        (continuous_const.sub ((hd.mul hq).mul (hq.mul hd)))
    exact hm.subtype_mk _⟩

def yExact (x : X) (i : N) : YR Z κ :=
  decodeR fun j => (matrixFamily p q x).val j (Equiv.sumComm κ κ i)

def ξExact (x : X) (i : N) : YL Z κ :=
  decodeL fun j => (matrixFamily p q x).val (Equiv.sumComm κ κ i) j

include hscalar in
omit [CompleteSpace B] in
theorem scalar_matrixFamily (x : X) :
    (matrixFamily p q x).val.map (scalarQuotient ℂ (I := B)) =
      (freeM (B := B) (κ := κ)).map (scalarQuotient ℂ (I := B)) :=
  scalar_qM _ _ (q x).property (Matrix.ext fun i j => hscalar x i j)

include hscalar in
theorem encR_yExact (x : X) (i : N) (j : N) :
    encR (yExact p q x i) j = (matrixFamily p q x).val j (Equiv.sumComm κ κ i) := by
  have hs := scalar_matrixFamily p q hscalar x
  have hz (k : κ) :
      scalarQuotient ℂ ((matrixFamily p q x).val (Sum.inl k) (Equiv.sumComm κ κ i)) = 0 := by
    have h := congrArg (fun M : Matrix N N ℂ => M (Sum.inl k) (Equiv.sumComm κ κ i)) hs
    rcases i with i | i <;> simpa [freeM] using h
  exact congrFun (encR_decodeR _ hz) j

include hscalar in
theorem encL_ξExact (x : X) (i : N) (j : N) :
    encL (ξExact p q x i) j = (matrixFamily p q x).val (Equiv.sumComm κ κ i) j := by
  have hs := scalar_matrixFamily p q hscalar x
  have hz (k : κ) :
      scalarQuotient ℂ ((matrixFamily p q x).val (Equiv.sumComm κ κ i) (Sum.inl k)) = 0 := by
    have h := congrArg (fun M : Matrix N N ℂ => M (Equiv.sumComm κ κ i) (Sum.inl k)) hs
    rcases i with i | i <;> simpa [freeM] using h
  exact congrFun (encL_decodeL _ hz) j

omit [DecidableEq κ] [CompleteSpace B] in
theorem vecOp_sum {ι : Type*} (S : Finset ι) (M : ι → Matrix N N D) :
    vecOp (∑ i ∈ S, M i) = ∑ i ∈ S, vecOp (M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [vecOp_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vecOp_add, ih]

include hscalar in
theorem sigExact_rep (x : X) :
    Represents (sigOp (yExact p q x) (ξExact p q x)) (matrixFamily p q x).val := by
  let M : N → Matrix N N D := fun i j k => encR (yExact p q x i) j * encL (ξExact p q x i) k
  have hM : (∑ i, M i) = (matrixFamily p q x).val := by
    apply Matrix.ext
    intro j k
    rw [Matrix.sum_apply]
    change (∑ i, encR (yExact p q x i) j * encL (ξExact p q x i) k) = _
    simp only [encR_yExact p q hscalar, encL_ξExact p q hscalar]
    have h := (Equiv.sumComm κ κ).sum_comp
      (fun i => (matrixFamily p q x).val j i * (matrixFamily p q x).val i k)
    rw [h, ← Matrix.mul_apply, (matrixFamily p q x).property]
  have h : Intw encR (sigOp (yExact p q x) (ξExact p q x)) (∑ i, vecOp (M i)) :=
    Intw.sum Finset.univ (fun i => intw_rank (yExact p q x i) (ξExact p q x i))
  unfold Represents
  rw [← hM, vecOp_sum]
  exact h

theorem sigExact_eq_q (x : X) :
    sigOp (yExact p q x) (ξExact p q x) = (exactStep π p q hP hQ hscalar hboundary).q x :=
  (sigExact_rep p q hscalar x).eq_of_same (exactStep_rep π p q hP hQ hscalar hboundary x)

def data (hP : ∀ (x : X), (π.P x).2 = (regMat (κ := κ) (p x).val).2)
    (hQ : ∀ (x : X), (π.Q x).2 = (regMat (κ := κ) (q x).val).2)
    (hscalar : ∀ x i j, scalarQuotient ℂ ((p x).val i j) = scalarQuotient ℂ ((q x).val i j))
    (hboundary : ∀ x ∈ A, p x = q x) : IndexData π κ κ where
  toStepOne := exactStep π p q hP hQ hscalar hboundary
  y' := yExact p q
  ξ' := ξExact p q
  continuous_y' := continuous_pi fun i => continuous_decodeR.comp
    (continuous_pi fun j => (matrixFamily p q).continuous.subtype_val.matrix_elem j (Equiv.sumComm κ κ i))
  continuous_ξ' := continuous_pi fun i => continuous_decodeL.comp
    (continuous_pi fun j => (matrixFamily p q).continuous.subtype_val.matrix_elem (Equiv.sumComm κ κ i) j)
  small_c x := by
    rw [sigExact_eq_q π p q hP hQ hscalar hboundary x, sub_self, mul_zero, zero_mul, norm_zero_yr Z κ]
    exact one_pos
  boundary_y' x hx := by
    funext i
    have h : (matrixFamily p q x).val = freeM := by
      change qM (p x).val (q x).val = freeM
      rw [hboundary x hx, qM_boundary _ (q x).property]
    rcases i with i | i
    · change decodeR (fun j => (matrixFamily p q x).val j (Sum.inr i)) = stdR i
      rw [h]
      apply Prod.ext
      · funext j
        simp [decodeR, freeM, stdR]
        rfl
      · funext j
        simp [decodeR, freeM, stdR, Matrix.one_apply, Pi.single_apply, eq_comm]
    · change decodeR (fun j => (matrixFamily p q x).val j (Sum.inl i)) = 0
      rw [h]
      apply Prod.ext <;> funext j <;> simp [decodeR, freeM]
  boundary_ξ' x hx := by
    funext i
    have h : (matrixFamily p q x).val = freeM := by
      change qM (p x).val (q x).val = freeM
      rw [hboundary x hx, qM_boundary _ (q x).property]
    rcases i with i | i
    · change decodeL (fun j => (matrixFamily p q x).val (Sum.inr i) j) = stdL i
      rw [h]
      apply Prod.ext
      · apply PiLp.ext
        intro j
        simp [decodeL, freeM, stdL]
      · funext j
        simp [decodeL, freeM, stdL, Matrix.one_apply, Pi.single_apply, eq_comm]
    · change decodeL (fun j => (matrixFamily p q x).val (Sum.inl i) j) = 0
      rw [h]
      apply Prod.ext
      · apply PiLp.ext
        intro j
        simp [decodeL, freeM]
      · funext j
        simp [decodeL, freeM]

theorem exact_out (x : X) :
    (data π p q hP hQ hscalar hboundary).outMatAt x =
      ((matrixFamily p q x).val).submatrix (Equiv.sumComm κ κ) (Equiv.sumComm κ κ) := by
  let d := data π p q hP hQ hscalar hboundary
  let M := (matrixFamily p q x).val
  have hsig : sigOp (d.y' x) (d.ξ' x) = d.q x :=
    sigExact_eq_q π p q hP hQ hscalar hboundary x
  have ht : tOp (d.q x) (sigOp (d.y' x) (d.ξ' x)) = d.q x := by
    rw [hsig, tOp, cOp, sub_self, mul_zero, zero_mul, sub_zero, Ring.inverse_one, mul_one, d.q_mul_q]
  have hrep : Represents (d.q x) M := exactStep_rep π p q hP hQ hscalar hboundary x
  apply Matrix.ext
  intro i j
  change ypair (d.ξ' x i) (tOp (d.q x) (sigOp (d.y' x) (d.ξ' x)) (d.y' x j)) =
    M (Equiv.sumComm κ κ i) (Equiv.sumComm κ κ j)
  rw [ht, ypair_enc]
  have he (k : N) : encR (d.q x (d.y' x j)) k = M k (Equiv.sumComm κ κ j) := by
    have hint := congrFun (hrep (d.y' x j)) k
    rw [← hint, vecOp_apply, Matrix.mulVec, dotProduct]
    change (∑ l, M k l * encR (yExact p q x j) l) = _
    simp only [encR_yExact p q hscalar]
    rw [← Matrix.mul_apply, (matrixFamily p q x).property]
  simp only [dotProduct, he]
  change (∑ k, encL (ξExact p q x i) k * M k (Equiv.sumComm κ κ j)) = _
  simp only [encL_ξExact p q hscalar]
  rw [← Matrix.mul_apply, (matrixFamily p q x).property]


def alpha (P Q : Matrix κ κ D) : Matrix N (N ⊕ N) D :=
  Matrix.fromCols (qM P Q) (G P Q)

def beta (P Q : Matrix κ κ D) : Matrix (N ⊕ N) N D :=
  Matrix.fromRows (qM P Q) (F P Q)

omit [CompleteSpace B] in
theorem mvn_rel (P Q : Matrix κ κ D) (hp : P * P = P) (hq : Q * Q = Q) :
    MvNRel (E P) (Matrix.fromBlocks (qM P Q) 0 0 (embM Q)) (alpha P Q) (beta P Q) := by
  have hqg : qM P Q * G P Q = 0 := by
    rw [qM, sub_mul, EG_eq _ _ hp, mul_assoc, FG_eq _ _ hp hq, GQ_eq _ _ hq, sub_self]
  have hfq : F P Q * qM P Q = 0 := by
    rw [qM, mul_sub, FE_eq _ _ hp, ← mul_assoc, FG_eq _ _ hp hq, QF_eq _ _ hq, sub_self]
  have heq : E P * qM P Q = qM P Q := by
    rw [qM, mul_sub, E_idem _ hp, ← mul_assoc, EG_eq _ _ hp]
  have hqe : qM P Q * E P = qM P Q := by
    rw [qM, sub_mul, E_idem _ hp, mul_assoc, FE_eq _ _ hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [alpha, beta, Matrix.fromCols_mul_fromRows, qM_idem _ _ hp hq, qM]
    abel
  · rw [alpha, beta, Matrix.fromRows_mul_fromCols, qM_idem _ _ hp hq, hqg, hfq, FG_eq _ _ hp hq]
  · rw [alpha, Matrix.mul_fromCols, heq, EG_eq _ _ hp]
  · simp [alpha, Matrix.fromCols_mul_fromBlocks, qM_idem _ _ hp hq, GQ_eq _ _ hq]
  · rw [beta, Matrix.fromRows_mul, hqe, FE_eq _ _ hp]
  · simp [beta, Matrix.fromBlocks_mul_fromRows, qM_idem _ _ hp hq, QF_eq _ _ hq]

omit [CompleteSpace B] in
theorem continuous_alpha : Continuous fun x => alpha (p x).val (q x).val := by
  have hg : Continuous fun x => G (p x).val (q x).val := by
    simp only [G_formula]
    exact Continuous.matrix_fromBlocks (p.continuous.subtype_val.mul q.continuous.subtype_val)
      continuous_const ((continuous_differenceMat p q).mul q.continuous.subtype_val) continuous_const
  apply continuous_matrix
  intro i j
  rcases j with j | j
  · exact (matrixFamily p q).continuous.subtype_val.matrix_elem i j
  · exact hg.matrix_elem i j

omit [CompleteSpace B] in
theorem continuous_beta : Continuous fun x => beta (p x).val (q x).val := by
  have hf : Continuous fun x => F (p x).val (q x).val := by
    simp only [F_formula]
    exact Continuous.matrix_fromBlocks (q.continuous.subtype_val.mul p.continuous.subtype_val)
      (q.continuous.subtype_val.mul (continuous_differenceMat p q)) continuous_const continuous_const
  apply continuous_matrix
  intro i j
  rcases i with i | i
  · exact (matrixFamily p q).continuous.subtype_val.matrix_elem i j
  · exact hf.matrix_elem i j

end ExactIndex

section ExactClass

local notation "N" => κ ⊕ κ
variable {j : ℤ} {a : ℕ}
local notation "X" => axis ℂ j (a+1) → unitInterval
local notation "A" => Cube.boundary (axis ℂ j (a+1))

def oneIdem : Idempotent D κ := ⟨1, mul_one _⟩
def freeFamily (Y : Type*) [TopologicalSpace Y] : C(Y, Idempotent D N) :=
  ContinuousMap.const Y (blockIdempotent (zeroIdem D κ) (oneIdem (B := B) (κ := κ)))

omit [CompleteSpace B] in
theorem matrixFamily_boundary (p : C(X, Idempotent D κ)) (q₀ : Idempotent D κ)
    (hb : ∀ x ∈ A, p x = q₀) (x : X) (hx : x ∈ A) :
    matrixFamily p (ContinuousMap.const X q₀) x = freeFamily X x := by
  apply Subtype.ext
  change qM (p x).val q₀.val = freeM
  rw [show p x = q₀ from hb x hx, qM_boundary _ q₀.property]


omit [CompleteSpace B] in
theorem class_matrixFamily (p : C(X, Idempotent D κ)) (q₀ : Idempotent D κ)
    (hb : ∀ x ∈ A, p x = q₀) :
    classAt (𝕜 := ℂ) (j := j) a (pairDifferenceCube (matrixFamily p (ContinuousMap.const X q₀)) (freeFamily X)
      (matrixFamily_boundary (j := j) (a := a) p q₀ hb)) =
      classAt (𝕜 := ℂ) (j := j) a (pairDifferenceCube p (ContinuousMap.const X q₀) hb) := by
  let q := ContinuousMap.const X q₀
  let w := ContinuousMap.const X (oneIdem (B := B) (κ := κ))
  let v := ContinuousMap.const X (blockIdempotent q₀ (zeroIdem D κ))
  let z := freeFamily (B := B) (κ := κ) X
  let P := blockFamily p w
  let Q := blockFamily q w
  let P' := blockFamily (matrixFamily p q) v
  let Q' := blockFamily z v
  have hP : ∀ x ∈ A, P x = Q x := fun x hx => congrArg (fun e => blockIdempotent e (w x)) (hb x hx)
  have hqM : ∀ x ∈ A, matrixFamily p q x = z x := by
    intro x hx
    apply Subtype.ext
    change qM (p x).val q₀.val = freeM
    rw [show p x = q₀ from hb x hx, qM_boundary _ q₀.property]
  have hP' : ∀ x ∈ A, P' x = Q' x := fun x hx => congrArg (fun e => blockIdempotent e (v x)) (hqM x hx)
  have h := classAt_mvn a P Q P' Q' hP hP'
    (fun x => alpha (p x).val q₀.val) (fun x => beta (p x).val q₀.val)
    (continuous_alpha p q) (continuous_beta p q) (alpha q₀.val q₀.val) (beta q₀.val q₀.val)
    (fun x => by
      have hm := mvn_rel (p x).val q₀.val (p x).property q₀.property
      change MvNRel (Matrix.fromBlocks (p x).val 0 0 1) (Matrix.fromBlocks (qM (p x).val q₀.val) 0 0 (embM q₀.val)) _ _
      simpa [E, embM, freeM, Matrix.fromBlocks_add] using hm)
    (fun x => by
      have hm := mvn_rel q₀.val q₀.val q₀.property q₀.property
      change MvNRel (Matrix.fromBlocks q₀.val 0 0 1) (Matrix.fromBlocks freeM 0 0 (embM q₀.val)) _ _
      rw [qM_boundary _ q₀.property] at hm
      simpa [E, embM, freeM, Matrix.fromBlocks_add] using hm)
    (fun x hx => by rw [show p x = q₀ from hb x hx])
    (fun x hx => by rw [show p x = q₀ from hb x hx])
  rw [classAt_pairDifferenceCube_block a w hb hP,
    classAt_pairDifferenceCube_block a v hqM hP'] at h
  exact h.symm


theorem exact_data_class (π : IndexProblem Z X A) (d : IndexData π κ κ)
    (p : C(X, Idempotent D κ)) (q₀ : Idempotent D κ) (hb : ∀ x ∈ A, p x = q₀)
    (ho : d.out = reindexFamily (Equiv.sumComm κ κ) (matrixFamily p (ContinuousMap.const X q₀))) :
    π.cls = classAt (𝕜 := ℂ) (j := j) a (pairDifferenceCube p (ContinuousMap.const X q₀) hb) := by
  let q := ContinuousMap.const X q₀
  let z := freeFamily (B := B) (κ := κ) X
  let e := Equiv.sumComm κ κ
  let P : C(X, Idempotent D N) := reindexFamily e (matrixFamily p q)
  let Q : C(X, Idempotent D N) := reindexFamily e z
  have hP : d.out = P := ho
  have hQ : (ContinuousMap.const X (blockOne (B := B) κ κ)) = Q := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Matrix.ext
    rintro (i | i) (l | l) <;> rfl
  have h' : ∀ x ∈ A, P x = Q x := by
    rw [← hP, ← hQ]
    exact fun x hx => d.out_boundary hx
  have hc : d.cube = pairDifferenceCube P Q h' := by
    apply GenLoop.ext
    intro x
    change pairDifference (d.out x) ((ContinuousMap.const X (blockOne (B := B) κ κ)) x) = pairDifference (P x) (Q x)
    rw [hP, hQ]
  rw [π.cls_eq d, IndexData.cls, hc]
  exact (classAt_pairDifferenceCube_reindex (𝕜 := ℂ) (j := j) a e
    (matrixFamily_boundary (j := j) (a := a) p q₀ hb) h').trans (class_matrixFamily (j := j) (a := a) p q₀ hb)

theorem exact_class (π : IndexProblem Z X A) (p : C(X, Idempotent D κ)) (q₀ : Idempotent D κ)
    (hb : ∀ x ∈ A, p x = q₀)
    (hP : ∀ x, (π.P x).2 = (regMat (p x).val).2)
    (hQ : ∀ x, (π.Q x).2 = (regMat q₀.val).2)
    (hs : ∀ x i l, scalarQuotient ℂ ((p x).val i l) = scalarQuotient ℂ (q₀.val i l)) :
    π.cls = classAt (𝕜 := ℂ) (j := j) a (pairDifferenceCube p (ContinuousMap.const X q₀) hb) := by
  let q := ContinuousMap.const X q₀
  let d := data π p q hP hQ hs hb
  have ho : d.out = reindexFamily (Equiv.sumComm κ κ) (matrixFamily p q) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact exact_out π p q hP hQ hs hb x
  exact exact_data_class (j := j) (a := a) π d p q₀ hb ho

end ExactClass

end Bost.Lafforgue.RegularIndex
