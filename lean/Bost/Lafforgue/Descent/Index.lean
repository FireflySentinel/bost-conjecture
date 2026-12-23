module

public import Bost.LocallyCompact.BanachPairOperatorAlgebra
public import Bost.Analytic.Unitization

@[expose] public section

noncomputable section
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B]

local notation "D" => BanachUnitization ℂ B

def idealPart : D →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := fun d => (ofLp d).snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun d => by
    change ‖(ofLp d).snd‖ ≤ 1 * ‖d‖
    rw [one_mul, unitization_norm_def]
    exact le_add_of_nonneg_left (norm_nonneg _)

@[simp] theorem idealPart_apply (d : D) : idealPart d = (ofLp d).snd := rfl

def inrL : B →L[ℂ] D :=
  LinearMap.mkContinuous
    { toFun := fun b => includeIdeal ℂ b
      map_add' := fun a b => map_add (includeIdeal ℂ) a b
      map_smul' := fun c b => map_smul (includeIdeal ℂ) c b } 1 fun b => by
    change ‖includeIdeal ℂ b‖ ≤ 1 * ‖b‖
    rw [includeIdeal_norm, one_mul]

@[simp] theorem inrL_apply (b : B) : inrL b = includeIdeal ℂ b := rfl

@[simp] theorem includeIdeal_fst (x : B) : (ofLp (includeIdeal ℂ x)).fst = 0 :=
  scalarQuotient_includeIdeal ℂ x

theorem includeIdeal_mul_unit (x : B) (d : D) :
    includeIdeal ℂ x * d = includeIdeal ℂ ((ofLp d).fst • x + x * (ofLp d).snd) := by
  apply WithLp.ofLp_injective
  refine Unitization.ext ?_ ?_
  · rw [unitization_mul, Unitization.fst_mul, includeIdeal_fst, includeIdeal_fst, zero_mul]
  · rw [unitization_mul, Unitization.snd_mul, includeIdeal_fst, includeIdeal_second,
      includeIdeal_second, zero_smul, zero_add]

section Pair

variable (Z : BanachPair ℂ B)

def ractL : D →L[ℂ] Z.Right →L[ℂ] Z.Right :=
  (lsmul ℂ ℂ).comp (scalarQuotient ℂ (I := B)).toContinuousLinearMap + Z.right.comp idealPart

theorem ractL_apply (d : D) (z : Z.Right) :
    ractL Z d z = (ofLp d).fst • z + Z.right (ofLp d).snd z := rfl

theorem ractL_mul (d e : D) (z : Z.Right) : ractL Z (d * e) z = ractL Z e (ractL Z d z) := by
  simp only [ractL_apply, unitization_mul, Unitization.fst_mul, Unitization.snd_mul, map_add,
    map_smul, add_apply, smul_apply, Z.right_mul, mul_smul, smul_add]
  abel

theorem ractL_one (z : Z.Right) : ractL Z 1 z = z := by
  simp [ractL_apply]

def dpairL : Z.Left →L[ℂ] Z.Right →L[ℂ] D :=
  (compL ℂ Z.Right B D inrL).comp Z.pairing

@[simp] theorem dpairL_apply (ξ : Z.Left) (z : Z.Right) :
    dpairL Z ξ z = includeIdeal ℂ (Z.pairing ξ z) := rfl

theorem dpairL_ract (ξ : Z.Left) (z : Z.Right) (d : D) :
    dpairL Z ξ (ractL Z d z) = dpairL Z ξ z * d := by
  rw [dpairL_apply, dpairL_apply, includeIdeal_mul_unit, ractL_apply, map_add, map_smul,
    Z.pairing_right]

end Pair

variable (Z : BanachPair ℂ B) (σ : Type) [Fintype σ]

abbrev YR := Z.Right × (σ → D)

abbrev YL := Z.Left × (σ → D)

instance instNormedRingYR : NormedRing (YR Z σ →L[ℂ] YR Z σ) := ContinuousLinearMap.toNormedRing

instance instCompleteYR [CompleteSpace B] : CompleteSpace (YR Z σ →L[ℂ] YR Z σ) :=
  inferInstance

variable {Z σ}

def constL : D →L[ℂ] (σ → D) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ D

def vactL : (σ → D) →L[ℂ] D →L[ℂ] (σ → D) :=
  ((ContinuousLinearMap.mul ℂ (σ → D)).flip.comp constL).flip

@[simp] theorem vactL_apply (v : σ → D) (d : D) : vactL v d = fun i => v i * d := rfl

def yact : YR Z σ →L[ℂ] D →L[ℂ] YR Z σ :=
  (prodₗᵢ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ractL Z).flip.comp (ContinuousLinearMap.fst ℂ Z.Right (σ → D))).prod
      (vactL.comp (ContinuousLinearMap.snd ℂ Z.Right (σ → D))))

@[simp] theorem yact_apply (y : YR Z σ) (d : D) :
    yact y d = (ractL Z d y.1, fun i => y.2 i * d) := rfl

theorem yact_mul (y : YR Z σ) (d e : D) : yact y (d * e) = yact (yact y d) e := by
  simp only [yact_apply, ractL_mul, mul_assoc]

def ypair : YL Z σ →L[ℂ] YR Z σ →L[ℂ] D :=
  ((compL ℂ (YR Z σ) Z.Right D).flip (ContinuousLinearMap.fst ℂ Z.Right (σ → D))).comp
      ((dpairL Z).comp (ContinuousLinearMap.fst ℂ Z.Left (σ → D))) +
    ∑ i, ((compL ℂ (YR Z σ) D D).flip
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ Z.Right (σ → D)))).comp
        ((ContinuousLinearMap.mul ℂ D).comp
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ Z.Left (σ → D))))

@[simp] theorem ypair_apply (ξ : YL Z σ) (y : YR Z σ) :
    ypair ξ y = dpairL Z ξ.1 y.1 + ∑ i, ξ.2 i * y.2 i := by
  simp [ypair, sum_apply]

theorem ypair_yact (ξ : YL Z σ) (y : YR Z σ) (d : D) : ypair ξ (yact y d) = ypair ξ y * d := by
  simp only [ypair_apply, yact_apply, dpairL_ract, add_mul, Finset.sum_mul, mul_assoc]

def yrank (y : YR Z σ) (ξ : YL Z σ) : YR Z σ →L[ℂ] YR Z σ := (yact y).comp (ypair ξ)

@[simp] theorem yrank_apply (y : YR Z σ) (ξ : YL Z σ) (w : YR Z σ) :
    yrank y ξ w = yact y (ypair ξ w) := rfl

theorem continuous_yrank {X : Type*} [TopologicalSpace X] {y : X → YR Z σ} {ξ : X → YL Z σ}
    (hy : Continuous y) (hξ : Continuous ξ) : Continuous fun w => yrank (y w) (ξ w) :=
  (yact.continuous.comp hy).clm_comp (ypair.continuous.comp hξ)

def RLin (T : YR Z σ →L[ℂ] YR Z σ) : Prop := ∀ y d, T (yact y d) = yact (T y) d

theorem rlin_one : RLin (1 : YR Z σ →L[ℂ] YR Z σ) := fun _ _ => rfl

theorem rlin_zero : RLin (0 : YR Z σ →L[ℂ] YR Z σ) := fun _ _ => by simp

theorem RLin.add {T S : YR Z σ →L[ℂ] YR Z σ} (hT : RLin T) (hS : RLin S) : RLin (T + S) :=
  fun y d => by simp only [add_apply, hT y d, hS y d, map_add]

theorem RLin.neg {T : YR Z σ →L[ℂ] YR Z σ} (hT : RLin T) : RLin (-T) :=
  fun y d => by simp only [neg_apply, hT y d, map_neg]

theorem RLin.sub {T S : YR Z σ →L[ℂ] YR Z σ} (hT : RLin T) (hS : RLin S) : RLin (T - S) := by
  rw [sub_eq_add_neg]
  exact hT.add hS.neg

theorem RLin.mul {T S : YR Z σ →L[ℂ] YR Z σ} (hT : RLin T) (hS : RLin S) : RLin (T * S) :=
  fun y d => by simp only [mul_apply_eq_comp, hS y d, hT _ d]

theorem RLin.sum {ι : Type*} (s : Finset ι) {T : ι → YR Z σ →L[ℂ] YR Z σ} (hT : ∀ i, RLin (T i)) :
    RLin (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rlin_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hT a).add ih

theorem RLin.inverse {T : YR Z σ →L[ℂ] YR Z σ} (hT : RLin T) : RLin (Ring.inverse T) := by
  by_cases h : IsUnit T
  · obtain ⟨u, rfl⟩ := h
    rw [Ring.inverse_unit]
    intro y d
    have h₁ : (u : YR Z σ →L[ℂ] YR Z σ) (((u⁻¹ : (YR Z σ →L[ℂ] YR Z σ)ˣ) :
        YR Z σ →L[ℂ] YR Z σ) y) = y := by
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    have h₂ : ∀ x, ((u⁻¹ : (YR Z σ →L[ℂ] YR Z σ)ˣ) : YR Z σ →L[ℂ] YR Z σ)
        ((u : YR Z σ →L[ℂ] YR Z σ) x) = x := fun x => by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    conv_lhs => rw [← h₁, ← hT]
    exact h₂ _
  · rw [Ring.inverse_non_unit _ h]
    exact rlin_zero

theorem rlin_yrank (y : YR Z σ) (ξ : YL Z σ) : RLin (yrank y ξ) :=
  fun w d => by simp only [yrank_apply, ypair_yact, yact_mul]

def embZ (T : Z.Right →L[ℂ] Z.Right) : YR Z σ →L[ℂ] YR Z σ :=
  (ContinuousLinearMap.inl ℂ Z.Right (σ → D)).comp (T.comp (ContinuousLinearMap.fst ℂ _ _))

omit [Fintype σ] in
@[simp] theorem embZ_apply (T : Z.Right →L[ℂ] Z.Right) (y : YR Z σ) :
    embZ (σ := σ) T y = (T y.1, 0) := rfl

def iotaD : YR Z σ →L[ℂ] YR Z σ :=
  (ContinuousLinearMap.inr ℂ Z.Right (σ → D)).comp (ContinuousLinearMap.snd ℂ _ _)

omit [Fintype σ] in
@[simp] theorem iotaD_apply (y : YR Z σ) : (iotaD : YR Z σ →L[ℂ] YR Z σ) y = (0, y.2) := rfl

omit [Fintype σ] in
theorem embZ_mul (T S : Z.Right →L[ℂ] Z.Right) :
    embZ (σ := σ) (T * S) = embZ T * embZ S := by
  ext y <;> simp

omit [Fintype σ] in
theorem embZ_add (T S : Z.Right →L[ℂ] Z.Right) :
    embZ (σ := σ) (T + S) = embZ T + embZ S := by
  ext y <;> simp

omit [Fintype σ] in
theorem embZ_sub (T S : Z.Right →L[ℂ] Z.Right) :
    embZ (σ := σ) (T - S) = embZ T - embZ S := by
  ext y <;> simp

omit [Fintype σ] in
theorem iotaD_mul_embZ (T : Z.Right →L[ℂ] Z.Right) : iotaD * embZ (σ := σ) T = 0 := by
  ext y <;> simp

omit [Fintype σ] in
theorem embZ_mul_iotaD (T : Z.Right →L[ℂ] Z.Right) : embZ (σ := σ) T * iotaD = 0 := by
  ext y <;> simp

omit [Fintype σ] in
theorem iotaD_mul_iotaD : (iotaD : YR Z σ →L[ℂ] YR Z σ) * iotaD = iotaD := by
  ext y <;> simp

theorem rlin_iotaD : RLin (iotaD : YR Z σ →L[ℂ] YR Z σ) := fun y d => by
  simp [ractL_apply]

def RightLinear (T : Z.Right →L[ℂ] Z.Right) : Prop := ∀ (b : B) (z : Z.Right), T (Z.right b z) = Z.right b (T z)

theorem rlin_embZ {T : Z.Right →L[ℂ] Z.Right} (hT : RightLinear T) : RLin (embZ (σ := σ) T) :=
  fun y d => by
    refine Prod.ext ?_ (funext fun _ => ?_)
    · simp only [embZ_apply, yact_apply, ractL_apply, map_add, map_smul]
      rw [hT]
    · simp

variable [DecidableEq σ]

def stdR (i : σ) : YR Z σ := (0, Pi.single i 1)

def stdL (i : σ) : YL Z σ := (0, Pi.single i 1)

def zR (z : Z.Right) : YR Z σ := (z, 0)

def zL (ξ : Z.Left) : YL Z σ := (ξ, 0)

theorem ypair_stdL (i : σ) (y : YR Z σ) : ypair (stdL i) y = y.2 i := by
  simp [stdL, Pi.single_apply]

omit [DecidableEq σ] in
theorem ypair_zL (ξ : Z.Left) (y : YR Z σ) : ypair (zL (σ := σ) ξ) y = dpairL Z ξ y.1 := by
  simp [zL]

omit [DecidableEq σ] in
theorem yrank_zR_zL (z : Z.Right) (ξ : Z.Left) :
    yrank (zR (σ := σ) z) (zL ξ) = embZ (Z.rankOne z ξ).2 := by
  refine ContinuousLinearMap.ext fun y => Prod.ext ?_ (funext fun _ => ?_)
  · simp [zR, zL, ractL_apply]
  · simp [zR, zL]

theorem sum_yrank_std : ∑ i, yrank (stdR i) (stdL i) = (iotaD : YR Z σ →L[ℂ] YR Z σ) := by
  refine ContinuousLinearMap.ext fun y => ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, iotaD_apply]
  refine Prod.ext ?_ (funext fun k => ?_)
  · rw [Prod.fst_sum]
    simp [stdR, ractL_apply]
  · rw [Prod.snd_sum, Finset.sum_apply]
    simp only [yrank_apply, ypair_stdL, yact_apply, stdR]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp


def rowOp (y : σ → Z.Right) : YR Z σ →L[ℂ] YR Z σ := ∑ i, yrank (zR (y i)) (stdL i)

def colOp (ξ : σ → Z.Left) : YR Z σ →L[ℂ] YR Z σ := ∑ i, yrank (stdR i) (zL (ξ i))

theorem rowOp_apply (y : σ → Z.Right) (w : YR Z σ) :
    rowOp y w = (∑ i, ractL Z (w.2 i) (y i), 0) := by
  simp only [rowOp, FunLike.coe_sum, Finset.sum_apply, yrank_apply, ypair_stdL,
    yact_apply, zR]
  refine Prod.ext ?_ (funext fun _ => ?_)
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum, Finset.sum_apply]
    simp

theorem colOp_apply (ξ : σ → Z.Left) (w : YR Z σ) :
    colOp ξ w = (0, fun k => dpairL Z (ξ k) w.1) := by
  simp only [colOp, FunLike.coe_sum, Finset.sum_apply, yrank_apply, ypair_zL,
    yact_apply, stdR]
  refine Prod.ext ?_ (funext fun k => ?_)
  · rw [Prod.fst_sum]
    simp [ractL_apply]
  · rw [Prod.snd_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

@[simp] theorem rowOp_zero : rowOp (0 : σ → Z.Right) = 0 :=
  ContinuousLinearMap.ext fun w => by rw [rowOp_apply]; simp

@[simp] theorem colOp_zero : colOp (0 : σ → Z.Left) = 0 :=
  ContinuousLinearMap.ext fun w => by
    rw [colOp_apply]
    refine Prod.ext rfl (funext fun k => ?_)
    simp

theorem rlin_rowOp (y : σ → Z.Right) : RLin (rowOp y) :=
  RLin.sum _ fun _ => rlin_yrank _ _

theorem rlin_colOp (ξ : σ → Z.Left) : RLin (colOp ξ) :=
  RLin.sum _ fun _ => rlin_yrank _ _

theorem rowOp_mul_embZ (y : σ → Z.Right) (T : Z.Right →L[ℂ] Z.Right) :
    rowOp y * embZ T = 0 :=
  ContinuousLinearMap.ext fun w => by
    rw [mul_apply_eq_comp, rowOp_apply, embZ_apply]
    simp

theorem embZ_mul_colOp (ξ : σ → Z.Left) (T : Z.Right →L[ℂ] Z.Right) :
    embZ T * colOp ξ = 0 :=
  ContinuousLinearMap.ext fun w => by
    rw [mul_apply_eq_comp, colOp_apply, embZ_apply]
    simp

theorem rowOp_mul_iotaD (y : σ → Z.Right) : rowOp y * iotaD = rowOp y :=
  ContinuousLinearMap.ext fun w => by
    rw [mul_apply_eq_comp, rowOp_apply, rowOp_apply, iotaD_apply]

theorem iotaD_mul_colOp (ξ : σ → Z.Left) : iotaD * colOp ξ = colOp ξ :=
  ContinuousLinearMap.ext fun w => by
    rw [mul_apply_eq_comp, colOp_apply, iotaD_apply]

theorem rowOp_mul_colOp (y : σ → Z.Right) (ξ : σ → Z.Left) :
    rowOp y * colOp ξ = embZ (∑ i, (Z.rankOne (y i) (ξ i)).2) :=
  ContinuousLinearMap.ext fun w => by
    rw [mul_apply_eq_comp, colOp_apply, rowOp_apply, embZ_apply]
    refine Prod.ext ?_ rfl
    simp [ractL_apply]

def kOp (P Q : Z.Right →L[ℂ] Z.Right) : YR Z σ →L[ℂ] YR Z σ :=
  embZ Q - embZ Q * embZ P * embZ Q

def vOp (P Q : Z.Right →L[ℂ] Z.Right) (y : σ → Z.Right) (ξ : σ → Z.Left) :
    YR Z σ →L[ℂ] YR Z σ :=
  1 - embZ Q * (kOp P Q - rowOp y * colOp ξ) * embZ Q

def fOp (P Q : Z.Right →L[ℂ] Z.Right) (y : σ → Z.Right) : YR Z σ →L[ℂ] YR Z σ :=
  embZ Q * (embZ P + rowOp y)

def gOp (P Q : Z.Right →L[ℂ] Z.Right) (y : σ → Z.Right) (ξ : σ → Z.Left) :
    YR Z σ →L[ℂ] YR Z σ :=
  (embZ P + colOp ξ) * embZ Q * Ring.inverse (vOp P Q y ξ)

def qOp (P Q : Z.Right →L[ℂ] Z.Right) (y : σ → Z.Right) (ξ : σ → Z.Left) :
    YR Z σ →L[ℂ] YR Z σ :=
  embZ P + iotaD - gOp P Q y ξ * fOp P Q y

section Algebra

variable {P Q : Z.Right →L[ℂ] Z.Right} {y : σ → Z.Right} {ξ : σ → Z.Left}

theorem fOp_mul_gOp (hP : P * P = P) (hQ : Q * Q = Q) (hV : IsUnit (vOp P Q y ξ)) :
    fOp P Q y * gOp P Q y ξ = embZ Q := by
  have eP : embZ (σ := σ) P * embZ P = embZ P := by rw [← embZ_mul, hP]
  have eQ : embZ (σ := σ) Q * embZ Q = embZ Q := by rw [← embZ_mul, hQ]
  have hR := rowOp_mul_embZ y P
  have hS := embZ_mul_colOp ξ P
  have hmid : (embZ P + rowOp y) * (embZ P + colOp ξ) = embZ P + rowOp y * colOp ξ := by
    rw [add_mul, mul_add, mul_add, eP, hS, hR]
    abel
  have hQV : embZ Q * vOp P Q y ξ = embZ Q * (embZ P + rowOp y * colOp ξ) * embZ Q := by
    simp only [vOp, kOp, mul_sub, sub_mul, mul_one, mul_add, add_mul, ← mul_assoc, eQ]
    rw [mul_assoc (embZ Q * embZ P), eQ]
    abel
  have hinv : vOp P Q y ξ * Ring.inverse (vOp P Q y ξ) = 1 := Ring.mul_inverse_cancel _ hV
  calc fOp P Q y * gOp P Q y ξ
      = embZ Q * ((embZ P + rowOp y) * (embZ P + colOp ξ)) * embZ Q *
          Ring.inverse (vOp P Q y ξ) := by simp only [fOp, gOp, mul_assoc]
    _ = embZ Q * vOp P Q y ξ * Ring.inverse (vOp P Q y ξ) := by rw [hmid, hQV]
    _ = embZ Q := by rw [mul_assoc, hinv, mul_one]

theorem iotaD_add_embZ_mul_gOp (P Q : Z.Right →L[ℂ] Z.Right) (hP : P * P = P)
    (y : σ → Z.Right) (ξ : σ → Z.Left) :
    (embZ P + iotaD) * gOp P Q y ξ = gOp P Q y ξ := by
  have eP : embZ (σ := σ) P * embZ P = embZ P := by rw [← embZ_mul, hP]
  have h : (embZ P + iotaD) * (embZ P + colOp ξ) = embZ P + colOp ξ := by
    rw [add_mul, mul_add, mul_add, eP, embZ_mul_colOp, iotaD_mul_embZ, iotaD_mul_colOp]
    abel
  simp only [gOp, ← mul_assoc, h]

theorem fOp_mul_embZ_add_iotaD (P Q : Z.Right →L[ℂ] Z.Right) (hP : P * P = P)
    (y : σ → Z.Right) :
    fOp P Q y * (embZ P + iotaD) = fOp P Q y := by
  have eP : embZ (σ := σ) P * embZ P = embZ P := by rw [← embZ_mul, hP]
  have h : (embZ P + rowOp y) * (embZ P + iotaD) = embZ P + rowOp y := by
    rw [add_mul, mul_add, mul_add, eP, embZ_mul_iotaD, rowOp_mul_embZ, rowOp_mul_iotaD]
    abel
  simp only [fOp, mul_assoc, h]

theorem embZ_mul_fOp (hQ : Q * Q = Q) : embZ Q * fOp P Q y = fOp P Q y := by
  have eQ : embZ (σ := σ) Q * embZ Q = embZ Q := by rw [← embZ_mul, hQ]
  simp only [fOp, ← mul_assoc, eQ]

theorem qOp_mul_qOp (hP : P * P = P) (hQ : Q * Q = Q) (hV : IsUnit (vOp P Q y ξ)) :
    qOp P Q y ξ * qOp P Q y ξ = qOp P Q y ξ := by
  have eP : (embZ (σ := σ) P + iotaD) * (embZ P + iotaD) = embZ P + iotaD := by
    rw [add_mul, mul_add, mul_add, ← embZ_mul, hP, embZ_mul_iotaD, iotaD_mul_embZ,
      iotaD_mul_iotaD]
    abel
  have h1 := iotaD_add_embZ_mul_gOp P Q hP y ξ
  have h2 : gOp P Q y ξ * fOp P Q y * (embZ P + iotaD) = gOp P Q y ξ * fOp P Q y := by
    rw [mul_assoc, fOp_mul_embZ_add_iotaD P Q hP y]
  have h3 : gOp P Q y ξ * fOp P Q y * gOp P Q y ξ * fOp P Q y = gOp P Q y ξ * fOp P Q y := by
    rw [mul_assoc (gOp P Q y ξ), fOp_mul_gOp hP hQ hV, mul_assoc, embZ_mul_fOp hQ]
  simp only [qOp, sub_mul, mul_sub, eP, ← mul_assoc, h1, h2, h3]
  abel

theorem rlin_qOp (hP : RightLinear P) (hQ : RightLinear Q) : RLin (qOp P Q y ξ) := by
  unfold qOp gOp fOp vOp kOp
  have rP := rlin_embZ (σ := σ) hP
  have rQ := rlin_embZ (σ := σ) hQ
  have rR := rlin_rowOp y
  have rS := rlin_colOp ξ
  exact ((rP.add rlin_iotaD).sub ((((rP.add rS).mul rQ).mul (rlin_one.sub ((rQ.mul ((rQ.sub
    ((rQ.mul rP).mul rQ)).sub (rR.mul rS))).mul rQ)).inverse).mul (rQ.mul (rP.add rR))))

theorem vOp_boundary (hP : P * P = P) : vOp P P (0 : σ → Z.Right) 0 = 1 := by
  have eP : embZ (σ := σ) P * embZ P = embZ P := by rw [← embZ_mul, hP]
  simp [vOp, kOp, eP]

theorem qOp_boundary (hP : P * P = P) : qOp P P (0 : σ → Z.Right) 0 = iotaD := by
  have eP : embZ (σ := σ) P * embZ P = embZ P := by rw [← embZ_mul, hP]
  simp [qOp, gOp, fOp, vOp_boundary hP, eP]

end Algebra

section StepTwo

variable {κ : Type} [Fintype κ]

def sigOp (y' : κ → YR Z σ) (ξ' : κ → YL Z σ) : YR Z σ →L[ℂ] YR Z σ := ∑ l, yrank (y' l) (ξ' l)

def cOp (q s : YR Z σ →L[ℂ] YR Z σ) : YR Z σ →L[ℂ] YR Z σ := 1 - q * (q - s) * q

def tOp (q s : YR Z σ →L[ℂ] YR Z σ) : YR Z σ →L[ℂ] YR Z σ := q * Ring.inverse (cOp q s) * q

def outMat (q : YR Z σ →L[ℂ] YR Z σ) (y' : κ → YR Z σ) (ξ' : κ → YL Z σ) : Matrix κ κ D :=
  fun k l => ypair (ξ' k) (tOp q (sigOp y' ξ') (y' l))

omit [DecidableEq σ] in
theorem rlin_sigOp (y' : κ → YR Z σ) (ξ' : κ → YL Z σ) : RLin (sigOp y' ξ') :=
  RLin.sum _ fun _ => rlin_yrank _ _

omit [Fintype σ] [DecidableEq σ] in
theorem tOp_mul_sigOp_mul_tOp {q s : YR Z σ →L[ℂ] YR Z σ} (hq : q * q = q)
    (hc : IsUnit (cOp q s)) : tOp q s * s * tOp q s = tOp q s := by
  have e1 : cOp q s * q = q - q * (q - s) * q := by
    rw [cOp, sub_mul, one_mul, mul_assoc (q * (q - s)) q q, hq]
  have e2 : q * cOp q s = q - q * (q - s) * q := by
    rw [cOp, mul_sub, mul_one, ← mul_assoc q (q * (q - s)) q, ← mul_assoc q q (q - s), hq]
  have hqc : q * cOp q s = q * s * q := by
    rw [e2]
    simp only [mul_sub, sub_mul, hq]
    abel
  obtain ⟨u, hu⟩ := hc
  have hcomm : Commute (u : YR Z σ →L[ℂ] YR Z σ) q := by
    rw [hu]
    exact e1.trans e2.symm
  have hinv : Ring.inverse (cOp q s) * q = q * Ring.inverse (cOp q s) := by
    rw [← hu, Ring.inverse_unit]
    exact hcomm.units_inv_left.eq
  have hci : cOp q s * Ring.inverse (cOp q s) = 1 := Ring.mul_inverse_cancel _ ⟨u, hu⟩
  calc tOp q s * s * tOp q s
      = q * Ring.inverse (cOp q s) * (q * s * q) * Ring.inverse (cOp q s) * q := by
        simp only [tOp, mul_assoc]
    _ = q * Ring.inverse (cOp q s) * (q * cOp q s) * Ring.inverse (cOp q s) * q := by rw [hqc]
    _ = q * Ring.inverse (cOp q s) * q * (cOp q s * Ring.inverse (cOp q s)) * q := by
        simp only [mul_assoc]
    _ = tOp q s := by rw [hci, mul_one, mul_assoc (q * Ring.inverse (cOp q s)), hq]; rfl

omit [DecidableEq σ] in
theorem outMat_mul_outMat {q : YR Z σ →L[ℂ] YR Z σ} (hq : q * q = q) (hr : RLin q)
    {y' : κ → YR Z σ} {ξ' : κ → YL Z σ} (hc : IsUnit (cOp q (sigOp y' ξ'))) :
    outMat q y' ξ' * outMat q y' ξ' = outMat q y' ξ' := by
  have hT : RLin (tOp q (sigOp y' ξ')) :=
    (hr.mul (rlin_one.sub ((hr.mul (hr.sub (rlin_sigOp y' ξ'))).mul hr)).inverse).mul hr
  have hTST := tOp_mul_sigOp_mul_tOp hq hc
  ext k m
  simp only [Matrix.mul_apply, outMat]
  have key : ∀ l, ypair (ξ' k) (tOp q (sigOp y' ξ') (y' l)) *
      ypair (ξ' l) (tOp q (sigOp y' ξ') (y' m)) =
      ypair (ξ' k) (tOp q (sigOp y' ξ') (yrank (y' l) (ξ' l) (tOp q (sigOp y' ξ') (y' m)))) :=
    fun l => by rw [yrank_apply, hT, ypair_yact]
  simp only [key]
  rw [← map_sum, ← map_sum]
  congr 1
  conv_rhs => rw [← hTST]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, sigOp, sum_apply]

end StepTwo

section Boundary

variable {τ : Type} [Fintype τ]

def stdRight : σ ⊕ τ → YR Z σ := Sum.elim stdR 0

def stdLeft : σ ⊕ τ → YL Z σ := Sum.elim stdL 0

theorem sigOp_std : sigOp (stdRight (Z := Z) (σ := σ) (τ := τ)) stdLeft = iotaD := by
  have h0 : yrank (0 : YR Z σ) (0 : YL Z σ) = 0 := by simp [yrank]
  simp only [sigOp, Fintype.sum_sum_type, stdRight, stdLeft, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, h0, Finset.sum_const_zero, add_zero, sum_yrank_std]

theorem outMat_boundary :
    outMat (iotaD : YR Z σ →L[ℂ] YR Z σ) (stdRight (τ := τ)) stdLeft =
      Matrix.fromBlocks 1 0 0 0 := by
  have hc : cOp (iotaD : YR Z σ →L[ℂ] YR Z σ) iotaD = 1 := by simp [cOp]
  have hT : tOp (iotaD : YR Z σ →L[ℂ] YR Z σ) iotaD = iotaD := by
    simp [tOp, hc, iotaD_mul_iotaD]
  ext (k | k) (l | l)
  · simp only [outMat, sigOp_std, hT]
    simp [stdRight, stdLeft, stdL, stdR, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp only [outMat, sigOp_std, hT]
    simp [stdRight, stdLeft]
  · simp only [outMat, sigOp_std, hT]
    simp [stdRight, stdLeft]
  · simp only [outMat, sigOp_std, hT]
    simp [stdRight, stdLeft]

end Boundary

end Bost.Lafforgue
