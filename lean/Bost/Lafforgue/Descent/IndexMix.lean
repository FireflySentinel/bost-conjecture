module

public import Bost.Lafforgue.Descent.IndexNatural

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.TopK Bost.Spec Matrix

namespace Bost.Lafforgue

private theorem reindex_blockFamily_swap {A X : Type*} [NormedRing A] [TopologicalSpace X]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : C(X, Idempotent A ι)) (q : C(X, Idempotent A κ)) :
    reindexFamily (Equiv.sumComm ι κ) (blockFamily p q) = blockFamily q p := by
  ext x i k
  rcases i with i | i <;> rcases k with k | k <;> rfl


variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [CompleteSpace B] {Z : BanachPair ℂ B} {j : ℤ} {a : ℕ}

def mixLeft (t : unitInterval) : ℂ := Real.sqrt (1 - (t : ℝ))

def mixRight (t : unitInterval) : ℂ := Real.sqrt (t : ℝ)

theorem continuous_mixLeft : Continuous mixLeft :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))

theorem continuous_mixRight : Continuous mixRight :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val)

theorem mixLeft_mul_self (t : unitInterval) : mixLeft t * mixLeft t = ((1 - (t : ℝ) : ℝ) : ℂ) := by
  rw [mixLeft, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr t.2.2)]

theorem mixRight_mul_self (t : unitInterval) : mixRight t * mixRight t = ((t : ℝ) : ℂ) := by
  rw [mixRight, ← Complex.ofReal_mul, Real.mul_self_sqrt t.2.1]

@[simp] theorem mixLeft_zero : mixLeft 0 = 1 := by simp [mixLeft]
@[simp] theorem mixLeft_one : mixLeft 1 = 0 := by simp [mixLeft]
@[simp] theorem mixRight_zero : mixRight 0 = 0 := by simp [mixRight]
@[simp] theorem mixRight_one : mixRight 1 = 1 := by simp [mixRight]

def mix {V : Type*} [SMul ℂ V] {κ κ₂ : Type} (t : unitInterval) (y : κ → V) (y' : κ₂ → V) :
    κ ⊕ κ₂ → V := Sum.elim (fun i => mixLeft t • y i) (fun i => mixRight t • y' i)

theorem continuous_mix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Type*} [TopologicalSpace X] {κ κ₂ : Type} {y : X → κ → V} {y' : X → κ₂ → V}
    (hy : Continuous y) (hy' : Continuous y') :
    Continuous fun p : unitInterval × X => mix p.1 (y p.2) (y' p.2) := by
  refine continuous_pi fun i => ?_
  rcases i with i | i
  · exact (continuous_mixLeft.comp continuous_fst).smul
      ((continuous_apply i).comp (hy.comp continuous_snd))
  · exact (continuous_mixRight.comp continuous_fst).smul
      ((continuous_apply i).comp (hy'.comp continuous_snd))

theorem norm_mix_lt_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (t : unitInterval) {v w : V} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ‖((1 - (t : ℝ) : ℝ) : ℂ) • v + ((t : ℝ) : ℂ) • w‖ < 1 := by
  have h₀ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h₁ : 0 ≤ (t : ℝ) := t.2.1
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h₀, Real.norm_of_nonneg h₁]
  calc
    (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) * ‖w‖ ≤
        (1 - (t : ℝ)) * max ‖v‖ ‖w‖ + (t : ℝ) * max ‖v‖ ‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₀)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) h₁)
    _ = max ‖v‖ ‖w‖ := by ring
    _ < 1 := max_lt hv hw

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [CompleteSpace B] [DecidableEq σ] in
private theorem yrank_same_smul_apply (c : ℂ) (y : YR Z σ) (ξ : YL Z σ) (w : YR Z σ) :
    yrank (c • y) (c • ξ) w = (c * c) • yrank y ξ w := by
  rw [yrank_smul_left, yrank_smul_right, _root_.smul_apply, _root_.smul_apply, mul_smul]

omit [CompleteSpace B] [DecidableEq σ] in
theorem sigOp_mix {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] (t : unitInterval)
    (y : κ → YR Z σ) (ξ : κ → YL Z σ) (y' : κ₂ → YR Z σ) (ξ' : κ₂ → YL Z σ) :
    sigOp (mix t y y') (mix t ξ ξ') =
      ((1 - (t : ℝ) : ℝ) : ℂ) • sigOp y ξ + ((t : ℝ) : ℂ) • sigOp y' ξ' := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [sigOp, mix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, _root_.add_apply,
    _root_.sum_apply, _root_.smul_apply, yrank_same_smul_apply, mixLeft_mul_self, mixRight_mul_self]
  rw [Finset.smul_sum, Finset.smul_sum]

omit [CompleteSpace B] [DecidableEq σ] in
theorem compress_mix_general (q r s s' : YR Z σ →L[ℂ] YR Z σ) (t : unitInterval)
    (h : ‖q * (r - s) * q‖ < 1) (h' : ‖q * (r - s') * q‖ < 1) :
    ‖q * (r - (((1 - (t : ℝ) : ℝ) : ℂ) • s + ((t : ℝ) : ℂ) • s')) * q‖ < 1 := by
  have ht : ((1 - (t : ℝ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) = 1 := by push_cast; ring
  have he : q * (r - (((1 - (t : ℝ) : ℝ) : ℂ) • s + ((t : ℝ) : ℂ) • s')) * q =
      ((1 - (t : ℝ) : ℝ) : ℂ) • (q * (r - s) * q) +
        ((t : ℝ) : ℂ) • (q * (r - s') * q) := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [mul_apply_eq_comp, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      map_add, map_sub, map_smul, smul_sub]
    have hr : ((1 - (t : ℝ) : ℝ) : ℂ) • q (r (q w)) + ((t : ℝ) : ℂ) • q (r (q w)) =
        q (r (q w)) := by rw [← add_smul, ht, one_smul]
    conv_lhs => rw [← hr]
    abel
  rw [he]
  exact norm_mix_lt_one t h h'

omit [CompleteSpace B] [DecidableEq σ] in
theorem compress_mix (q s s' : YR Z σ →L[ℂ] YR Z σ) (t : unitInterval)
    (h : ‖q * (q - s) * q‖ < 1) (h' : ‖q * (q - s') * q‖ < 1) :
    ‖q * (q - (((1 - (t : ℝ) : ℝ) : ℂ) • s + ((t : ℝ) : ℂ) • s')) * q‖ < 1 :=
  compress_mix_general q q s s' t h h'

def outFamily {X : Type*} [TopologicalSpace X] {κ : Type} [Fintype κ]
    (q : X → YR Z σ →L[ℂ] YR Z σ) (y : X → κ → YR Z σ) (ξ : X → κ → YL Z σ)
    (hq : Continuous q) (hy : Continuous y) (hξ : Continuous ξ)
    (hi : ∀ x, q x * q x = q x) (hr : ∀ x, RLin (q x))
    (hs : ∀ x, ‖q x * (q x - sigOp (y x) (ξ x)) * q x‖ < 1) :
    C(X, Idempotent (BanachUnitization ℂ B) κ) := by
  have hc (x : X) : IsUnit (cOp (q x) (sigOp (y x) (ξ x))) :=
    isUnit_one_sub_of_norm_lt_one (R := YR Z σ →L[ℂ] YR Z σ) (hs x)
  have hsig : Continuous fun x => sigOp (y x) (ξ x) := IndexData.continuous_sigOp_comp hy hξ
  have hdiff : Continuous fun x => q x - sigOp (y x) (ξ x) := by
    change Continuous (q - fun x => sigOp (y x) (ξ x))
    rw [sub_eq_add_neg]
    exact hq.add hsig.neg
  have hp : Continuous fun x => q x * (q x - sigOp (y x) (ξ x)) := hq.clm_comp hdiff
  have hpp : Continuous fun x => q x * (q x - sigOp (y x) (ξ x)) * q x := hp.clm_comp hq
  have hone : Continuous fun _ : X => (1 : YR Z σ →L[ℂ] YR Z σ) := continuous_const
  have hcc : Continuous fun x => cOp (q x) (sigOp (y x) (ξ x)) := by
    change Continuous ((fun _ : X => (1 : YR Z σ →L[ℂ] YR Z σ)) -
      fun x => q x * (q x - sigOp (y x) (ξ x)) * q x)
    rw [sub_eq_add_neg]
    exact hone.add hpp.neg
  have hinv := IndexData.continuous_inverse_comp (σ := σ) hcc hc
  have ht : Continuous fun x => tOp (q x) (sigOp (y x) (ξ x)) :=
    (hq.clm_comp hinv).clm_comp hq
  have hmat : Continuous fun x => outMat (q x) (y x) (ξ x) := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    exact ypair.continuous₂.comp
      (((continuous_apply i).comp hξ).prodMk (ht.clm_apply ((continuous_apply k).comp hy)))
  exact ⟨fun x => ⟨outMat (q x) (y x) (ξ x), outMat_mul_outMat (hi x) (hr x) (hc x)⟩,
    hmat.subtype_mk _⟩

omit [CompleteSpace B] [DecidableEq σ] in
theorem outMat_mix_zero {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] (q : YR Z σ →L[ℂ] YR Z σ)
    (y : κ → YR Z σ) (ξ : κ → YL Z σ) (y' : κ₂ → YR Z σ) (ξ' : κ₂ → YL Z σ) :
    outMat q (mix 0 y y') (mix 0 ξ ξ') = fromBlocks (outMat q y ξ) 0 0 0 := by
  have hs : sigOp (mix 0 y y') (mix 0 ξ ξ') = sigOp y ξ := by
    rw [sigOp_mix]
    apply ContinuousLinearMap.ext
    intro w
    have hz : ((0 : unitInterval) : ℝ) = 0 := rfl
    simp only [_root_.add_apply, _root_.smul_apply, hz, sub_zero,
      Complex.ofReal_one, Complex.ofReal_zero]
    rw [one_smul, zero_smul, add_zero]
  ext (k | k) (l | l) <;> simp only [outMat, hs] <;> simp [mix, outMat]

omit [CompleteSpace B] [DecidableEq σ] in
theorem outMat_mix_one {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] (q : YR Z σ →L[ℂ] YR Z σ)
    (y : κ → YR Z σ) (ξ : κ → YL Z σ) (y' : κ₂ → YR Z σ) (ξ' : κ₂ → YL Z σ) :
    outMat q (mix 1 y y') (mix 1 ξ ξ') = fromBlocks 0 0 0 (outMat q y' ξ') := by
  have hs : sigOp (mix 1 y y') (mix 1 ξ ξ') = sigOp y' ξ' := by
    rw [sigOp_mix]
    apply ContinuousLinearMap.ext
    intro w
    have ho : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [_root_.add_apply, _root_.smul_apply, ho, sub_self,
      Complex.ofReal_one, Complex.ofReal_zero]
    rw [zero_smul, one_smul, zero_add]
  ext (k | k) (l | l) <;> simp only [outMat, hs] <;> simp [mix, outMat]

omit [CompleteSpace B] in
private theorem outMat_mix_boundary
    {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {τ τ' : Type} [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ']
    (d : IndexData π σ τ) (d' : IndexData π σ τ')
    (t : unitInterval) (x : axis ℂ j (a+1) → unitInterval) (hx : x ∈ Cube.boundary (axis ℂ j (a+1))) :
    outMat (d.q x) (mix t (d.y' x) (d'.y' x)) (mix t (d.ξ' x) (d'.ξ' x)) =
      outMat (Z := Z) (σ := σ) iotaD (mix t (stdRight (τ := τ)) (stdRight (τ := τ')))
        (mix t (stdLeft (τ := τ)) (stdLeft (τ := τ'))) := by
  rw [d.q_boundary hx, d.boundary_y' x hx, d.boundary_ξ' x hx,
    d'.boundary_y' x hx, d'.boundary_ξ' x hx]

private def mixOutputFamily
    {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {τ τ' : Type} [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ'] (d : IndexData π σ τ) (d' : IndexData π σ τ')
    (hq : d.q = d'.q) :
    C(unitInterval × (axis ℂ j (a+1) → unitInterval),
      Idempotent (BanachUnitization ℂ B) ((σ ⊕ τ) ⊕ (σ ⊕ τ'))) := by
  refine outFamily (Z := Z) (σ := σ) (fun p => d.q p.2)
      (fun p => mix p.1 (d.y' p.2) (d'.y' p.2))
      (fun p => mix p.1 (d.ξ' p.2) (d'.ξ' p.2))
      (d.continuous_q.comp continuous_snd)
      (continuous_mix d.continuous_y' d'.continuous_y')
      (continuous_mix d.continuous_ξ' d'.continuous_ξ')
      (fun p => d.q_mul_q p.2) (fun p => d.rlin_q p.2) ?_
  intro p
  rw [sigOp_mix]
  apply compress_mix _ _ _ _ (d.small_c p.2)
  let normDefect : (YR Z σ →L[ℂ] YR Z σ) → ℝ := fun T =>
    ‖T * (T - sigOp (d'.y' p.2) (d'.ξ' p.2)) * T‖
  exact (congrArg normDefect (congrFun hq p.2)).trans_lt (d'.small_c p.2)

private def mixReferenceFamily {X : Type*} [TopologicalSpace X] {τ τ' : Type}
    [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ'] :
    C(unitInterval × X, Idempotent (BanachUnitization ℂ B) ((σ ⊕ τ) ⊕ (σ ⊕ τ'))) := by
  refine outFamily (Z := Z) (σ := σ) (fun _ => (iotaD : YR Z σ →L[ℂ] YR Z σ))
      (fun p => mix p.1 (stdRight (τ := τ)) (stdRight (τ := τ')))
      (fun p => mix p.1 (stdLeft (τ := τ)) (stdLeft (τ := τ')))
      continuous_const (continuous_mix continuous_const continuous_const)
      (continuous_mix continuous_const continuous_const)
      (fun _ => iotaD_mul_iotaD) (fun _ => rlin_iotaD) ?_
  intro p
  rw [sigOp_mix, sigOp_std, sigOp_std]
  exact compress_mix _ _ _ _ (by simp) (by simp)

private theorem mixFamilies_boundary
    {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {τ τ' : Type} [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ']
    (d : IndexData π σ τ) (d' : IndexData π σ τ') (hq : d.q = d'.q)
    (t : unitInterval) (x : axis ℂ j (a+1) → unitInterval) (hx : x ∈ Cube.boundary (axis ℂ j (a+1))) :
    mixOutputFamily d d' hq (t, x) =
      mixReferenceFamily (Z := Z) (σ := σ) (τ := τ) (τ' := τ') (t, x) :=
  Subtype.ext (outMat_mix_boundary d d' t x hx)

theorem IndexData.cls_eq_same_step
    {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {τ τ' : Type} [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ'] (d : IndexData π σ τ) (d' : IndexData π σ τ')
    (hstep : d.toStepOne = d'.toStepOne) : d.cls = d'.cls := by
  let X' := axis ℂ j (a+1) → unitInterval
  let D := BanachUnitization ℂ B
  let κ := σ ⊕ τ
  let κ₂ := σ ⊕ τ'
  have hq : d.q = d'.q := congrArg StepOne.q hstep
  let u := mixOutputFamily d d' hq
  let v : C(unitInterval × X', Idempotent D (κ ⊕ κ₂)) := mixReferenceFamily (Z := Z)
  let zκ : C(X', Idempotent D κ) := ContinuousMap.const _ ⟨0, by simp⟩
  let zκ₂ : C(X', Idempotent D κ₂) := ContinuousMap.const _ ⟨0, by simp⟩
  let r := ContinuousMap.const X' (blockOne σ τ : Idempotent D κ)
  let r' := ContinuousMap.const X' (blockOne σ τ' : Idempotent D κ₂)
  have hb0 : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)),
      blockFamily d.out zκ₂ x = blockFamily r zκ₂ x :=
    fun x hx => congrArg (fun p => blockIdempotent p (zκ₂ x)) (d.out_boundary hx)
  have hb1 : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)),
      blockFamily zκ d'.out x = blockFamily zκ r' x :=
    fun x hx => congrArg (blockIdempotent (zκ x)) (d'.out_boundary hx)
  have hm : classAt a (pairDifferenceCube (blockFamily d.out zκ₂) (blockFamily r zκ₂) hb0) =
      classAt a (pairDifferenceCube (blockFamily zκ d'.out) (blockFamily zκ r') hb1) := by
    refine classAt_pairDifferenceCube_homotopy a hb0 hb1 u v ?_ ?_ ?_ ?_ ?_
    · intro x
      apply Subtype.ext
      exact outMat_mix_zero (d.q x) (d.y' x) (d.ξ' x) (d'.y' x) (d'.ξ' x)
    · intro x
      apply Subtype.ext
      have h := outMat_mix_zero (Z := Z) (σ := σ) iotaD (stdRight (τ := τ)) (stdLeft (τ := τ))
        (stdRight (τ := τ')) (stdLeft (τ := τ'))
      rw [outMat_boundary] at h
      exact h
    · intro x
      apply Subtype.ext
      have h := outMat_mix_one (d.q x) (d.y' x) (d.ξ' x) (d'.y' x) (d'.ξ' x)
      refine h.trans ?_
      rw [show d.q x = d'.q x from congrFun hq x]
      rfl
    · intro x
      apply Subtype.ext
      have h := outMat_mix_one (Z := Z) (σ := σ) iotaD (stdRight (τ := τ)) (stdLeft (τ := τ))
        (stdRight (τ := τ')) (stdLeft (τ := τ'))
      rw [outMat_boundary] at h
      exact h
    · intro t x hx
      exact mixFamilies_boundary d d' hq t x hx
  have hleft := classAt_pairDifferenceCube_block a zκ₂ (fun x hx => d.out_boundary hx) hb0
  let e : κ ⊕ κ₂ ≃ κ₂ ⊕ κ := Equiv.sumComm _ _
  have hre : reindexFamily e (blockFamily zκ d'.out) = blockFamily d'.out zκ :=
    reindex_blockFamily_swap zκ d'.out
  have hre' : reindexFamily e (blockFamily zκ r') = blockFamily r' zκ :=
    reindex_blockFamily_swap zκ r'
  have hb2 : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), blockFamily d'.out zκ x =
      blockFamily r' zκ x :=
    fun x hx => congrArg (fun p => blockIdempotent p (zκ x)) (d'.out_boundary hx)
  have hright := classAt_pairDifferenceCube_block a zκ (fun x hx => d'.out_boundary hx) hb2
  have hswap := classAt_pairDifferenceCube_reindex a e hb1
    (fun x hx => congrArg (reindexIdempotent e) (hb1 x hx))
  simp only [hre, hre'] at hswap
  exact hleft.symm.trans (hm.trans (hswap.symm.trans hright))


end Bost.Lafforgue
