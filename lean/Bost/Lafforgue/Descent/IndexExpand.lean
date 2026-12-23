module

public import Bost.Lafforgue.Descent.IndexNatural

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.TopK Bost.Spec Matrix

namespace Bost.Lafforgue


variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [CompleteSpace B] {Z : BanachPair ℂ B} {j : ℤ} {a : ℕ}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Stabilize

variable {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

def pad (e : κ ≃ σ ⊕ ν) : (σ → W) →L[ℂ] (κ → W) :=
  ContinuousLinearMap.pi fun k => Sum.elim (fun i => ContinuousLinearMap.proj i) (fun _ => 0) (e k)

def padExtra (e : κ ≃ σ ⊕ ν) : (ν → W) →L[ℂ] (κ → W) :=
  ContinuousLinearMap.pi fun k => Sum.elim (fun _ => 0) (fun i => ContinuousLinearMap.proj i) (e k)

omit [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] in
@[simp] theorem pad_apply (e : κ ≃ σ ⊕ ν) (w : σ → W) (k : κ) :
    pad e w k = Sum.elim w 0 (e k) := by
  rcases h : e k with i | i <;> simp [pad, h]

omit [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] in
@[simp] theorem padExtra_apply (e : κ ≃ σ ⊕ ν) (w : ν → W) (k : κ) :
    padExtra e w k = Sum.elim (0 : σ → W) w (e k) := by
  rcases h : e k with i | i <;> simp [padExtra, h]

local notation "D" => BanachUnitization ℂ B

def padR (e : κ ≃ σ ⊕ ν) : YR Z σ →L[ℂ] YR Z κ :=
  (ContinuousLinearMap.id ℂ Z.Right).prodMap (pad e)

def padL (e : κ ≃ σ ⊕ ν) : YL Z σ →L[ℂ] YL Z κ :=
  (ContinuousLinearMap.id ℂ Z.Left).prodMap (pad e)

def extraR (e : κ ≃ σ ⊕ ν) : (ν → D) →L[ℂ] YR Z κ :=
  (0 : (ν → D) →L[ℂ] Z.Right).prod (padExtra e)

def extraL (e : κ ≃ σ ⊕ ν) : (ν → D) →L[ℂ] YL Z κ :=
  (0 : (ν → D) →L[ℂ] Z.Left).prod (padExtra e)

omit [CompleteSpace B] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] in
@[simp] theorem padR_apply (e : κ ≃ σ ⊕ ν) (v : YR Z σ) : padR e v = (v.1, pad e v.2) := rfl
omit [CompleteSpace B] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] in
@[simp] theorem padL_apply (e : κ ≃ σ ⊕ ν) (v : YL Z σ) : padL e v = (v.1, pad e v.2) := rfl
omit [CompleteSpace B] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] in
@[simp] theorem extraR_apply (e : κ ≃ σ ⊕ ν) (v : ν → D) : extraR (Z := Z) e v = (0, padExtra e v) := rfl
omit [CompleteSpace B] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] in
@[simp] theorem extraL_apply (e : κ ≃ σ ⊕ ν) (v : ν → D) : extraL (Z := Z) e v = (0, padExtra e v) := rfl

omit [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem sum_by_equiv (e : κ ≃ σ ⊕ ν) {V : Type*} [AddCommMonoid V] (f : κ → V) :
    ∑ k, f k = (∑ i, f (e.symm (Sum.inl i))) + (∑ i, f (e.symm (Sum.inr i))) := by
  calc
    ∑ k, f k = ∑ i : σ ⊕ ν, f (e.symm i) := (e.symm.sum_comp f).symm
    _ = _ := Fintype.sum_sum_type _

omit [CompleteSpace B] in
omit [DecidableEq σ] [Fintype ν] [DecidableEq ν] [DecidableEq κ] in
theorem padR_norm (e : κ ≃ σ ⊕ ν) (w : YR Z σ) : ‖padR e w‖ ≤ ‖w‖ := by
  refine norm_prod_le_iff.mpr ⟨norm_fst_le w, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_⟩
  change ‖pad e w.2 k‖ ≤ ‖w‖
  rw [pad_apply]
  rcases h : e k with i | i
  · exact (norm_le_pi_norm w.2 i).trans (norm_snd_le w)
  · simp

omit [CompleteSpace B] in
omit [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] in
theorem split_pad (e : κ ≃ σ ⊕ ν) (w : YR Z κ) :
    w = padR e (w.1, fun i => w.2 (e.symm (Sum.inl i))) +
        extraR e (fun i => w.2 (e.symm (Sum.inr i))) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp
  · rcases h : e k with i | i
    · have he : e.symm (Sum.inl i) = k := by rw [← h, e.symm_apply_apply]
      simp [h, he]
    · have he : e.symm (Sum.inr i) = k := by rw [← h, e.symm_apply_apply]
      simp [h, he]

omit [CompleteSpace B] [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem extend_norm_le (e : κ ≃ σ ⊕ ν) {T : YR Z σ →L[ℂ] YR Z σ}
    {S : YR Z κ →L[ℂ] YR Z κ}
    (hT : Intw (padR e) T S) (hzero : Intw (extraR e) 0 S) : ‖S‖ ≤ ‖T‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  let w₁ : YR Z σ := (w.1, fun i => w.2 (e.symm (Sum.inl i)))
  let w₂ : ν → D := fun i => w.2 (e.symm (Sum.inr i))
  have hn : ‖w₁‖ ≤ ‖w‖ := norm_prod_le_iff.mpr ⟨norm_fst_le w,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (norm_le_pi_norm w.2 _).trans (norm_snd_le w)⟩
  have he : S w = padR e (T w₁) := by
    rw [show w = padR e w₁ + extraR e w₂ from split_pad e w, map_add, hT, hzero]
    simp
  rw [he]
  exact (padR_norm _ _).trans ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))

omit [CompleteSpace B] in
omit [DecidableEq σ] [Fintype ν] [DecidableEq ν] [DecidableEq κ] in
theorem padR_yact (e : κ ≃ σ ⊕ ν) (y : YR Z σ) (d : D) :
    padR e (yact y d) = yact (padR e y) d := by
  refine Prod.ext rfl (funext fun k => ?_)
  rcases h : e k with i | i <;> simp [h]

omit [CompleteSpace B] in
omit [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [DecidableEq κ] in
theorem extraR_yact (e : κ ≃ σ ⊕ ν) (y : ν → D) (d : D) :
    extraR (Z := Z) e (fun i => y i * d) = yact (extraR e y) d := by
  refine Prod.ext (by simp [ractL_apply]) (funext fun k => ?_)
  rcases h : e k with i | i <;> simp [h]

omit [CompleteSpace B] in
omit [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem ypair_pad (e : κ ≃ σ ⊕ ν) (ξ : YL Z σ) (y : YR Z σ) :
    ypair (padL e ξ) (padR e y) = ypair ξ y := by
  simp only [ypair_apply, padL_apply, padR_apply, pad_apply]
  rw [sum_by_equiv e]
  simp

omit [CompleteSpace B] in
omit [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem ypair_pad_extra (e : κ ≃ σ ⊕ ν) (ξ : YL Z σ) (y : ν → D) :
    ypair (padL e ξ) (extraR e y) = 0 := by
  simp only [ypair_apply, padL_apply, extraR_apply, pad_apply, padExtra_apply]
  rw [sum_by_equiv e]
  simp

omit [CompleteSpace B] in
omit [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem ypair_extra_pad (e : κ ≃ σ ⊕ ν) (ξ : ν → D) (y : YR Z σ) :
    ypair (extraL e ξ) (padR e y) = 0 := by
  simp only [ypair_apply, extraL_apply, padR_apply, pad_apply, padExtra_apply]
  rw [sum_by_equiv e]
  simp

omit [CompleteSpace B] in
omit [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem ypair_extra (e : κ ≃ σ ⊕ ν) (ξ y : ν → D) :
    ypair (extraL (Z := Z) e ξ) (extraR e y) = ∑ i, ξ i * y i := by
  simp only [ypair_apply, extraL_apply, extraR_apply, padExtra_apply]
  rw [sum_by_equiv e]
  simp

omit [CompleteSpace B] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [DecidableEq κ] in
theorem intw_embZ_pad (e : κ ≃ σ ⊕ ν) (T : Z.Right →L[ℂ] Z.Right) :
    Intw (padR (Z := Z) e) (embZ (σ := σ) T) (embZ (σ := κ) T) := fun w => by simp

omit [CompleteSpace B] [Fintype σ] [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem intw_embZ_extra (e : κ ≃ σ ⊕ ν) (T : Z.Right →L[ℂ] Z.Right) :
    Intw (extraR (Z := Z) e) 0 (embZ (σ := κ) T) := fun w => by simp

omit [CompleteSpace B] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [DecidableEq κ] in
theorem intw_iotaD_pad (e : κ ≃ σ ⊕ ν) :
    Intw (padR (Z := Z) e) iotaD iotaD := fun w => by simp

omit [CompleteSpace B] [Fintype σ] [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem intw_iotaD_extra (e : κ ≃ σ ⊕ ν) :
    Intw (extraR (Z := Z) e) 1 iotaD := fun w => by simp

omit [CompleteSpace B] [DecidableEq σ] [DecidableEq ν] [DecidableEq κ] in
theorem intw_yrank_pad (e : κ ≃ σ ⊕ ν) (y : YR Z σ) (ξ : YL Z σ) :
    Intw (padR e) (yrank y ξ) (yrank (padR e y) (padL e ξ)) := fun w => by
  rw [yrank_apply, yrank_apply, ypair_pad, padR_yact]

omit [CompleteSpace B] in
omit [Fintype σ] [Fintype ν] [DecidableEq ν] [Fintype κ] in
theorem padR_stdR (e : κ ≃ σ ⊕ ν) (i : σ) : padR (Z := Z) e (stdR i) =
    stdR (e.symm (Sum.inl i)) := by
  refine Prod.ext rfl (funext fun k => ?_)
  simp only [padR_apply, stdR, pad_apply, Pi.single_apply]
  rcases h : e k with j | j
  · have he : k = e.symm (Sum.inl i) ↔ j = i := by rw [← e.apply_eq_iff_eq, h, e.apply_symm_apply]; simp
    simp [he, Pi.single_apply]
  · have he : k ≠ e.symm (Sum.inl i) := by intro he; simp [he] at h
    simp [he]

omit [CompleteSpace B] in
omit [Fintype σ] [Fintype ν] [DecidableEq ν] [Fintype κ] in
theorem padL_stdL (e : κ ≃ σ ⊕ ν) (i : σ) : padL (Z := Z) e (stdL i) =
    stdL (e.symm (Sum.inl i)) := by
  refine Prod.ext rfl (funext fun k => ?_)
  simp only [padL_apply, stdL, pad_apply, Pi.single_apply]
  rcases h : e k with j | j
  · have he : k = e.symm (Sum.inl i) ↔ j = i := by rw [← e.apply_eq_iff_eq, h, e.apply_symm_apply]; simp
    simp [he, Pi.single_apply]
  · have he : k ≠ e.symm (Sum.inl i) := by intro he; simp [he] at h
    simp [he]

omit [CompleteSpace B] in
omit [Fintype σ] [DecidableEq σ] [Fintype ν] [Fintype κ] in
theorem extraR_stdR (e : κ ≃ σ ⊕ ν) (i : ν) :
    extraR (Z := Z) e (Pi.single i 1) = stdR (e.symm (Sum.inr i)) := by
  refine Prod.ext rfl (funext fun k => ?_)
  simp only [extraR_apply, stdR, padExtra_apply, Pi.single_apply]
  rcases h : e k with j | j
  · have he : k ≠ e.symm (Sum.inr i) := by intro he; simp [he] at h
    simp [he]
  · have he : k = e.symm (Sum.inr i) ↔ j = i := by rw [← e.apply_eq_iff_eq, h, e.apply_symm_apply]; simp
    simp [he, Pi.single_apply]

omit [CompleteSpace B] in
omit [Fintype σ] [DecidableEq σ] [Fintype ν] [Fintype κ] in
theorem extraL_stdL (e : κ ≃ σ ⊕ ν) (i : ν) :
    extraL (Z := Z) e (Pi.single i 1) = stdL (e.symm (Sum.inr i)) := by
  refine Prod.ext rfl (funext fun k => ?_)
  simp only [extraL_apply, stdL, padExtra_apply, Pi.single_apply]
  rcases h : e k with j | j
  · have he : k ≠ e.symm (Sum.inr i) := by intro he; simp [he] at h
    simp [he]
  · have he : k = e.symm (Sum.inr i) ↔ j = i := by rw [← e.apply_eq_iff_eq, h, e.apply_symm_apply]; simp
    simp [he, Pi.single_apply]

omit [CompleteSpace B] [DecidableEq ν] in
theorem intw_row_pad (e : κ ≃ σ ⊕ ν) (y : σ → Z.Right) :
    Intw (padR e) (rowOp y) (rowOp (pad e y)) := fun w => by
  rw [rowOp_apply, padR_apply, rowOp_apply, padR_apply]
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [pad_apply]
    rw [sum_by_equiv e]
    simp [ractL_apply]
  · simp

omit [CompleteSpace B] [DecidableEq σ] [DecidableEq ν] in
theorem intw_row_extra (e : κ ≃ σ ⊕ ν) (y : σ → Z.Right) :
    Intw (extraR e) 0 (rowOp (pad e y)) := fun w => by
  rw [rowOp_apply, extraR_apply]
  simp only [_root_.zero_apply, map_zero, pad_apply, padExtra_apply]
  refine Prod.ext ?_ rfl
  rw [sum_by_equiv e]
  simp [ractL_apply]

omit [CompleteSpace B] [Fintype ν] [DecidableEq ν] in
theorem intw_col_pad (e : κ ≃ σ ⊕ ν) (ξ : σ → Z.Left) :
    Intw (padR e) (colOp ξ) (colOp (pad e ξ)) := fun w => by
  rw [colOp_apply, padR_apply, colOp_apply, padR_apply]
  refine Prod.ext rfl (funext fun k => ?_)
  rcases h : e k with i | i <;> simp [h]

omit [CompleteSpace B] in
omit [Fintype σ] [DecidableEq σ] [DecidableEq ν] in
theorem intw_col_extra (e : κ ≃ σ ⊕ ν) (ξ : σ → Z.Left) :
    Intw (extraR e) 0 (colOp (pad e ξ)) := fun w => by
  simp [colOp_apply]; rfl

variable {X : Type*} [TopologicalSpace X] {A : Set X} {π : IndexProblem Z X A}

def StepOne.expand (s : StepOne π σ) (e : κ ≃ σ ⊕ ν) : StepOne π κ where
  y x := pad e (s.y x)
  ξ x := pad e (s.ξ x)
  continuous_y := (pad e).continuous.comp s.continuous_y
  continuous_ξ := (pad e).continuous.comp s.continuous_ξ
  boundary_y x hx := by rw [s.boundary_y x hx, map_zero]
  boundary_ξ x hx := by rw [s.boundary_ξ x hx, map_zero]
  small_v x := by
    have hP := intw_embZ_pad e (π.P x).2
    have hQ := intw_embZ_pad e (π.Q x).2
    have hY := intw_row_pad e (s.y x)
    have hC := intw_col_pad e (s.ξ x)
    have hp := intw_embZ_extra e (π.P x).2
    have hq := intw_embZ_extra e (π.Q x).2
    have hy := intw_row_extra e (s.y x)
    have hc := intw_col_extra e (s.ξ x)
    exact (extend_norm_le e
      ((hQ.mul ((hQ.sub ((hQ.mul hP).mul hQ)).sub (hY.mul hC))).mul hQ)
      (by simpa using (hq.mul ((hq.sub ((hq.mul hp).mul hq)).sub (hy.mul hc))).mul hq)).trans_lt
      (s.small_v x)

omit [DecidableEq ν] in
theorem StepOne.intw_expand (s : StepOne π σ) (e : κ ≃ σ ⊕ ν) (x : X) :
    Intw (padR e) (s.q x) ((s.expand e).q x) := by
  have hP := intw_embZ_pad e (π.P x).2
  have hQ := intw_embZ_pad e (π.Q x).2
  have hY := intw_row_pad e (s.y x)
  have hC := intw_col_pad e (s.ξ x)
  have hv := intw_one.sub ((hQ.mul ((hQ.sub ((hQ.mul hP).mul hQ)).sub (hY.mul hC))).mul hQ)
  have hvu : IsUnit (vOp (π.P x).2 (π.Q x).2 (s.y x) (s.ξ x)) :=
    isUnit_one_sub_of_norm_lt_one (R := YR Z σ →L[ℂ] YR Z σ) (s.small_v x)
  have hvu' : IsUnit (vOp (π.P x).2 (π.Q x).2 ((s.expand e).y x) ((s.expand e).ξ x)) :=
    isUnit_one_sub_of_norm_lt_one (R := YR Z κ →L[ℂ] YR Z κ) ((s.expand e).small_v x)
  exact (hP.add (intw_iotaD_pad e)).sub ((((hP.add hC).mul hQ).mul (hv.inverse hvu hvu')).mul
    (hQ.mul (hP.add hY)))

omit [DecidableEq ν] in
theorem StepOne.intw_expand_extra (s : StepOne π σ) (e : κ ≃ σ ⊕ ν) (x : X) :
    Intw (extraR e) 1 ((s.expand e).q x) := by
  have hp := intw_embZ_extra e (π.P x).2
  have hq := intw_embZ_extra e (π.Q x).2
  have hy := intw_row_extra e (s.y x)
  have hc := intw_col_extra e (s.ξ x)
  have hv : Intw (extraR e) 1 (vOp (π.P x).2 (π.Q x).2 ((s.expand e).y x) ((s.expand e).ξ x)) := by
    change Intw (extraR e) 1 (1 - embZ (π.Q x).2 *
      (embZ (π.Q x).2 - embZ (π.Q x).2 * embZ (π.P x).2 * embZ (π.Q x).2 -
        rowOp (pad e (s.y x)) * colOp (pad e (s.ξ x))) * embZ (π.Q x).2)
    simpa only [mul_zero, zero_mul, sub_zero] using
      intw_one.sub ((hq.mul ((hq.sub ((hq.mul hp).mul hq)).sub (hy.mul hc))).mul hq)
  have hvu' : IsUnit (vOp (π.P x).2 (π.Q x).2 ((s.expand e).y x) ((s.expand e).ξ x)) :=
    isUnit_one_sub_of_norm_lt_one (R := YR Z κ →L[ℂ] YR Z κ) ((s.expand e).small_v x)
  change Intw (extraR e) 1 (embZ (π.P x).2 + iotaD -
    ((embZ (π.P x).2 + colOp (pad e (s.ξ x))) * embZ (π.Q x).2 *
      Ring.inverse (vOp (π.P x).2 (π.Q x).2 ((s.expand e).y x) ((s.expand e).ξ x))) *
      (embZ (π.Q x).2 * (embZ (π.P x).2 + rowOp (pad e (s.y x)))))
  simpa only [zero_add, add_zero, zero_mul, mul_zero, sub_zero] using
    (hp.add (intw_iotaD_extra e)).sub
      ((((hp.add hc).mul hq).mul (hv.inverse isUnit_one hvu')).mul (hq.mul (hp.add hy)))

def expandEquiv (e : κ ≃ σ ⊕ ν) (τ : Type) : κ ⊕ τ ≃ (σ ⊕ τ) ⊕ ν :=
  (Equiv.sumCongr e (Equiv.refl τ)).trans ((Equiv.sumAssoc σ ν τ).trans
    ((Equiv.sumCongr (Equiv.refl σ) (Equiv.sumComm ν τ)).trans (Equiv.sumAssoc σ τ ν).symm))

def expandY {τ : Type} (e : κ ≃ σ ⊕ ν) (y : σ ⊕ τ → YR Z σ) :
    κ ⊕ τ → YR Z κ :=
  fun i => Sum.elim (fun k => padR e (y k)) (fun k => extraR e (Pi.single k 1)) (expandEquiv e τ i)

def expandXi {τ : Type} (e : κ ≃ σ ⊕ ν) (ξ : σ ⊕ τ → YL Z σ) :
    κ ⊕ τ → YL Z κ :=
  fun i => Sum.elim (fun k => padL e (ξ k)) (fun k => extraL e (Pi.single k 1)) (expandEquiv e τ i)

omit [CompleteSpace B] in
omit [DecidableEq σ] [DecidableEq κ] in
theorem sigOp_expand {τ : Type} [Fintype τ] [DecidableEq τ] (e : κ ≃ σ ⊕ ν)
    (y : σ ⊕ τ → YR Z σ) (ξ : σ ⊕ τ → YL Z σ) :
    sigOp (expandY e y) (expandXi e ξ) =
      (∑ k, yrank (padR e (y k)) (padL e (ξ k))) +
        ∑ k : ν, yrank (extraR e (Pi.single k 1)) (extraL e (Pi.single k 1)) := by
  unfold sigOp
  rw [sum_by_equiv (expandEquiv e τ)]
  simp [expandY, expandXi]

omit [CompleteSpace B] [DecidableEq σ] [DecidableEq κ] in
theorem intw_sigOp_pad {τ : Type} [Fintype τ] [DecidableEq τ] (e : κ ≃ σ ⊕ ν)
    (y : σ ⊕ τ → YR Z σ) (ξ : σ ⊕ τ → YL Z σ) :
    Intw (padR e) (sigOp y ξ) (sigOp (expandY e y) (expandXi e ξ)) := by
  rw [sigOp_expand]
  have h₁ : Intw (padR (Z := Z) e) (sigOp y ξ)
      (∑ k, yrank (padR e (y k)) (padL e (ξ k))) :=
    fun w => by
      simp only [sigOp, _root_.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => intw_yrank_pad e (y k) (ξ k) w
  have h₂ : Intw (padR (Z := Z) e) 0 (∑ k : ν, yrank (extraR (Z := Z) e (Pi.single k 1)) (extraL e (Pi.single k 1))) := by
    intro w
    simp only [_root_.sum_apply, yrank_apply, ypair_extra_pad, map_zero, Finset.sum_const_zero, _root_.zero_apply]
  simpa only [sigOp, add_zero] using h₁.add h₂

omit [CompleteSpace B] [DecidableEq σ] [DecidableEq κ] in
theorem intw_sigOp_extra {τ : Type} [Fintype τ] [DecidableEq τ] (e : κ ≃ σ ⊕ ν)
    (y : σ ⊕ τ → YR Z σ) (ξ : σ ⊕ τ → YL Z σ) :
    Intw (extraR e) 1 (sigOp (expandY e y) (expandXi e ξ)) := by
  rw [sigOp_expand]
  have h₁ : Intw (extraR e) 0 (∑ k, yrank (padR e (y k)) (padL e (ξ k))) := by
    intro w
    simp only [_root_.sum_apply, yrank_apply, ypair_pad_extra, map_zero, Finset.sum_const_zero, _root_.zero_apply]
  have h₂ : Intw (extraR (Z := Z) e) 1 (∑ k : ν, yrank (extraR (Z := Z) e (Pi.single k 1)) (extraL e (Pi.single k 1))) := by
    intro w
    simp only [_root_.sum_apply, yrank_apply, ypair_extra, one_apply_eq_self, ← extraR_yact, ← map_sum]
    congr 1
    funext j
    simp only [Finset.sum_apply, Pi.single_apply]
    simp
  simpa only [zero_add] using h₁.add h₂

def IndexData.expand {τ : Type} [Fintype τ] [DecidableEq τ] (d : IndexData π σ τ) (e : κ ≃ σ ⊕ ν) :
    IndexData π κ τ where
  toStepOne := d.toStepOne.expand e
  y' x := expandY e (d.y' x)
  ξ' x := expandXi e (d.ξ' x)
  continuous_y' := continuous_pi fun i => by
    unfold expandY
    rcases h : expandEquiv e τ i with j | j
    · exact (padR e).continuous.comp ((continuous_apply j).comp d.continuous_y')
    · exact continuous_const
  continuous_ξ' := continuous_pi fun i => by
    unfold expandXi
    rcases h : expandEquiv e τ i with j | j
    · exact (padL e).continuous.comp ((continuous_apply j).comp d.continuous_ξ')
    · exact continuous_const
  small_c x := by
    have hq := d.toStepOne.intw_expand e x
    have hq' := d.toStepOne.intw_expand_extra e x
    have hs := intw_sigOp_pad e (d.y' x) (d.ξ' x)
    have hs' := intw_sigOp_extra e (d.y' x) (d.ξ' x)
    exact (extend_norm_le e ((hq.mul (hq.sub hs)).mul hq)
      (by simpa using (hq'.mul (hq'.sub hs')).mul hq')).trans_lt (d.small_c x)
  boundary_y' x hx := by
    rw [d.boundary_y' x hx]
    funext i
    rcases i with k | k
    · rcases h : e k with i | i
      · have he : e.symm (Sum.inl i) = k := by rw [← h, e.symm_apply_apply]
        simp [expandY, expandEquiv, h, stdRight]; exact (padR_stdR e i).trans (congrArg stdR he)
      · have he : e.symm (Sum.inr i) = k := by rw [← h, e.symm_apply_apply]
        simp [expandY, expandEquiv, h, stdRight]; exact (extraR_stdR e i).trans (congrArg stdR he)
    · simp [expandY, expandEquiv, stdRight]
  boundary_ξ' x hx := by
    rw [d.boundary_ξ' x hx]
    funext i
    rcases i with k | k
    · rcases h : e k with i | i
      · have he : e.symm (Sum.inl i) = k := by rw [← h, e.symm_apply_apply]
        simp [expandXi, expandEquiv, h, stdLeft]; exact (padL_stdL e i).trans (congrArg stdL he)
      · have he : e.symm (Sum.inr i) = k := by rw [← h, e.symm_apply_apply]
        simp [expandXi, expandEquiv, h, stdLeft]; exact (extraL_stdL e i).trans (congrArg stdL he)
    · simp [expandXi, expandEquiv, stdLeft]

theorem IndexData.intw_t_expand {τ : Type} [Fintype τ] [DecidableEq τ] (d : IndexData π σ τ)
    (e : κ ≃ σ ⊕ ν) (x : X) :
    Intw (padR e) (tOp (d.q x) (sigOp (d.y' x) (d.ξ' x)))
      (tOp ((d.expand e).q x) (sigOp ((d.expand e).y' x) ((d.expand e).ξ' x))) := by
  have hq := d.toStepOne.intw_expand e x
  have hs := intw_sigOp_pad e (d.y' x) (d.ξ' x)
  exact (hq.mul ((intw_one.sub ((hq.mul (hq.sub hs)).mul hq)).inverse
    (d.isUnit_c x) ((d.expand e).isUnit_c x))).mul hq

theorem IndexData.intw_t_expand_extra {τ : Type} [Fintype τ] [DecidableEq τ] (d : IndexData π σ τ)
    (e : κ ≃ σ ⊕ ν) (x : X) :
    Intw (extraR e) 1 (tOp ((d.expand e).q x) (sigOp ((d.expand e).y' x) ((d.expand e).ξ' x))) := by
  let Q := (d.expand e).q x
  let S := sigOp ((d.expand e).y' x) ((d.expand e).ξ' x)
  let C := cOp Q S
  have hq (w : ν → D) : Q (extraR e w) = extraR e w :=
    (d.toStepOne.intw_expand_extra e x w).trans (by rw [one_apply_eq_self])
  have hs (w : ν → D) : S (extraR e w) = extraR e w :=
    (intw_sigOp_extra e (d.y' x) (d.ξ' x) w).trans (by rw [one_apply_eq_self])
  have hc (w : ν → D) : C (extraR e w) = extraR e w := by
    change (1 - Q * (Q - S) * Q) (extraR e w) = _
    simp only [_root_.sub_apply, mul_apply_eq_comp, one_apply_eq_self, hq, hs, sub_self, map_zero, sub_zero]
  have hu : IsUnit C := (d.expand e).isUnit_c x
  have hi (w : ν → D) : Ring.inverse C (extraR e w) = extraR e w := by
    calc
      Ring.inverse C (extraR e w) = Ring.inverse C (C (extraR e w)) := congrArg (fun z : YR Z κ => (Ring.inverse C : YR Z κ →L[ℂ] YR Z κ) z) (hc w).symm
      _ = extraR e w := by rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  intro w
  change (Q * Ring.inverse C * Q) (extraR e w) = extraR e ((1 : (ν → D) →L[ℂ] (ν → D)) w)
  simp only [mul_apply_eq_comp, hq, hi, one_apply_eq_self]

theorem IndexData.out_expand {τ : Type} [Fintype τ] [DecidableEq τ] (d : IndexData π σ τ)
    (e : κ ≃ σ ⊕ ν) :
    reindexFamily (expandEquiv e τ) (d.expand e).out =
      blockFamily d.out (ContinuousMap.const _ ⟨1, by simp⟩) := by
  refine ContinuousMap.ext fun x => Subtype.ext (Matrix.ext fun i k => ?_)
  let T := tOp ((d.expand e).q x) (sigOp ((d.expand e).y' x) ((d.expand e).ξ' x))
  have hTl (w : YR Z σ) : T (padR e w) =
      padR e (tOp (d.q x) (sigOp (d.y' x) (d.ξ' x)) w) :=
    d.intw_t_expand e x w
  have hTr (w : ν → D) : T (extraR e w) = extraR e w :=
    (d.intw_t_expand_extra e x w).trans (by rw [one_apply_eq_self])
  change ypair (expandXi e (d.ξ' x) ((expandEquiv e τ).symm i))
    (T (expandY e (d.y' x) ((expandEquiv e τ).symm k))) =
      fromBlocks (d.outMatAt x) 0 0 1 i k
  rcases i with i | i <;> rcases k with k | k
  · simp only [expandY, expandXi, Equiv.apply_symm_apply, Sum.elim_inl, fromBlocks_apply₁₁]
    rw [hTl, ypair_pad]
    rfl
  · simp only [expandY, expandXi, Equiv.apply_symm_apply, Sum.elim_inl,
      Sum.elim_inr, fromBlocks_apply₁₂]
    rw [hTr, ypair_pad_extra]
    rfl
  · simp only [expandY, expandXi, Equiv.apply_symm_apply, Sum.elim_inl,
      Sum.elim_inr, fromBlocks_apply₂₁]
    rw [hTl, ypair_extra_pad]
    rfl
  · simp only [expandY, expandXi, Equiv.apply_symm_apply, Sum.elim_inr, fromBlocks_apply₂₂]
    rw [hTr, ypair_extra]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]

end Stabilize

theorem IndexData.cls_expand
    {π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1)))}
    {ν κ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] (d : IndexData π σ τ) (e : κ ≃ σ ⊕ ν) :
    (d.expand e).cls = d.cls := by
  let X' := axis ℂ j (a+1) → unitInterval
  let D := BanachUnitization ℂ B
  let u : C(X', Idempotent D ν) := ContinuousMap.const _ ⟨1, by simp⟩
  let r : C(X', Idempotent D (σ ⊕ τ)) := ContinuousMap.const _ (blockOne σ τ)
  let r' : C(X', Idempotent D (κ ⊕ τ)) := ContinuousMap.const _ (blockOne κ τ)
  have h0 : (0 : X') ∈ Cube.boundary (axis ℂ j (a+1)) :=
    ⟨Sum.inr (Sum.inr ()), Or.inl rfl⟩
  have href : reindexFamily (expandEquiv e τ) r' = blockFamily r u := by
    have hbOut : (d.expand e).out 0 = r' 0 := (d.expand e).out_boundary h0
    have hb : d.out 0 = r 0 := d.out_boundary h0
    have hout := congrArg (fun f : C(X', Idempotent D ((σ ⊕ τ) ⊕ ν)) => f 0)
      (d.out_expand e)
    change reindexIdempotent (expandEquiv e τ) ((d.expand e).out 0) =
      blockIdempotent (d.out 0) (u 0) at hout
    rw [hbOut, hb] at hout
    exact ContinuousMap.ext fun x => show reindexIdempotent (expandEquiv e τ) (r' x) =
      blockIdempotent (r x) (u x) from hout
  have he : ∀ x ∈ Cube.boundary (axis ℂ j (a+1)), blockFamily d.out u x = blockFamily r u x := by
    intro x hx
    change blockIdempotent (d.out x) (u x) = blockIdempotent (r x) (u x)
    rw [d.out_boundary hx]; rfl
  have h := classAt_pairDifferenceCube_reindex a (expandEquiv e τ)
    (p := (d.expand e).out) (q := r') (fun x hx => (d.expand e).out_boundary hx)
    (fun x hx => congrArg (reindexIdempotent (expandEquiv e τ)) ((d.expand e).out_boundary hx))
  simp only [d.out_expand e, href] at h
  exact h.symm.trans (classAt_pairDifferenceCube_block a u (fun x hx => d.out_boundary hx) he)


end Bost.Lafforgue
