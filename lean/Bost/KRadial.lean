import Bost.KLemmas

/-!
# Compact representatives and perturbations of labelled pairs

Capping the parameter by a closed ball is usually not a proper map. We pull back
the two idempotents together and check agreement outside the ball directly.
-/

open scoped Matrix.Norms.Operator unitInterval
noncomputable section
namespace Bost

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X]
    {ι : Type*} [Fintype ι]

namespace Fam
section Pull

variable {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]

/-- Pull back a pair along a continuous map that respects its compact support. -/
def pull (c : Fam 𝕜 G X V ι) (f : W → V) (hf : Continuous f)
    (h : ∃ K : Set W, IsCompact K ∧ ∀ z, z ∉ K → c.p (f z) = c.q (f z)) :
    Fam 𝕜 G X W ι where
  p := c.p ∘ f
  q := c.q ∘ f
  lab i := c.lab i ∘ f
  cont_p := c.cont_p.comp hf
  cont_q := c.cont_q.comp hf
  cont_lab i := (c.cont_lab i).comp hf
  idem_p _ := c.idem_p _
  idem_q _ := c.idem_q _
  ctrl_p _ := c.ctrl_p _
  ctrl_q _ := c.ctrl_q _
  agree := h

/-- Move the labels of a cycle without changing the matrices. -/
theorem cls_eq_of_lab {c d : Fam 𝕜 G X V ι} (hp : c.p = d.p) (hq : c.q = d.q)
    (l : ι → V × I → X) (hl : ∀ i, Continuous (l i))
    (h0 : ∀ i v, l i (v, 0) = c.lab i v) (h1 : ∀ i v, l i (v, 1) = d.lab i v)
    (hP : ∀ z, Ctrl (fun i => l i z) (c.p z.1))
    (hQ : ∀ z, Ctrl (fun i => l i z) (c.q z.1)) : c.cls = d.cls := by
  let H : Fam 𝕜 G X (V × I) ι :=
    { c.comap Prod.fst isProperMap_fst_of_compactSpace with
      lab := l, cont_lab := hl, ctrl_p := hP, ctrl_q := hQ }
  exact cls_eq_of_htpy H (Fam.ext rfl rfl (funext fun i => funext (h0 i)))
    (Fam.ext hp hq (funext fun i => funext (h1 i)))

/-- Correct a pair of almost idempotents by the convergent power series. -/
def ofAlmost [DecidableEq ι] (p q : V → Matrix ι ι (Ell1 G 𝕜)) (l : ι → V → X)
    (hp : Continuous p) (hq : Continuous q) (hl : ∀ i, Continuous (l i))
    (ip : ∀ z, 4 * ‖p z - p z * p z‖ < 1) (iq : ∀ z, 4 * ‖q z - q z * q z‖ < 1)
    (cp : ∀ z, Ctrl (fun i => l i z) (p z)) (cq : ∀ z, Ctrl (fun i => l i z) (q z))
    (h : ∃ K : Set V, IsCompact K ∧ ∀ z, z ∉ K → p z = q z) : Fam 𝕜 G X V ι where
  p z := idemFix (p z)
  q z := idemFix (q z)
  lab := l
  cont_p := continuous_idemFix_matrix hp ip
  cont_q := continuous_idemFix_matrix hq iq
  cont_lab := hl
  idem_p z := idemFix_mul_self (ip z)
  idem_q z := idemFix_mul_self (iq z)
  ctrl_p z := (cp z).idemFix
  ctrl_q z := (cq z).idemFix
  agree := by
    obtain ⟨K, hK, he⟩ := h
    exact ⟨K, hK, fun z hz => congrArg idemFix (he z hz)⟩

theorem cls_eq_of_near [DecidableEq ι] {c d : Fam 𝕜 G X V ι} (hl : c.lab = d.lab)
    (hp : ∀ z, 4 * (‖d.p z - c.p z‖ * (1 + 2 * ‖c.p z‖ + ‖d.p z - c.p z‖)) < 1)
    (hq : ∀ z, 4 * (‖d.q z - c.q z‖ * (1 + 2 * ‖c.q z‖ + ‖d.q z - c.q z‖)) < 1) :
    c.cls = d.cls := by
  let p := fun z : V × I => c.p z.1 + (z.2 : ℝ) • (d.p z.1 - c.p z.1)
  let q := fun z : V × I => c.q z.1 + (z.2 : ℝ) • (d.q z.1 - c.q z.1)
  have pc : Continuous p := (c.cont_p.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul
      ((d.cont_p.comp continuous_fst).sub (c.cont_p.comp continuous_fst)))
  have qc : Continuous q := (c.cont_q.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul
      ((d.cont_q.comp continuous_fst).sub (c.cont_q.comp continuous_fst)))
  have ip : ∀ z, 4 * ‖p z - p z * p z‖ < 1 := fun z =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (norm_segment_le (p' := d.p z.1) (c.idem_p z.1) z.2.2.1 z.2.2.2) (by norm_num)) (hp _)
  have iq : ∀ z, 4 * ‖q z - q z * q z‖ < 1 := fun z =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (norm_segment_le (p' := d.q z.1) (c.idem_q z.1) z.2.2.1 z.2.2.2) (by norm_num)) (hq _)
  have cp : ∀ z, Ctrl (fun i => c.lab i z.1) (p z) := by
    intro z
    exact (c.ctrl_p _).add (Ctrl.smul _ ((show Ctrl (fun i => c.lab i z.1) (d.p z.1) by
      rw [hl]; exact d.ctrl_p _).sub (c.ctrl_p _)))
  have cq : ∀ z, Ctrl (fun i => c.lab i z.1) (q z) := by
    intro z
    exact (c.ctrl_q _).add (Ctrl.smul _ ((show Ctrl (fun i => c.lab i z.1) (d.q z.1) by
      rw [hl]; exact d.ctrl_q _).sub (c.ctrl_q _)))
  obtain ⟨K,hK,ec⟩ := c.agree
  obtain ⟨K',hK',ed⟩ := d.agree
  have ag : ∃ S : Set (V × I), IsCompact S ∧ ∀ z, z ∉ S → p z = q z := by
    refine ⟨(K ∪ K') ×ˢ Set.univ, (hK.union hK').prod isCompact_univ, fun z hz => ?_⟩
    dsimp [p,q]
    rw [ec _ (fun h => hz ⟨.inl h,trivial⟩), ed _ (fun h => hz ⟨.inr h,trivial⟩)]
  let H := ofAlmost p q (fun i z => c.lab i z.1) pc qc
    (fun i => (c.cont_lab i).comp continuous_fst) ip iq cp cq ag
  refine cls_eq_of_htpy H (Fam.ext ?_ ?_ rfl) (Fam.ext ?_ ?_ hl)
  · funext z; change idemFix (c.p z + (0 : ℝ) • _) = _
    rw [zero_smul, add_zero, idemFix_of_idem (c.idem_p _)]
  · funext z; change idemFix (c.q z + (0 : ℝ) • _) = _
    rw [zero_smul, add_zero, idemFix_of_idem (c.idem_q _)]
  · funext z; change idemFix (c.p z + (1 : ℝ) • (d.p z - c.p z)) = _
    rw [one_smul, add_sub_cancel, idemFix_of_idem (d.idem_p _)]
  · funext z; change idemFix (c.q z + (1 : ℝ) • (d.q z - c.q z)) = _
    rw [one_smul, add_sub_cancel, idemFix_of_idem (d.idem_q _)]

end Pull
end Fam

section Radial
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Radial capping at radius `R`. -/
def ret (R : ℝ) (v : V) : V := (R / max R ‖v‖) • v

theorem continuous_ret {R : ℝ} (hR : 0 < R) : Continuous (ret R : V → V) :=
  (continuous_const.div (continuous_const.max continuous_id.norm)
    (fun _ => (lt_of_lt_of_le hR (le_max_left _ _)).ne')).smul continuous_id

theorem ret_eq {R : ℝ} (hR : 0 < R) {v : V} (h : ‖v‖ ≤ R) : ret R v = v := by
  rw [ret, max_eq_left h, div_self hR.ne', one_smul]

theorem norm_ret_eq {R : ℝ} (hR : 0 < R) {v : V} (h : R ≤ ‖v‖) : ‖ret R v‖ = R := by
  rw [ret, norm_smul, Real.norm_of_nonneg (by positivity), max_eq_right h,
    div_mul_cancel₀ _ (hR.trans_le h).ne']

theorem ret_mem {R : ℝ} (hR : 0 < R) (v : V) : ret R v ∈ Metric.closedBall (0 : V) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases le_total ‖v‖ R with h | h
  · rwa [ret_eq hR h]
  · exact (norm_ret_eq hR h).le

def retHtpy (R : ℝ) (z : V × I) : V :=
  ((1 - (z.2 : ℝ)) + (z.2 : ℝ) * (R / max R ‖z.1‖)) • z.1

theorem continuous_retHtpy {R : ℝ} (hR : 0 < R) : Continuous (retHtpy R : V × I → V) := by
  have hd : ∀ v : V, max R ‖v‖ ≠ 0 := fun v => (hR.trans_le (le_max_left _ _)).ne'
  unfold retHtpy
  fun_prop (disch := intro x; exact hd _)

@[simp] theorem retHtpy_zero (R : ℝ) (v : V) : retHtpy R (v, 0) = v := by
  change ((1 - (0 : ℝ)) + 0 * (R / max R ‖v‖)) • v = v
  simp

@[simp] theorem retHtpy_one (R : ℝ) (v : V) : retHtpy R (v, 1) = ret R v := by
  change ((1 - (1 : ℝ)) + 1 * (R / max R ‖v‖)) • v = ret R v
  simp [ret]

theorem norm_retHtpy_ge {R : ℝ} (hR : 0 < R) {v : V} (hv : R ≤ ‖v‖) (s : I) :
    R ≤ ‖retHtpy R (v, s)‖ := by
  simp only [retHtpy, norm_smul, max_eq_right hv]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg v))
  rw [add_mul, mul_assoc (s : ℝ), div_mul_cancel₀ _ (hR.trans_le hv).ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr hv)]

variable [ProperSpace V]
namespace Fam

omit [BottData 𝕜] [NormedSpace ℝ V] [ProperSpace V] in
/-- The two idempotents agree from a sufficiently large radius onwards. -/
theorem exists_radius (c : Fam 𝕜 G X V ι) : ∃ R : ℝ, 0 < R ∧ ∀ v, R ≤ ‖v‖ → c.p v = c.q v := by
  obtain ⟨K,hK,e⟩ := c.agree
  obtain ⟨R,hR,h⟩ := hK.isBounded.subset_ball_lt 0 (0 : V)
  refine ⟨R,hR,fun v hv => e v fun hvK => ?_⟩
  exact (not_lt.mpr hv) (by simpa using h hvK)

omit [BottData 𝕜] [NormedSpace ℝ V] [ProperSpace V] in
theorem exists_radius_cyl (c : Fam 𝕜 G X (V × I) ι) :
    ∃ R : ℝ, 0 < R ∧ ∀ v s, R ≤ ‖v‖ → c.p (v, s) = c.q (v, s) := by
  obtain ⟨K,hK,e⟩ := c.agree
  obtain ⟨R,hR,h⟩ := (hK.image continuous_fst).isBounded.subset_ball_lt 0 (0 : V)
  refine ⟨R,hR,fun v s hv => e _ fun hvK => ?_⟩
  exact (not_lt.mpr hv) (by simpa using h (Set.mem_image_of_mem Prod.fst hvK))

def cap (c : Fam 𝕜 G X V ι) {R : ℝ} (hR : 0 < R) (h : ∀ v, R ≤ ‖v‖ → c.p v = c.q v) :
    Fam 𝕜 G X V ι := c.pull (ret R) (continuous_ret hR) (by
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, fun z hz => h _ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact (norm_ret_eq hR hz.le).ge)

theorem cls_ret (c : Fam 𝕜 G X V ι) {R : ℝ} (hR : 0 < R) (h : ∀ v, R ≤ ‖v‖ → c.p v = c.q v) :
    (c.cap hR h).cls = c.cls := by
  let H := c.pull (retHtpy R) (continuous_retHtpy hR) (by
    refine ⟨Metric.closedBall 0 R ×ˢ Set.univ, (isCompact_closedBall _ _).prod isCompact_univ,
      fun z hz => h _ (norm_retHtpy_ge hR ?_ z.2)⟩
    by_contra! hn
    exact hz ⟨by simpa using hn.le,trivial⟩)
  have h0 : H.at' 0 = c := by
    apply Fam.ext <;> simp [H, pull, at', comap, Function.comp_def]
  have h1 : H.at' 1 = c.cap hR h := by
    apply Fam.ext <;> simp [H, pull, at', comap, cap, Function.comp_def]
  exact (cls_eq_of_htpy H h0 h1).symm

def capCyl (c : Fam 𝕜 G X (V × I) ι) {R : ℝ} (hR : 0 < R)
    (h : ∀ v s, R ≤ ‖v‖ → c.p (v,s) = c.q (v,s)) :
    Fam 𝕜 G X (V × I) ι := c.pull (Prod.map (ret R) id)
      ((continuous_ret hR).prodMap continuous_id) (by
  refine ⟨Metric.closedBall 0 R ×ˢ Set.univ, (isCompact_closedBall _ _).prod isCompact_univ,
    fun z hz => h _ z.2 (norm_ret_eq hR ?_).ge⟩
  by_contra! hn
  exact hz ⟨by simpa using hn.le,trivial⟩)

end Fam
end Radial
end Bost
