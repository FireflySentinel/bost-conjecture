import Bost.MatTrans

/-!
# Uniform majorants for corrected finite sums

We use scalar convolution to dominate the correction series. It is enough
to dominate the defect on a neighborhood of each member of the family.
A finite subcover gives a single majorant, still with exponential decay.
-/

noncomputable section
open Filter Topology
open scoped ENNReal

namespace Bost
variable {H : Type*} [Group H] {R : Type*} [NormedRing R] [CompleteSpace R]

def WordLen.expo (L : WordLen H) (a : ℝ) (g : H) := Real.exp (a * L.len g)

theorem WordLen.expo_weight (L : WordLen H) {a : ℝ} (ha : 0 ≤ a) :
    Ell1.IsWeight (L.expo a) where
  one_le g := Real.one_le_exp (by positivity)
  mul_le g h := by
    unfold expo
    rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast L.len_mul g h) ha

/-- Pointwise domination, including a weight. -/
def Dom (w : H → ℝ) (p : Ell1 H R) (b : Ell1 H ℝ) := ∀ g, w g * ‖p g‖ ≤ b g

namespace Dom
variable {w : H → ℝ} {p q : Ell1 H R} {b c : Ell1 H ℝ}

theorem norm_le (hw : Ell1.IsWeight w) (h : Dom w p b) : ‖p‖ ≤ ‖b‖ := by
  rw [Ell1.norm_eq_tsum,Ell1.norm_eq_tsum]
  refine p.summable_norm.tsum_le_tsum (fun g => ?_) b.summable_norm
  exact (le_mul_of_one_le_left (norm_nonneg _) (hw.one_le g)).trans
    ((h g).trans (le_abs_self _))

theorem add (hw : Ell1.IsWeight w) (hp : Dom w p b) (hq : Dom w q c) :
    Dom w (p + q) (b + c) := by
  intro g
  rw [Ell1.add_apply,Ell1.add_apply]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw.nonneg g)).trans
    ((mul_add _ _ _).trans_le (add_le_add (hp g) (hq g)))

theorem sub (hw : Ell1.IsWeight w) (hp : Dom w p b) (hq : Dom w q c) :
    Dom w (p - q) (b + c) := by
  intro g
  rw [Ell1.sub_apply,Ell1.add_apply]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw.nonneg g)).trans
    ((mul_add _ _ _).trans_le (add_le_add (hp g) (hq g)))

omit [CompleteSpace R] in
theorem mul (hw : Ell1.IsWeight w) (hp : Dom w p b) (hq : Dom w q c) :
    Dom w (p * q) (b * c) := by
  intro g
  rw [Ell1.mul_apply,Ell1.mul_apply]
  refine (mul_le_mul_of_nonneg_left (Ell1.norm_conv_le p q g) (hw.nonneg g)).trans ?_
  rw [← tsum_mul_left]
  refine ((Ell1.summable_norm_conv p q g).mul_left _).tsum_le_tsum
    (fun x => ?_) (Ell1.summable_mul_conv b c g)
  have h : w g ≤ w x * w (x⁻¹ * g) := by simpa using hw.mul_le x (x⁻¹ * g)
  have h' := mul_nonneg (hw.nonneg x) (norm_nonneg (p x))
  calc
    _ ≤ (w x * w (x⁻¹ * g)) * (‖p x‖ * ‖q (x⁻¹ * g)‖) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (w x * ‖p x‖) * (w (x⁻¹ * g) * ‖q (x⁻¹ * g)‖) := by ring
    _ ≤ _ := mul_le_mul (hp x) (hq _) (mul_nonneg (hw.nonneg _) (norm_nonneg _)) (h'.trans (hp x))

theorem pow_succ (hw : Ell1.IsWeight w) (hp : Dom w p b) (n : ℕ) :
    Dom w (p ^ (n+1)) (b ^ (n+1)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [_root_.pow_succ p, _root_.pow_succ b]
    exact ih.mul hw hp

theorem series (hw : Ell1.IsWeight w) (hp : Dom w p b) (hb : 4 * ‖b‖ < 1) :
    Dom w (hT p) (hT b) := by
  intro g
  have sp := summable_norm_tc (show 4 * ‖p‖ < 1 by linarith [hp.norm_le hw])
  have sb := summable_norm_tc hb
  have spg : Summable fun n => ‖(tc n • p ^ n : Ell1 H R) g‖ :=
    sp.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => Ell1.norm_apply_le _ _)
  have sg := (sb.of_norm.map (Ell1.evalHom H ℝ g) (Ell1.continuous_evalHom g))
  change w g * ‖Ell1.evalHom H R g (∑' n, tc n • p ^ n)‖ ≤
    Ell1.evalHom H ℝ g (∑' n, tc n • b ^ n)
  rw [sp.of_norm.map_tsum _ (Ell1.continuous_evalHom _),
      sb.of_norm.map_tsum _ (Ell1.continuous_evalHom _)]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm spg) (hw.nonneg _)).trans ?_
  rw [← tsum_mul_left]
  refine (spg.mul_left _).tsum_le_tsum (fun n => ?_) sg
  change w g * ‖Ell1.evalHom H R g (tc n • p ^ n)‖ ≤ Ell1.evalHom H ℝ g (tc n • b ^ n)
  rw [map_nsmul,map_nsmul, nsmul_eq_mul (tc n) (Ell1.evalHom H ℝ g (b ^ n))]
  cases n with
  | zero => simp
  | succ n =>
    have hn : ‖tc (n + 1) • (p ^ (n + 1)) g‖ ≤ (tc (n + 1) : ℝ) * ‖(p ^ (n + 1)) g‖ :=
      norm_nsmul_le
    refine (mul_le_mul_of_nonneg_left hn (hw.nonneg g)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp.pow_succ hw n g) (by positivity)

/-- Domination of the corrected matrix by a nonnegative scalar series. -/
theorem fix (hw : Ell1.IsWeight w) (hp : Dom w p b) (hd : Dom w (p - p * p) c)
    (hc : 4 * ‖c‖ < 1) :
    Dom w (idemFix p) (b + (b * hT c + b * hT c + hT c)) := by
  rw [idemFix_eq]
  have h := hd.series hw hc
  have m := hp.mul hw h
  exact hp.add hw ((m.add hw m).sub hw h)

end Dom
end Bost

namespace Bost

variable {H : Type*} [Group H] {R : Type*} [NormedRing R] [CompleteSpace R]

namespace Dom

private theorem small_expo (L : WordLen H) (D : Finset H) :
    ∃ a : ℝ, 0 < a ∧ ∀ g ∈ D, L.expo a g ≤ 2 := by
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ g ∈ D, L.expo a g ≤ 2 := by
    rw [eventually_all_finset]
    intro g _
    have hc : Continuous fun a => L.expo a g := by unfold WordLen.expo; fun_prop
    exact ((hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by norm_num [WordLen.expo] : L.expo 0 g < 2))).mono fun _ ha => ha.le
  exact (Eventually.and (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin) h).exists

open Classical in
private def box (D : Finset H) (δ : ℝ) (p : Ell1 H R) : Ell1 H ℝ :=
  ∑ g ∈ D, Ell1.single g (2 * ‖p g‖ + 2 * δ)

private theorem box_norm (D : Finset H) {δ : ℝ} (hδ : 0 < δ) (p : Ell1 H R) :
    ‖box D δ p‖ ≤ 2 * ‖p‖ + D.card * (2 * δ) := by
  classical
  calc
    _ ≤ ∑ g ∈ D, ‖Ell1.single g (2 * ‖p g‖ + 2 * δ)‖ := norm_sum_le _ _
    _ = 2 * (∑ g ∈ D, ‖p g‖) + D.card * (2 * δ) := by
      simp only [Ell1.norm_single, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖p _‖ + 2 * δ),
        Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr; exact p.sum_norm_le _

private theorem box_dom (D : Finset H) {w : H → ℝ} (hw : ∀ g ∈ D, w g ≤ 2)
    {δ : ℝ} {p q : Ell1 H R} (hclose : ‖q - p‖ < δ) (hs : ∀ g ∉ D, q g = 0) :
    Dom w q (box D δ p) := by
  classical
  intro g
  rw [box, Ell1.coe_sum]
  by_cases hg : g ∈ D
  · rw [Finset.sum_eq_single_of_mem g hg (fun i _ hi => Ell1.single_apply_of_ne hi.symm _),
      Ell1.single_apply_self]
    have h₁ := Ell1.norm_apply_le (q - p) g
    rw [Ell1.sub_apply] at h₁
    have h₂ := norm_le_norm_sub_add (q g) (p g)
    linarith [mul_le_mul_of_nonneg_right (hw g hg) (norm_nonneg (q g))]
  · rw [hs g hg,norm_zero,mul_zero,Finset.sum_eq_zero]
    intro i hi
    exact Ell1.single_apply_of_ne (show g ≠ i from fun he => hg (he.symm ▸ hi)) _

/-- One scalar majorant for the corrections of a compact family with finite support. -/
theorem compact (L : WordLen H) {P : Set (Ell1 H R)} (hP : IsCompact P)
    (D : Finset H) (hs : ∀ p ∈ P, ∀ g ∉ D, p g = 0 ∧ (p - p*p) g = 0)
    (hd : ∀ p ∈ P, ‖p - p*p‖ < 1 / 16) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : Ell1 H ℝ, ∀ p ∈ P, Dom (L.expo a) (idemFix p) b := by
  obtain ⟨a,ha,hw⟩ := small_expo L D
  have ha' := L.expo_weight ha.le
  let δ : ℝ := 1 / (32 * (D.card + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  let d := fun p : Ell1 H R => p - p * p
  let u := fun x : Ell1 H R => box D δ x
  let v := fun x : Ell1 H R => box D δ (d x)
  let B := fun x => u x + (u x * hT (v x) + u x * hT (v x) + hT (v x))
  have hdc : Continuous d := continuous_id.sub (continuous_id.mul continuous_id)
  obtain ⟨t,ht,hcov⟩ := hP.elim_nhds_subcover
    (fun x => {p | ‖p - x‖ < δ ∧ ‖d p - d x‖ < δ}) (by
      intro x _
      exact inter_mem ((isOpen_lt (continuous_id.sub continuous_const).norm
        continuous_const).mem_nhds (by simpa using hδ))
        ((isOpen_lt (hdc.sub continuous_const).norm continuous_const).mem_nhds (by simpa [d] using hδ)))
  have hsm (x) (hx : x ∈ t) : 4 * ‖v x‖ < 1 := by
    have h := box_norm D hδ (d x)
    have h' : D.card * (2 * δ) ≤ 1 / 16 := by
      unfold δ; field_simp; linarith
    change 4 * ‖box D δ (d x)‖ < 1
    have h'' : ‖d x‖ < 1 / 16 := hd x (ht x hx)
    linarith
  let absB (x : Ell1 H R) : Ell1 H ℝ := Ell1.mk (fun g => ‖B x g‖)
    (by simpa using (B x).summable_norm)
  refine ⟨a,ha,∑ x ∈ t, absB x, fun p hp g => ?_⟩
  obtain ⟨x,hx,hpx⟩ := Set.mem_iUnion₂.mp (hcov hp)
  have hu : Dom (L.expo a) p (u x) := box_dom D hw hpx.1 (fun k hk => (hs p hp k hk).1)
  have hv : Dom (L.expo a) (d p) (v x) := box_dom D hw hpx.2 (fun k hk => (hs p hp k hk).2)
  have hb : L.expo a g * ‖idemFix p g‖ ≤ B x g := hu.fix ha' hv (hsm x hx) g
  rw [Ell1.coe_sum]
  exact (hb.trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => absB i g) (fun _ _ => norm_nonneg _) hx)

end Dom
end Bost

namespace Bost
variable {H : Type*} [Group H] {R : Type*} [NormedRing R] [CompleteSpace R]

theorem WordLen.weight_half_le (L : WordLen H) {a : ℝ} (ha : 0 < a) (g : H) :
    L.weight (a / 2) g ≤ (1 + 4 / a)^2 * L.expo a g := by
  have h₁ : (1 + L.len g : ℝ) ≤ (1 + 4/a) * Real.exp (a/4 * L.len g) := by
    have he := Real.add_one_le_exp (a/4 * L.len g)
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + 4/a))
    field_simp
    nlinarith [mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α := ℝ) (L.len g))]
  unfold weight expo
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
    (Real.exp_pos _).le)
  rw [mul_pow, mul_left_comm, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  ring_nf
  exact le_rfl

theorem Dom.compact_weight (L : WordLen H) {P : Set (Ell1 H R)} (hP : IsCompact P)
    (D : Finset H) (hs : ∀ p ∈ P, ∀ g ∉ D, p g = 0 ∧ (p - p*p) g = 0)
    (hd : ∀ p ∈ P, ‖p - p*p‖ < 1 / 16) :
    ∃ a M : ℝ, 0 < a ∧ ∃ A : H → ℝ≥0∞,
      (∑' g, A g * ENNReal.ofReal (L.weight a g)) ≤ ENNReal.ofReal M ∧
      ∀ p ∈ P, ∀ g, ‖idemFix p g‖ₑ ≤ A g := by
  obtain ⟨a,ha,b,hb⟩ := compact L hP D hs hd
  let C := (1 + 4/a)^2
  let A (g : H) := ENNReal.ofReal (‖b g‖ / L.expo a g)
  have hpos (g) : 0 < L.expo a g := Real.exp_pos _
  refine ⟨a/2, C * ‖b‖, by positivity, A, ?_, ?_⟩
  · rw [Ell1.norm_eq_tsum,← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (sq_nonneg _) (norm_nonneg _))
        (b.summable_norm.mul_left _)]
    apply ENNReal.tsum_le_tsum
    intro g
    unfold A
    rw [← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) (hpos g).le)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans (mul_le_mul_of_nonneg_left (L.weight_half_le ha g)
      (div_nonneg (norm_nonneg _) (hpos g).le))
    have := hpos g
    exact le_of_eq (by field_simp)
  · intro p hp g
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (hpos g), mul_comm]
    exact (hb p hp g).trans (le_abs_self _)
end Bost
