module

public import Bost.LocallyCompact.CosetReducedWindow
public import Bost.LocallyCompact.CosetCylinderSeparation

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Bost.LocallyCompact.Timeline

variable {X : Type*} [DecidableEq X]

def pathCylinder (φ : ℝ → ℝ) (v : X) (p : Timeline X) : ℝ :=
  ∫ s, φ s * (if p.sample s = v then 1 else 0)

omit [DecidableEq X] in
private theorem sample_eventually_right (p : Timeline X) (s : ℝ) :
    ∀ᶠ t in 𝓝[>] s, p.sample t = p.sample s := by
  obtain ⟨x,cs⟩ := p
  induction cs generalizing x with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons c cs ih =>
    have h : ∀ᶠ t in 𝓝[>] s, (c.1 ≤ t) ↔ (c.1 ≤ s) := by
      by_cases hc : c.1 ≤ s
      · filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
        exact iff_of_true (hc.trans ht.le) hc
      · filter_upwards [(gt_mem_nhds (lt_of_not_ge hc)).filter_mono nhdsWithin_le_nhds] with t ht
        exact iff_of_false (not_le.mpr ht) hc
    filter_upwards [h,ih x,ih c.2] with t ht h₁ h₂
    simp only [sample,List.foldl_cons] at h₁ h₂ ⊢
    by_cases hc : c.1 ≤ s
    · rw [ite_eq_left (ht.mpr hc),ite_eq_left hc]
      exact h₂
    · rw [ite_eq_right (fun h => hc (ht.mp h)),ite_eq_right hc]
      exact h₁

theorem sample_eq_of_pathCylinder_eq (p q : Timeline X) {a b : ℝ}
    (h : ∀ v (u r : ℚ), tsupport (rationalCylinderBump u r) ⊆ Ioo a b →
      pathCylinder (rationalCylinderBump u r) v p = pathCylinder (rationalCylinderBump u r) v q)
    {s : ℝ} (hs : s ∈ Ioo a b) : p.sample s = q.sample s := by
  by_contra hn
  have he : ∀ᶠ t in 𝓝[>] s, t ∈ Ioo a b ∧ p.sample t = p.sample s ∧ q.sample t = q.sample s := by
    have hwindow : ∀ᶠ t in 𝓝[>] s, t ∈ Ioo a b :=
      (show ∀ᶠ t in 𝓝 s, t ∈ Ioo a b from isOpen_Ioo.mem_nhds hs).filter_mono nhdsWithin_le_nhds
    filter_upwards [hwindow,
      sample_eventually_right p s,sample_eventually_right q s] with t ht hp hq
    exact ⟨ht,hp,hq⟩
  obtain ⟨U,hsU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hsU
  let W := Metric.ball s ε ∩ Ioi s
  have hW : W.Nonempty := by
    refine ⟨s+ε/2,?_,by change s < s+ε/2; linarith⟩
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
    linarith
  have hsub' (t : ℝ) (ht : t ∈ W) : t ∈ Ioo a b ∧ p.sample t = p.sample s ∧ q.sample t = q.sample s :=
    hsub ⟨hεU ht.1,ht.2⟩
  obtain ⟨u,r,hr,hr₀⟩ := exists_rationalCylinderBump_support (Metric.isOpen_ball.inter isOpen_Ioi) hW
  let φ := rationalCylinderBump u r
  have hp : pathCylinder φ (p.sample s) p = ∫ t, φ t := by
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ Function.support φ
    · simp [(hsub' t (hr (subset_tsupport _ ht))).2.1]
    · simp [Function.notMem_support.mp ht]
  have hq : pathCylinder φ (p.sample s) q = 0 := by
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ Function.support φ
    · simp [(hsub' t (hr (subset_tsupport _ ht))).2.2,Ne.symm hn]
    · simp [Function.notMem_support.mp ht]
  have hh := h (p.sample s) u r (fun t ht => (hsub' t (hr ht)).1)
  exact hr₀.ne' (hp.symm.trans (hh.trans hq))

omit [DecidableEq X] in
private theorem sample_const_before (x : X) (cs : List (ℝ × X)) {t : ℝ}
    (h : ∀ c ∈ cs, t < c.1) : (⟨x,cs⟩ : Timeline X).sample t = x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [sample,List.foldl_cons,ite_eq_right (h _ List.mem_cons_self).not_ge]
    exact ih x (fun d hd => h d (List.mem_cons_of_mem _ hd))

omit [DecidableEq X] in
private theorem sample_cons_first (x : X) (c : ℝ × X) (cs : List (ℝ × X))
    (hcs : ∀ d ∈ cs, c.1 < d.1) : (⟨x,c::cs⟩ : Timeline X).sample c.1 = c.2 := by
  simp only [sample,List.foldl_cons,le_rfl,ite_true]
  exact sample_const_before c.2 cs hcs

private def firstTime (b : ℝ) : List (ℝ × X) → ℝ
  | [] => b
  | c::_ => c.1

omit [DecidableEq X] in
private theorem lt_firstTime {a b : ℝ} (cs : List (ℝ × X)) (hab : a < b)
    (hi : ∀ c ∈ cs, c.1 ∈ Ioo a b) : a < firstTime b cs := by
  cases cs with
  | nil => exact hab
  | cons c cs => exact (hi c List.mem_cons_self).1

omit [DecidableEq X] in
private theorem sample_const_before_first {b t : ℝ} (x : X) (cs : List (ℝ × X))
    (hs : cs.Pairwise fun c d => c.1 < d.1) (ht : t < firstTime b cs) : (⟨x,cs⟩ : Timeline X).sample t = x := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    apply sample_const_before
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact ht
    · exact ht.trans ((List.pairwise_cons.mp hs).1 _ hd)

omit [DecidableEq X] in
theorem eq_of_reduced_samples {a b : ℝ} (hab : a < b) (p q : Timeline X)
    (hp : p.cuts.Pairwise fun c d => c.1 < d.1) (hq : q.cuts.Pairwise fun c d => c.1 < d.1)
    (hpi : ∀ c ∈ p.cuts, c.1 ∈ Ioo a b) (hqi : ∀ c ∈ q.cuts, c.1 ∈ Ioo a b)
    (hpc : ChangesLabel p.initial p.cuts) (hqc : ChangesLabel q.initial q.cuts)
    (h : ∀ s ∈ Ioo a b, p.sample s = q.sample s) : p = q := by
  obtain ⟨x,cs⟩ := p
  obtain ⟨y,ds⟩ := q
  induction cs generalizing x y ds with
  | nil =>
    cases ds with
    | nil =>
      obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hab
      exact congrArg (fun v => (⟨v,[]⟩ : Timeline X)) (h s hs)
    | cons d ds =>
      have hdi := hqi d List.mem_cons_self
      obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hdi.1
      have hxy : x = y := (h s ⟨hs.1,hs.2.trans hdi.2⟩).trans
        (sample_const_before_first (b := b) y (d::ds) hq hs.2)
      have hd := h d.1 hdi
      rw [sample_cons_first y d ds (List.pairwise_cons.mp hq).1] at hd
      exact (hqc.1 (hxy.symm.trans hd)).elim
  | cons c cs ih =>
    have hci := hpi c List.mem_cons_self
    cases ds with
    | nil =>
      obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hci.1
      have hxy : x = y := (sample_const_before_first (b := b) x (c::cs) hp hs.2).symm.trans
        (h s ⟨hs.1,hs.2.trans hci.2⟩)
      have hc := h c.1 hci
      rw [sample_cons_first x c cs (List.pairwise_cons.mp hp).1] at hc
      exact (hpc.1 (hxy.trans hc.symm)).elim
    | cons d ds =>
      have hdi := hqi d List.mem_cons_self
      obtain ⟨s,hs⟩ := nonempty_Ioo.mpr (lt_min hci.1 hdi.1)
      have hs₁ : s < c.1 := hs.2.trans_le (min_le_left _ _)
      have hs₂ : s < d.1 := hs.2.trans_le (min_le_right _ _)
      have hxy : x = y := (sample_const_before_first (b := b) x (c::cs) hp hs₁).symm.trans
        ((h s ⟨hs.1,hs₁.trans hci.2⟩).trans (sample_const_before_first (b := b) y (d::ds) hq hs₂))
      have htime : c.1 = d.1 := by
        rcases lt_trichotomy c.1 d.1 with hlt|he|hgt
        · have hc := h c.1 hci
          rw [sample_cons_first x c cs (List.pairwise_cons.mp hp).1,
            sample_const_before_first (b := b) y (d::ds) hq hlt] at hc
          exact (hpc.1 (hxy.trans hc.symm)).elim
        · exact he
        · have hd := h d.1 hdi
          rw [sample_const_before_first (b := b) x (c::cs) hp hgt,
            sample_cons_first y d ds (List.pairwise_cons.mp hq).1] at hd
          exact (hqc.1 (hxy.symm.trans hd)).elim
      have hlabel : c.2 = d.2 := by
        have hc := h c.1 hci
        rw [sample_cons_first x c cs (List.pairwise_cons.mp hp).1,htime,
          sample_cons_first y d ds (List.pairwise_cons.mp hq).1] at hc
        exact hc
      have hcd := Prod.ext htime hlabel
      subst d
      have hcsd : (⟨c.2,cs⟩ : Timeline X) = ⟨c.2,ds⟩ := by
        apply ih (x := c.2) (y := c.2) (ds := ds)
        · exact (List.pairwise_cons.mp hp).2
        · exact fun i hi => hpi i (List.mem_cons_of_mem _ hi)
        · exact hpc.2
        · exact (List.pairwise_cons.mp hq).2
        · exact fun i hi => hqi i (List.mem_cons_of_mem _ hi)
        · exact hqc.2
        · intro t ht
          by_cases ht' : c.1 ≤ t
          · simpa only [sample,List.foldl_cons,ite_eq_left ht'] using h t ht
          · rw [sample_const_before c.2 cs (fun k hk => (lt_of_not_ge ht').trans ((List.pairwise_cons.mp hp).1 k hk)),
              sample_const_before c.2 ds (fun k hk => (lt_of_not_ge ht').trans ((List.pairwise_cons.mp hq).1 k hk))]
      exact congrArg₂ (fun x d => (⟨x,c::d⟩ : Timeline X)) hxy (congrArg Timeline.cuts hcsd)

theorem eq_of_reduced_pathCylinder_eq {a b : ℝ} (hab : a < b) (p q : Timeline X)
    (hp : p.cuts.Pairwise fun c d => c.1 < d.1) (hq : q.cuts.Pairwise fun c d => c.1 < d.1)
    (hpi : ∀ c ∈ p.cuts, c.1 ∈ Ioo a b) (hqi : ∀ c ∈ q.cuts, c.1 ∈ Ioo a b)
    (hpc : ChangesLabel p.initial p.cuts) (hqc : ChangesLabel q.initial q.cuts)
    (h : ∀ v (u r : ℚ), tsupport (rationalCylinderBump u r) ⊆ Ioo a b →
      pathCylinder (rationalCylinderBump u r) v p = pathCylinder (rationalCylinderBump u r) v q) : p = q :=
  eq_of_reduced_samples hab p q hp hq hpi hqi hpc hqc
    (fun _ hs => sample_eq_of_pathCylinder_eq p q h hs)

end Bost.LocallyCompact.Timeline
