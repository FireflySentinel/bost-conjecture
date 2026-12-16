import Bost.An.Conn.Scales

/-! # The terminal average and its centre field -/
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H} {f : Fix}
  {b : ℤ → H} {v : ℤ → ℝ}

theorem tame_mul_iff (g : H) : Tame (fun i => g * b i) ↔ Tame b := by
  simp only [Tame, ne_eq, mul_right_inj]

omit [Group H] in
theorem tame_shift_iff (m : ℤ) : Tame (fun i => b (i + m)) ↔ Tame b :=
  ⟨fun h => by simpa using h.shift (-m), fun h => h.shift m⟩

omit [Group H] in
theorem avg_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hb : Tame b) {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    {w : X → ℤ → ℝ} (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i)
    {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (y : H) :
    ContDiff ℝ ∞ fun x => avg E (w x) b (u x) y := by
  obtain ⟨i₀, n, hi⟩ := hb.exists_range
  have he (x : X) : avg E (w x) b (u x) y = Finsupp.single (bL b) (1 : ℝ) y -
      ∑ k ∈ Finset.range n, E (u x - w x (i₀ + k)) * jmp b (i₀ + k) y := by
    rw [avg_apply hb]
    congr 1
    exact finsum_eq_range (fun i => E (u x - w x i) * jmp b i y) i₀ n fun i h =>
      hi i fun he => h (by simp [jmp_eq_zero he])
  simp_rw [he]
  exact contDiff_const.sub (ContDiff.sum fun i _ => (hE.comp (hu.sub (hw _))).mul contDiff_const)

theorem qmax_continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℝ}
    (hr : 0 < r) (S : Finset H) (m : X → H →₀ ℝ) (hm : ∀ x, (m x).support ⊆ S)
    (hs : ∀ h, ContDiff ℝ ∞ fun x => m x h) : Continuous fun x => qmax L r (m x) := by
  classical
  obtain ⟨T, hT⟩ := score_LF (L := L) hr S
  obtain ⟨U, hU, hU'⟩ : ∃ U : Finset H, U.Nonempty ∧
      ∀ x y, ∃ z ∈ U, score L r (m x) z = score L r (m x) y := by
    by_cases ht : ∃ y, y ∉ T
    · obtain ⟨z, hz⟩ := ht
      refine ⟨insert z T, by simp, fun x y => ?_⟩
      by_cases hy : y ∈ T
      · exact ⟨y, by simp [hy], rfl⟩
      · exact ⟨z, by simp, (hT _ (hm x) _ hz).trans (hT _ (hm x) _ hy).symm⟩
    · push Not at ht
      exact ⟨T, ⟨1, ht 1⟩, fun x y => ⟨y, ht y, rfl⟩⟩
  have he (x : X) : qmax L r (m x) = U.sup' hU (score L r (m x)) := by
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun y _ => score_le_qmax hr _ _)
    obtain ⟨y, hy⟩ := exists_qmax (L := L) hr (m x)
    obtain ⟨z, hz, he⟩ := hU' x y
    rw [← hy, ← he]
    exact Finset.le_sup' (score L r (m x)) hz
  simp_rw [he]
  exact Continuous.finset_sup'_apply (f := fun y x => score L r (m x) y) hU
    fun y _ => ((Sm_score y).comp_map S m hm hs).continuous

omit [Group H] in
theorem avg_loc {b' : ℤ → H} {v' : ℤ → ℝ} {s u : ℝ} {j₀ j₁ : ℤ}
    (hb : Tame b) (hb' : Tame b') (hv : Monotone v) (hv' : Monotone v')
    (h₀ : v j₀ ≤ s - 7 / 8) (h₀' : v' j₀ ≤ s - 7 / 8)
    (h₁ : s - 1 / 8 ≤ v j₁) (h₁' : s - 1 / 8 ≤ v' j₁)
    (hw : ∀ i, j₀ < i → i < j₁ → v i = v' i)
    (hc : ∀ i, j₀ < i → i ≤ j₁ → b i = b' i)
    {E : ℝ → ℝ} (hE : Dist E (1 / 50)) (hu : s - 3 / 4 ≤ u) (hu' : u ≤ s - 1 / 4) :
    avg E v b u = avg E v' b' u := by
  have hj : j₀ < j₁ := lt_of_not_ge fun h => by linarith [hv h]
  rw [avg_window hb hj (fun i hi => hE.one _ (by linarith [hv hi]))
      (fun i hi => hE.zero _ (by linarith [hv hi])),
    avg_window hb' hj (fun i hi => hE.one _ (by linarith [hv' hi]))
      (fun i hi => hE.zero _ (by linarith [hv' hi])), hc _ (by omega) (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hl, hr⟩ := Finset.mem_Ioo.mp hi
  simp only [hw i hl hr, jmp, hc i hl hr.le, hc (i+1) (by omega) (by omega)]

namespace Par
variable (p : Par L f) (n : ℕ)

theorem tP_time (v : ℤ → ℝ) (b : ℤ → H) (s c : ℝ) :
    p.tP n (fun i => v i + c) b (s+c) = p.tP n v b s := by
  simp only [tP, show s + c - 1 / 2 = s - 1 / 2 + c by ring, avg_time]

theorem tP_left (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (g : H) :
    p.tP n v (fun i => g * b i) s = tr g (p.tP n v b s) := by
  by_cases hb : Tame b
  · simp only [tP, tame_mul_iff, hb, ite_true, avg_left hb]
  · simp only [tP, tame_mul_iff, hb, ite_false, ← trL_apply, map_zero]

theorem tP_shift (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (m : ℤ) :
    p.tP n (fun i => v (i+m)) (fun i => b (i+m)) s = p.tP n v b s := by
  by_cases hb : Tame b
  · simp only [tP, tame_shift_iff, hb, ite_true, avg_shift hb]
  · simp only [tP, tame_shift_iff, hb, ite_false]

theorem qq_left (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (g : H) :
    p.qq n v (fun i => g * b i) s = p.qq n v b s := by
  unfold qq qmax
  rw [tP_left, ← (Equiv.mulLeft g).iSup_comp]
  simp [score_tr]

namespace Adm
variable {p n}
theorem tP_prob (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) :
    IsProb (p.tP n v b s) := by
  rw [tP, ite_eq_left hb]
  exact avg_prob hb (hn.E_dist le_rfl) hv _

theorem Yq_card (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) :
    (Function.support (p.Yq n v b s)).Finite ∧ (Function.support (p.Yq n v b s)).ncard ≤ p.N := by
  obtain ⟨hf, hc⟩ := p.cf.card _ (hn.tP_prob hb hv s)
  have hs : Function.support (p.Yq n v b s) ⊆
      {y | 0.58 < score L (rad p.R f.J f.J) (p.tP n v b s) y} := fun y hy => p.cf.supp _ y hy
  exact ⟨hf.subset hs, (Set.ncard_le_ncard hs hf).trans hc⟩

theorem qq_cont (hn : p.Adm n) (hb : Tame b) (S : Finset ℤ) (v : ℤ → ℝ) (s : ℝ) :
    Continuous fun x : S → ℝ => p.qq n (Function.updateFinset v S x) b s := by
  obtain ⟨T, hT⟩ := exists_letters hb
  simp only [qq, tP, hb, ite_true]
  exact qmax_continuous (by exact_mod_cast p.rad_pos) T _ (fun x => avg_support hb hT _ _ _)
    (avg_smooth hb (hn.E_smooth _) (Gr.contDiff_updateFinset_apply S v) contDiff_const)

theorem Yq_cont (hn : p.Adm n) (hb : Tame b) (S : Finset ℤ) (v : ℤ → ℝ) (s : ℝ) (y : H) :
    Continuous fun x : S → ℝ => p.Yq n (Function.updateFinset v S x) b s y := by
  obtain ⟨T, hT⟩ := exists_letters hb
  simp only [Yq, tP, hb, ite_true]
  have he : Sm fun P => p.cf.Y P y := fun S => p.cf.smooth S y
  exact (he.comp_map T _ (fun x => avg_support hb hT _ _ _)
    (avg_smooth hb (hn.E_smooth _) (Gr.contDiff_updateFinset_apply S v) contDiff_const)).continuous

end Adm
end Par
end Bost.An.Cn
