module

public import Bost.An.Conn.RawFace

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Bost.An.Cn
variable {H : Type*} [Group H] {b b' : ℤ → H} {v v' : ℤ → ℝ} {s : ℝ}
  {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ} {E : ℝ → ℝ}

theorem Hs_before (d x : ℝ) {y : ℝ} (hy : y ≤ -(7/8)) : Hs d (-1) x y = 0 := by
  unfold Hs
  simp only [neg_add_cancel, zero_div, zero_mul, sub_zero]
  exact setIntegral_eq_zero_of_forall_eq_zero fun w hw => by
    rw [psi_zero (fun h => by linarith [h.1, mem_Iic.mp hw]), zero_mul]

theorem Hs_after (d x : ℝ) {y : ℝ} (hy : -(1/8) ≤ y) : Hs d 1 x y = 0 := by
  unfold Hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · ring
  · intro w hw
    rw [psi_zero (fun h => hw (show w ≤ y by linarith [h.2])), zero_mul]

theorem deriv_dist_out (hE : Dist E (1 / 50)) {t : ℝ} (ht : t < -(1/50) ∨ 1/50 < t) :
    deriv E t = 0 := by
  rcases ht with h|h
  · have he : E =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
      (gt_mem_nhds h).mono fun x hx => hE.zero x (le_of_lt hx)
    rw [he.deriv_eq, deriv_const]
  · have he : E =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
      (lt_mem_nhds h).mono fun x hx => hE.one x hx
    rw [he.deriv_eq, deriv_const]

theorem dY_out (F : SmoothField H) (hE : Dist E (1/50)) (i : ℤ)
    (hi : v i ∉ Ioo (s-7/8) (s-1/8)) {u : ℝ} (hu : s-3/4 ≤ u) (hu' : u ≤ s-1/4) :
    dY F E v b i u = 0 := by
  have ht : u - v i < -(1/50) ∨ 1/50 < u - v i := by
    by_contra! h
    exact hi ⟨by linarith [h.2], by linarith [h.1]⟩
  funext o
  rw [dY, deriv_dist_out hE ht, zero_mul]; rfl

theorem pair_zero_left {Λ : Type*} (K : Λ → Λ → ℝ) (Y : Λ → ℝ) : pair K 0 Y = 0 := by
  simp [pair]

theorem lay_out (F : SmoothField H) (K : F.Lab → F.Lab → ℝ) (hE : Dist E (1/50)) (d : ℝ)
    (i : ℤ) (hi : v i ∉ Ioo (s-7/8) (s-1/8)) : lay F K E d v b s i = 0 := by
  have he (p : ℝ × ℝ) : kernel d p * layF F K E b s i v p = 0 := by
    by_cases hp : p ∈ box
    · rw [layF, dY_out F hE i hi (by linarith [hp.1.1]) (by linarith [hp.1.2]), pair_zero_left, mul_zero]
    · rw [kernel_zero d p hp, zero_mul]
  change -(1/2) * (∫ p, kernel d p * layF F K E b s i v p) = 0
  simp [he]

theorem Par.Adm.co_window (hn : p.Adm n) (hb : Tame b) (i : ℤ)
    (hi : v i ∉ Ioo (s-7/8) (s-1/8)) : p.co n v b s i = 0 := by
  have hψ : psi (v i - s) = 0 := psi_zero fun h => hi ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [co, ite_eq_left hb, raw, hψ, mul_zero, zero_mul, mul_zero, Finset.sum_eq_zero,
    mul_zero, add_zero, cen, dY_out p.cF (hn.E_dist le_rfl) i hi (by linarith) (by linarith)]
  · simp
  · exact fun k hk => lay_out _ _ (hn.E_dist (Finset.mem_range.mp hk).le) _ i hi

section Loc
variable {j₀ j₁ : ℤ} (hb : Tame b) (hb' : Tame b') (hv : Monotone v) (hv' : Monotone v')
  (h₀ : v j₀ ≤ s - 7 / 8) (h₀' : v' j₀ ≤ s - 7 / 8)
  (h₁ : s - 1 / 8 ≤ v j₁) (h₁' : s - 1 / 8 ≤ v' j₁)
  (hw : ∀ i, j₀ < i → i < j₁ → v i = v' i)
  (hc : ∀ i, j₀ < i → i ≤ j₁ → b i = b' i)
  {i : ℤ} (hl : j₀ < i) (hr : i < j₁)

include hv hv' h₀ h₀' h₁ h₁' hw hc hl hr in
theorem raw_loc (L : WordLen H) (r d : ℝ) : raw L r d v b s i = raw L r d v' b' s i := by
  rw [raw_eq, raw_eq, hw i hl hr]
  congr 1
  refine finsum_congr fun m => ?_
  rcases le_or_gt m j₀ with h|h
  · simp only [rawTerm, Int.sign_eq_neg_one_of_neg (show m-i < 0 by omega), Int.cast_neg,
      Int.cast_one, Hs_before d _ (show v m-s ≤ -(7/8) by linarith [hv h]),
      Hs_before d _ (show v' m-s ≤ -(7/8) by linarith [hv' h]), mul_zero]
  rcases lt_or_ge m j₁ with h'|h'
  · simp only [rawTerm, K0J, hw i hl hr, hw m h h', hc i hl hr.le, hc m h h'.le,
      hc (i+1) (by omega) (by omega), hc (m+1) (by omega) (by omega)]
  · simp only [rawTerm, Int.sign_eq_one_of_pos (show 0 < m-i by omega), Int.cast_one,
      Hs_after d _ (show -(1/8) ≤ v m-s by linarith [hv h']),
      Hs_after d _ (show -(1/8) ≤ v' m-s by linarith [hv' h']), mul_zero]

include hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc
theorem Par.Adm.q_loc (hn : p.Adm n) :
    p.qq n v b s = p.qq n v' b' s ∧ p.Yq n v b s = p.Yq n v' b' s := by
  have he : p.tP n v b s = p.tP n v' b' s := by
    rw [Par.tP, Par.tP, ite_eq_left hb, ite_eq_left hb']
    exact avg_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc (hn.E_dist le_rfl) (by linarith) (by linarith)
  simp only [Par.qq, Par.Yq, he, and_self]

include hl hr
theorem dY_loc (F : SmoothField H) (hE : Dist E (1/50)) {u : ℝ}
    (hu : s-3/4 ≤ u) (hu' : u ≤ s-1/4) : dY F E v b i u = dY F E v' b' i u := by
  funext o
  simp only [dY, hw i hl hr, avg_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hE hu hu',
    jmp, hc i hl hr.le, hc (i+1) (by omega) (by omega)]

theorem lay_loc (F : SmoothField H) (K : F.Lab → F.Lab → ℝ) (hE : Dist E (1/50)) (d : ℝ) :
    lay F K E d v b s i = lay F K E d v' b' s i := by
  change -(1/2) * (∫ z, kernel d z * layF F K E b s i v z) =
    -(1/2) * (∫ z, kernel d z * layF F K E b' s i v' z)
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ box
  · rw [layF, layF, dY_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hl hr F hE
      (by linarith [hz.1.1]) (by linarith [hz.1.2]), avg_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hE
        (by linarith [hz.2.1]) (by linarith [hz.2.2])]
  · rw [kernel_zero d z hz, zero_mul, zero_mul]

theorem cen_loc (F : SmoothField H) (hE : Dist E (1/50)) : cen F E v b s i = cen F E v' b' s i := by
  have ht (o : F.Lab) : tY F E v b (s-1/2) o = tY F E v' b' (s-1/2) o := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds (show s-3/4 < s-1/2 by linarith)
      (show s-1/2 < s-1/4 by linarith)] with u hu
    exact congrArg (fun P => F.Y P o)
      (avg_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hE hu.1.le hu.2.le)
  simp only [cen, ht, dY_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hl hr F hE
    (show s-3/4 ≤ s-1/2 by linarith) (show s-1/2 ≤ s-1/4 by linarith)]

theorem Par.Adm.co_loc (hn : p.Adm n) : p.co n v b s i = p.co n v' b' s i := by
  rw [Par.co, Par.co, ite_eq_left hb, ite_eq_left hb', raw_loc hv hv' h₀ h₀' h₁ h₁' hw hc hl hr,
    cen_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hl hr p.cF (hn.E_dist le_rfl)]
  congr 3
  exact Finset.sum_congr rfl fun k hk =>
    lay_loc hb hb' hv hv' h₀ h₀' h₁ h₁' hw hc hl hr _ _ (hn.E_dist (Finset.mem_range.mp hk).le) _

end Loc
end Bost.An.Cn
