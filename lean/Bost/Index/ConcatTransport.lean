module

public import Bost.Index.ConcatLabels
public import Bost.Index.ConcatSimplex

@[expose] public section

noncomputable section
open Function Set MeasureTheory

namespace Bost.Index.Concat

open Bost.An Bost.An.Gr Bost.Index Bost.LocallyCompact

def MonoTo (n : ℤ) (w : ℤ → ℝ) : Prop := ∀ i j, i ≤ j → j ≤ n → w i ≤ w j

def Adm (v : ℤ → ℝ) : Prop := MonoTo 0 v ∧ ∃ j ≤ 0, v j ≤ v 0 - 1

theorem MonoTo.mono {n n' : ℤ} {w : ℤ → ℝ} (h : MonoTo n w) (hn : n' ≤ n) : MonoTo n' w :=
  fun i j hij hj => h i j hij (hj.trans hn)

theorem MonoTo.comp_shift {n : ℤ} {w : ℤ → ℝ} (h : MonoTo n w) (m : ℤ) :
    MonoTo (n - m) (w ∘ Reidx.shift m) :=
  fun i j hij hj => h (i + m) (j + m) (by omega) (by omega)

theorem MonoTo.monotone_clamp {n : ℤ} {w : ℤ → ℝ} (h : MonoTo n w) :
    Monotone fun j => w (min j n) :=
  fun _ _ hij => h _ _ (min_le_min_right n hij) (min_le_right _ _)

theorem Chain.monoTo {n : ℕ} {v w : ℤ → ℝ} (hc : Chain n v w) (hv : MonoTo 0 v) :
    MonoTo n w := by
  intro i j hij hj
  rcases le_or_gt j 0 with hj0 | hj0
  · rw [hc.1 i (Or.inl (hij.trans hj0)), hc.1 j (Or.inl hj0)]
    exact hv i j hij hj0
  · have hjn : w j = w (j.toNat : ℕ) := by rw [Int.toNat_of_nonneg hj0.le]
    rcases le_or_gt i 0 with hi0 | hi0
    · rw [hc.1 i (Or.inl hi0), hjn]
      have h0 : w 0 = v 0 := hc.1 0 (Or.inl le_rfl)
      have h1 := chain_le hc (Nat.zero_le j.toNat) (by omega)
      simp only [Nat.cast_zero] at h1
      exact (hv i 0 hi0 le_rfl).trans (h0 ▸ h1)
    · rw [show w i = w (i.toNat : ℕ) by rw [Int.toNat_of_nonneg hi0.le], hjn]
      exact chain_le hc (by omega) (by omega)

theorem Chain.past {n : ℕ} {v w : ℤ → ℝ} (hc : Chain n v w) (hv : ∃ j ≤ 0, v j ≤ v 0 - 1) :
    ∃ j ≤ 0, w j ≤ w 0 - 1 := by
  obtain ⟨j, hj0, hj⟩ := hv
  exact ⟨j, hj0, by rw [hc.1 j (Or.inl hj0), hc.1 0 (Or.inl le_rfl)]; exact hj⟩

theorem Chain.zero_eq {n : ℕ} {v w : ℤ → ℝ} (hc : Chain n v w) : w 0 = v 0 :=
  hc.1 0 (Or.inl le_rfl)

section Transport

variable {G : Type*} [Group G] (C : Conn G)

theorem theta_congr_jumps {b : ℤ → G} {v v' : ℤ → ℝ} (h : ∀ j, b j ≠ b (j + 1) → v j = v' j)
    (s : ℝ) : C.theta v b s = C.theta v' b s := by
  unfold Conn.theta
  exact congrArg Neg.neg (finsum_congr fun i => C.irrel v v' b s i h)

theorem z_congr_jumps {b : ℤ → G} {v v' : ℤ → ℝ} (h : ∀ j, b j ≠ b (j + 1) → v j = v' j)
    (l r : ℤ) (hl : v l = v' l) (hr : v r = v' r) : C.z b l r v = C.z b l r v' := by
  unfold Conn.z Conn.logZ
  rw [hl, hr]
  congr 1
  exact intervalIntegral.integral_congr fun s _ => theta_congr_jumps C h s

theorem theta_shift (v : ℤ → ℝ) (b : ℤ → G) (s : ℝ) (m : ℤ) :
    C.theta (fun j => v (j + m)) (fun j => b (j + m)) s = C.theta v b s := by
  unfold Conn.theta
  congr 1
  simp only [C.shift]
  exact finsum_comp_equiv (Equiv.addRight m) (f := fun i => C.a v b s i)

theorem logZ_shift (b : ℤ → G) (v : ℤ → ℝ) (m k : ℤ) :
    C.logZ b m (m + k) v = C.logZ (fun j => b (j + m)) 0 k (fun j => v (j + m)) := by
  unfold Conn.logZ
  simp only [theta_shift, zero_add]
  rw [add_comm k m]

theorem logZ_left (b : ℤ → G) (γ : G) (l r : ℤ) (v : ℤ → ℝ) :
    C.logZ (fun j => γ * b j) l r v = C.logZ b l r v := by
  unfold Conn.logZ Conn.theta
  simp only [C.left]

theorem logZ_loc {b b' : ℤ → G} (hb : Tame b) (hb' : Tame b') {v : ℤ → ℝ} (hv : Monotone v)
    {j₀ : ℤ} (hj₀ : v j₀ ≤ v 0 - 1) {m : ℤ} (hm : 0 ≤ m) (he : ∀ i ≤ m, b i = b' i) :
    C.logZ b 0 m v = C.logZ b' 0 m v := by
  unfold Conn.logZ
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (hv hm)] at hs
  unfold Conn.theta
  congr 1
  refine finsum_congr fun i => ?_
  have hl : v j₀ ≤ s - 7 / 8 := by linarith [hs.1]
  have hu : s - 1 / 8 ≤ v m := by linarith [hs.2]
  by_cases hi : v i ∈ Ioo (s - 7 / 8) (s - 1 / 8)
  · exact C.loc v v b b' s j₀ m hb hb' hv hv hl hl hu hu (fun _ _ _ => rfl)
      (fun k _ hk => he k hk) i
      (lt_of_not_ge fun h => by have := hv h; linarith [hi.1])
      (lt_of_not_ge fun h => by have := hv h; linarith [hi.2])
  · rw [C.window v b s i hb hv hi, C.window v b' s i hb' hv hi]

variable {X : Type*} [MulAction G X]

theorem logZ_coset {o : X} (hC : C.RespectsCosetLabels o) {σ : X → G} (hσ : ∀ x, σ x • o = x)
    {L : ℤ → X} (hL : FiniteJumps L) (γ : G) (l r : ℤ) (v : ℤ → ℝ) :
    C.logZ (σ ∘ fun j => γ • L j) l r v = C.logZ (σ ∘ L) l r v := by
  have h1 : Tame (σ ∘ fun j => γ • L j) := (hL.comp fun x => γ • x).comp σ
  have h2 : Tame fun j => γ * σ (L j) := hL.comp fun x => γ * σ x
  rw [hC.logZ (b' := fun j => γ * σ (L j)) h1 h2
    (fun i => by simp only [comp_apply, mul_smul, hσ]) v l r]
  exact logZ_left C (σ ∘ L) γ l r v

end Transport

section Setting

variable {G : Type*} [Group G] {X : Type*} {Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (S : Setting G X Gh 𝒟)

theorem ext_jump_le (b : ℤ → X) {n : ℕ} (g : Fin (n + 1) → Gh) {j : ℤ}
    (h : S.lift (S.ext b g) j ≠ S.lift (S.ext b g) (j + 1)) : j ≤ n := by
  by_contra hj
  exact h (by simp only [Setting.lift, comp_apply]; rw [ext_const S b g (by omega)])

theorem z_clamp (b : ℤ → X) {n : ℕ} (g : Fin (n + 1) → Gh) {N : ℤ} (hN : (n : ℤ) ≤ N)
    {l r : ℤ} (hl : l ≤ N) (hr : r ≤ N) (w : ℤ → ℝ) :
    S.C.z (S.lift (S.ext b g)) l r w = S.C.z (S.lift (S.ext b g)) l r fun j => w (min j N) :=
  z_congr_jumps S.C (fun j hj => by rw [min_eq_left ((ext_jump_le S b g hj).trans hN)]) l r
    (by rw [min_eq_left hl]) (by rw [min_eq_left hr])

theorem z_past (b : ℤ → X) {n : ℕ} (g : Fin (n + 1) → Gh) {w w' : ℤ → ℝ}
    (h : ∀ i ≤ (n : ℤ), w i = w' i) :
    S.C.z (S.lift (S.ext b g)) 0 n w = S.C.z (S.lift (S.ext b g)) 0 n w' :=
  z_congr_jumps S.C (fun j hj => h j (ext_jump_le S b g hj)) 0 n (h 0 (by positivity))
    (h n le_rfl)

theorem z_le {Mθ : ℝ} (hθ : ∀ v b s, Monotone v → Tame b → |S.C.theta v b s| ≤ Mθ)
    {b : ℤ → X} (hb : FiniteJumps b) {n : ℕ} (g : Fin (n + 1) → Gh) {w : ℤ → ℝ}
    (hw : MonoTo n w) :
    S.C.z (S.lift (S.ext b g)) 0 n w ≤ Real.exp (Mθ * |w n - w 0|) := by
  rw [z_clamp S b g le_rfl (by positivity) le_rfl w]
  unfold Conn.z
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  unfold Conn.logZ
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := w (min 0 n))
    (b := w (min (n : ℤ) n)) (C := Mθ)
    (f := fun s => S.C.theta (fun j => w (min j n)) (S.lift (S.ext b g)) s)
    (fun s _ => by
      rw [Real.norm_eq_abs]
      exact hθ _ _ s hw.monotone_clamp (tame_lift S (jumps_ext S hb g)))
  rw [Real.norm_eq_abs] at h
  simpa only [min_self, min_eq_left (Nat.cast_nonneg n : (0 : ℤ) ≤ n)] using h

theorem z_mrg (hC : S.C.RespectsCosetLabels S.o) {b : ℤ → X} (hb : FiniteJumps b) {m k : ℕ}
    (gg : Fin ((m + 1) + (k + 1)) → Gh) {w : ℤ → ℝ} (hw : MonoTo ((m + k : ℕ) : ℤ) w)
    (hp : ∃ j ≤ 0, w j ≤ w 0 - 1) :
    S.C.z (S.lift (S.ext b (mrg m k gg))) 0 (m + k : ℕ) w =
      S.C.z (S.lift (S.ext b (fstL gg))) 0 m w *
        S.C.z (S.lift (S.ext (S.col b (fstL gg)) (sndL gg))) 0 k (w ∘ Reidx.shift m) := by
  rw [S.C.z_concat (tame_lift S (jumps_ext S hb _)) w 0 m (m + k : ℕ)]
  congr 1
  · have hmN : (m : ℤ) ≤ ((m + k : ℕ) : ℤ) := by push_cast; omega
    rw [z_clamp S b (mrg m k gg) le_rfl (by positivity) hmN w,
      z_clamp S b (fstL gg) hmN (by positivity) hmN w]
    unfold Conn.z
    congr 1
    obtain ⟨j, hj0, hj⟩ := hp
    refine logZ_loc S.C (tame_lift S (jumps_ext S hb _)) (tame_lift S (jumps_ext S hb _))
      hw.monotone_clamp (j₀ := j) ?_ (Nat.cast_nonneg m) fun i hi => ?_
    · simp only [min_eq_left (hj0.trans (Nat.cast_nonneg _)),
        min_eq_left (Nat.cast_nonneg (m + k) : (0 : ℤ) ≤ ((m + k : ℕ) : ℤ))]
      exact hj
    · simp only [Setting.lift, comp_apply]
      rw [ext_mrg_low S b gg hi]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Conn.z, Conn.logZ, Nat.add_zero, Nat.cast_zero, intervalIntegral.integral_same]
    · unfold Conn.z
      congr 1
      rw [show ((m + k : ℕ) : ℤ) = (m : ℤ) + k by push_cast; ring, logZ_shift]
      have hfun : (fun j => S.lift (S.ext b (mrg m k gg)) (j + m)) =
          S.σ ∘ fun j => S.W.total (fstL gg) • S.ext (S.col b (fstL gg)) (sndL gg) j := by
        funext j
        simp only [Setting.lift, comp_apply]
        rw [ext_drop_all S b gg hk j]
      rw [hfun, logZ_coset S.C hC S.hσ (jumps_ext S (jumps_col S hb _) _)]
      rfl

end Setting

end Bost.Index.Concat
