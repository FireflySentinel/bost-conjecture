import Bost.An.Conn.TraceRep
import Bost.An.Conn.Reduction

/-! # Exterior powers of the direct sum together with the banded part -/
open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn.Par
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {b : ℤ → H} {v : ℤ → ℝ} {n : ℕ} {ζ ε κ s₀ : ℝ}

theorem Adm.directSum (hn : p.Adm n) (hv : Monotone v)
    (ss : List ℝ) (I : Finset ℤ) (hs : ∀ s ∈ ss, s ∈ Icc s₀ (s₀+9))
    (hI : I.card = 2 * ss.length) {A : Type} [Fintype A]
    (D : A → ℤ → ℝ) (B : A → ℝ) (M : A → ℝ → ℤ → ℤ → ℝ)
    (h : ∀ a, Nonempty (Rep (Icc s₀ (s₀+9)) (D a) (B a) (M a)))
    (hε : 0 ≤ ε) (hD : ∀ i, ∑ a, D a i ≤ (ε * (n:ℝ)^(3/4:ℝ) * ell L b i)^2)
    (hκ : 0 ≤ κ) (hB : ∑ a, B a ≤ κ^2)
    (hM : ∀ s i j, hn.conn.M v b s i j =
      ∑ a, M a s i j + (n:ℝ) * rawM L p.R (p.dl n 0) v b s i j)
    (hz : (κ+1) * (ε + √2 * (p.R:ℝ)^(-(1/4):ℝ)) ≤ ζ) :
    |((ss.map fun s => Gr.twoForm (hn.conn.M v b s)).foldr (· * ·) 1 : Gr ℝ) I| ≤
      (ζ * Lk n I.card) ^ I.card * Wt L n p.R v b I := by
  have hr : (1:ℝ) ≤ p.R := by exact_mod_cast (show 1 ≤ p.R by have := p.R_ge; omega)
  have hr' : (0:ℝ) < p.R := by linarith
  have hpos : (0:ℝ) < n := by exact_mod_cast hn.pos
  let P := fun a => (h a).some
  let : ∀ a, MeasurableSpace (P a).α := fun a => (P a).meas
  let : ∀ a, SFinite (P a).μ := fun a => (P a).sf
  let N := fun s i j => (n:ℝ) * rawM L p.R (p.dl n 0) v b s i j
  have hx (s : ℝ) (i j : ℤ) : N s i j = -N s j i := by
    unfold N
    rw [rawM_skew L _ _ v b s i j,mul_neg]
  have hc (s : ℝ) (i j : ℤ) : |N s i j| ≤ 2*n/p.R * ell L b i := by
    unfold N
    rw [abs_mul,abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left (rawM_le L hr' (hn.dl_pos 0) hv b s i j) hpos.le).trans
      (le_of_eq (by ring))
  refine le_trans (abs_prod_curv_le_layers (α := fun a => (P a).α) (μ := fun a => (P a).μ)
    L hpos hr v b ss I hI (fun a => (P a).X) (fun a i => ((P a).col i).1)
    (fun s a => (P a).K s) (fun s h a => ((P a).ker s (hs s h)).1)
    hε (fun i _ => (Finset.sum_le_sum (fun a _ => ((P a).col i).2)).trans (hD i))
    hκ (fun s h => (Finset.sum_le_sum (fun a _ => ((P a).ker s (hs s h)).2)).trans hB)
    N (C := 2) (by norm_num) (fun s _ i _ j _ => hx s i j) (fun s _ i _ j _ => hc s i j)
    (fun s _ i _ j _ => rawM_band L hr' hpos hv b s i j) (hn.conn.M v b)
    (fun s h i _ j _ _ => ?_)) ?_
  · rw [hM,← Finset.sum_sub_distrib]
    exact congrArg (· + N s i j) (Finset.sum_congr rfl fun a _ => (P a).eq s (hs s h) i j)
  · have hl := Lk_nonneg hpos.le I.card
    apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hz hl) _)
    exact Finset.prod_nonneg fun i _ => mul_nonneg (zero_le_one.trans (one_le_ell L b i))
      (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (nbr_nonneg _ _ _ _ _) hr'.le)) _)

end Bost.An.Cn.Par
