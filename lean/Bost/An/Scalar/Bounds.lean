import Bost.An.Scalar.Product

/-!
# Weighted coefficient estimates on a fixed interval
-/

noncomputable section
namespace Bost.An.Scalar
open Gr
variable {H : Type} [Group H]

/-- Estimates used on a fixed string of cuts. The bound E occurs
once for a whole product of time integrals. -/
structure Frame (H : Type) [Group H] where
  L : WordLen H
  C : Conn H
  b : ℤ → H
  v : ℤ → ℝ
  tame : Tame b
  mono : Monotone v
  n : ℝ
  R : ℝ
  ζ : ℝ
  B : ℝ
  P : ℝ
  E : ℝ
  start : ℝ
  hn : 0 < n
  hR : 1 ≤ R
  hζ : 0 < ζ
  hB : 0 ≤ B
  hP : 1 ≤ P
  hE : 1 ≤ E
  scale : 1 ≤ ζ * Lk n 1
  short : ∀ k : ℕ, 1 ≤ k →
    (9 * B / Real.sqrt k)^k ≤ E * (ζ * Lk n k)^k
  pulse : ∀ k : ℕ, 1 ≤ k →
    (B * Real.sqrt k)^k ≤ (ζ * Lk n (2*k))^(2*k)
  beta : ∀ s i, |C.beta v b s i| ≤ B
  curv : ∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Set.Icc start (start+9)) →
    I.card = 2*ss.length →
    |(ss.map fun s => twoForm (C.M v b s)).prod I| ≤ wgt L n R v b ζ I

namespace Frame
variable (F : Frame H)

def w (c : ℝ) (I : Finset ℤ) := wgt F.L F.n F.R F.v F.b (c * F.ζ) I

theorem Ppos : 0 < F.P := zero_lt_one.trans_le F.hP
theorem Epos : 0 < F.E := zero_lt_one.trans_le F.hE

theorem w_scale (c : ℝ) (I : Finset ℤ) : F.w c I = c^I.card * F.w 1 I := by
  simp only [w,wgt,one_mul,mul_assoc,mul_pow]

theorem w_two (c : ℝ) (I : Finset ℤ) : F.w (2*c) I = 2^I.card * F.w c I := by
  rw [F.w_scale (2*c),mul_pow,mul_assoc,← F.w_scale]

theorem w_one (I : Finset ℤ) : 1 ≤ F.w 1 I := by
  unfold w wgt
  rw [one_mul]
  apply one_le_mul_of_one_le_of_one_le _ (Kernel.wt_one _ _ F.hR)
  by_cases h : I.card = 0
  · simp [h]
  exact one_le_pow₀ (F.scale.trans (mul_le_mul_of_nonneg_left (Lk_mono F.hn
    (Nat.one_le_iff_ne_zero.mpr h)) F.hζ.le))

theorem w_mono {c d : ℝ} (hc : 1 ≤ c) (hd : c ≤ d) (I : Finset ℤ) : F.w c I ≤ F.w d I := by
  rw [F.w_scale c,F.w_scale d]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hc) hd I.card)
    (zero_le_one.trans (F.w_one I))

theorem w_ge {c : ℝ} (hc : 1 ≤ c) (I : Finset ℤ) : 1 ≤ F.w c I :=
  (F.w_one I).trans (F.w_mono le_rfl hc I)

theorem w_nonneg {c : ℝ} (hc : 1 ≤ c) (I : Finset ℤ) : 0 ≤ F.w c I :=
  zero_le_one.trans (F.w_ge hc I)

theorem w_subset {c : ℝ} (hc : 1 ≤ c) {I J : Finset ℤ} (h : J ⊆ I) :
    F.w c J ≤ F.w c I :=
  (le_mul_of_one_le_right (F.w_nonneg hc J) (F.w_ge hc (I \ J))).trans
    (wgt_mul_le F.L F.hn (zero_le_one.trans F.hR) F.v F.b
      (mul_nonneg (zero_le_one.trans hc) F.hζ.le) h)

/-- All coefficients are estimated with a single scale and prefactor. -/
structure Bound (c D : ℝ) (u : Gr ℝ) : Prop where
  scale : 1 ≤ c
  nn : 0 ≤ D
  le : ∀ I, |u I| ≤ D * F.w c I

namespace Bound
variable {F} {c d D D' : ℝ} {u u' : Gr ℝ}

theorem of_le (hD : 0 ≤ D) (h : ∀ I, |u I| ≤ D) : F.Bound 1 D u :=
  ⟨le_rfl,hD,fun I => (h I).trans (le_mul_of_one_le_right hD (F.w_one I))⟩

theorem zero (F : Frame H) (hc : 1 ≤ c) (hD : 0 ≤ D) : F.Bound c D 0 :=
  ⟨hc,hD,fun I => by simpa using mul_nonneg hD (F.w_nonneg hc I)⟩

theorem mono (h : F.Bound c D u) (hd : c ≤ d) (hD : D ≤ D') : F.Bound d D' u :=
  ⟨h.scale.trans hd,h.nn.trans hD,fun I => (h.le I).trans
    (mul_le_mul hD (F.w_mono h.scale hd I) (F.w_nonneg h.scale I) (h.nn.trans hD))⟩

theorem raise (h : F.Bound c D u) (hd : c ≤ d) : F.Bound d D u := h.mono hd le_rfl

theorem cost (h : F.Bound c D u) (hD : D ≤ D') : F.Bound c D' u := h.mono le_rfl hD

theorem neg (h : F.Bound c D u) : F.Bound c D (-u) :=
  ⟨h.scale,h.nn,fun I => by simpa using h.le I⟩

theorem add (h : F.Bound c D u) (k : F.Bound c D' u') : F.Bound c (D+D') (u+u') := by
  refine ⟨h.scale,add_nonneg h.nn k.nn,fun I => ?_⟩
  rw [Gr.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.le _) (k.le _))

theorem sub (h : F.Bound c D u) (k : F.Bound c D' u') : F.Bound c (D+D') (u-u') := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : F.Bound c D u) (k : F.Bound c D' u') : F.Bound (2*c) (D*D') (u*u') := by
  refine ⟨by linarith [h.scale],mul_nonneg h.nn k.nn,fun I => ?_⟩
  rw [F.w_two,mul_left_comm]
  exact abs_mul_le_wgt F.L F.hn (zero_le_one.trans F.hR) F.v F.b
    (mul_nonneg (zero_le_one.trans h.scale) F.hζ.le) h.nn
    (fun J _ => h.le J) (fun J _ => k.le J)

theorem smul (h : F.Bound c D u) {r B : ℝ} (hr : |r| ≤ B) : F.Bound c (B*D) (r • u) := by
  have hb := (abs_nonneg _).trans hr
  refine ⟨h.scale,mul_nonneg hb h.nn,fun I => ?_⟩
  rw [Gr.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul hr (h.le I) (abs_nonneg _) hb

theorem sign (h : F.Bound c D u) (k : ℕ) : F.Bound c D ((-1:ℤ)^k • u) :=
  ⟨h.scale,h.nn,fun I => by rw [Gr.smul_apply,zsmul_eq_mul]; simpa [abs_mul] using h.le I⟩

theorem sum {α : Type*} {I : Finset α} {a : α → Gr ℝ} {d : α → ℝ}
    (hc : 1 ≤ c) (h : ∀ i ∈ I, F.Bound c (d i) (a i)) :
    F.Bound c (∑ i ∈ I, d i) (∑ i ∈ I, a i) := by
  refine ⟨hc,Finset.sum_nonneg fun i hi => (h i hi).nn,fun J => ?_⟩
  rw [Gr.sum_apply,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).le J)

end Bound
end Frame
end Bost.An.Scalar
