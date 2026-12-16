import Bost.An.Rows.Mass

/-! # The matrix coefficient along a single itinerary -/
noncomputable section
open scoped ENNReal
namespace Bost.An.Rows
open Kernel

variable {H : Type} [Group H] {m : ℕ} {v : ℤ → ℝ} {b : ℤ → H}
  {t : Fin m → ℝ} {g : Fin (m+1) → H}

/-- The two initial group coordinates need not agree. -/
structure Track (v : ℤ → ℝ) (b : ℤ → H) (t : Fin m → ℝ) (g : Fin (m+1) → H) : Prop where
  mono : Monotone v
  tame : Tame b
  start : v 0 = 0
  times : ∀ i, v (pos i) = t i
  labels : ∀ i : Fin m, b (pos i + 1) = b (pos i) * g i.succ

theorem Track.duration (h : Track v b t g) (ht : t ∈ simplex m) : len v 0 m ≤ 9 := by
  rw [len,zero_add,h.start,sub_zero]
  by_cases hm : m = 0
  · simp [hm,h.start]
  obtain ⟨i,hi⟩ := exists_pos (m:ℤ) (m:=m) (by rw [future,Finset.mem_Ioc]; omega)
  rw [← hi,h.times]
  exact (ht.2 i).2

inductive Piece where
  | k | w | r | s
  deriving DecidableEq

def Piece.form (p : Piece) (C : Conn H) (b : ℤ → H) (v : ℤ → ℝ) (m : ℕ) : Gr ℝ :=
  match p with
  | .k => K C b v m 0
  | .w => W C b v m 0
  | .r => R C b v m 0
  | .s => S C b v m 0

theorem Piece.degree (p : Piece) (C : Conn H) (hb : Tame b) (v : ℤ → ℝ) (m : ℕ) :
    AtMost (m+3) (p.form C b v m) := by
  cases p with
  | k => exact (AtMost.of_deg (degree_K C hb v m 0)).mono (by omega)
  | w => exact (AtMost.of_deg (degree_W C hb v m 0)).mono (by omega)
  | r => exact (AtMost.of_deg (degree_R C hb v m 0)).mono (by omega)
  | s => exact AtMost.of_deg (degree_S C hb v m 0)

def Piece.Long (p : Piece) := p = .r ∨ p = .s

theorem Piece.off {p : Piece} (h : p.Long) (C : Conn H) (b : ℤ → H)
    (hv : Monotone v) (hl : len v 0 m < 2 ∨ 9 < len v 0 m) :
    p.form C b v m = 0 := by
  rcases h with rfl|rfl
  · exact R_off C b (fun _ _ _ e => hv e) (hl.imp_right fun ht => by linarith)
  · exact S_off C b hv hl

variable {L : WordLen H} {n ρ ζ D a : ℝ} {C : Conn H}
  {I J : Finset ℤ}

def weighted (p : Piece) (C : Conn H) (L : WordLen H) (n ρ ζ : ℝ)
    (v : ℤ → ℝ) (b : ℤ → H) (m : ℕ) (I J : Finset ℤ) : ℝ :=
  entry (p.form C b v m) m I J * Z L n ρ ζ v b J / Z L n ρ ζ v b I

def coeff (p : Piece) (C : Conn H) (L : WordLen H) (n ρ ζ : ℝ)
    (v : ℤ → ℝ) (b : ℤ → H) (m : ℕ) (I J : Finset ℤ) : ℝ :=
  Real.exp (C.logZ b 0 m v) * weighted p C L n ρ ζ v b m I J

theorem weighted_le (p : Piece) (hr : 1 ≤ ρ) (hrn : ρ ≤ n) (hz : 0 < ζ) (hD : 0 ≤ D)
    (hC : Scalar.Estimates C L n ρ ζ D)
    (hm : 0 < m) (h : Track v b t g) (ht : t ∈ simplex m)
    (hI : ∀ i ∈ I, i < 0) (hJ : J ∈ choices m) :
    |weighted p C L n ρ ζ v b m I J| ≤
      D * quad L g * factor H n ζ m * density n ρ t := by
  have hn := hr.trans hrn
  have hn' := zero_lt_one.trans_le hn
  rw [weighted,abs_div,abs_mul,abs_of_pos (Z_pos L b hn' hr hz),
    abs_of_pos (Z_pos L b hn' hr hz)]
  have ha (U : Finset ℤ) :
      |p.form C b v m U| ≤ 256^(m+1) * D * Z L n ρ ζ v b U := by
    obtain ⟨hk,hw,hR,hS⟩ := hC.le v b h.tame h.mono 0 m (h.duration ht) U
    cases p
    · exact hk
    · exact hw
    · exact hR
    · exact hS
  have hw := (weighted_entry (H:=H)).choose_spec.2 L b n ρ ζ v m I J (p.form C b v m)
    (256^(m+1) * D) hn hr hz hm hI (mem_choices.mp hJ) ((p.degree C h.tame v m).mono (by omega))
    (by positivity) ha
  rw [NN_eq h.times] at hw
  refine hw.trans ?_
  change 256^(m+1) * D * (geom H)^(m+1) * (ζ * Lk n m)^m *
    density n ρ t * lengthFactor L b m ≤ _
  have := geom_one H
  have := Lk_nonneg hn'.le m
  have := density_one (n:=n) hr t
  exact (mul_le_mul_of_nonneg_left (length_bound L h.labels) (by positivity)).trans_eq
    (by unfold factor base; rw [mul_pow]; ring)

theorem coeff_le (p : Piece) (hr : 1 ≤ ρ) (hrn : ρ ≤ n) (hz : 0 < ζ) (hD : 0 ≤ D)
    (hC : Scalar.Estimates C L n ρ ζ D)
    (hm : 0 < m) (h : Track v b t g) (ht : t ∈ simplex m)
    (hI : ∀ i ∈ I, i < 0) (hJ : J ∈ choices m)
    (A : H → ℝ≥0∞) (a s : ℝ) (hs : C.logZ b 0 m v - a * size L g ≤ s) :
    letters A g * ENNReal.ofReal |coeff p C L n ρ ζ v b m I J| ≤
      ENNReal.ofReal (Real.exp s * D) * major L a A n ρ ζ g t := by
  have hw := weighted_le p hr hrn hz hD hC hm h ht hI hJ
  have hf := factor_nonneg H (zero_le_one.trans (hr.trans hrn)) hz m
  have hq := zero_le_one.trans (quad_one L g)
  have hd := zero_le_one.trans (density_one (n:=n) hr t)
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hs)
  rw [Real.exp_add] at he
  have h' : |coeff p C L n ρ ζ v b m I J| ≤
      Real.exp s * D * (Real.exp (a * size L g) * quad L g) *
        factor H n ζ m * density n ρ t := by
    rw [coeff,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he hw (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h')).trans_eq ?_
  rw [major,charge_eq,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  ac_rfl

end Bost.An.Rows
