import Bost.An.Rows.Field

/-! # Choosing the scales in the transfer estimates -/
noncomputable section
open Filter
open scoped unitInterval
namespace Bost.An.Rows

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}

structure Scale (L : WordLen H) (a M : ℝ) (N : ℕ) (ε : ℝ) where
  γ : ℝ
  ζ : ℝ
  ρ : ℝ
  C : ℝ
  δ : ℝ
  e : ℕ
  n : ℕ
  A : ConnEst L γ (ζ/64) ρ N C e n
  ha : 0 < a
  hγ : 0 < γ
  hz : 0 < ζ
  hr : 1 ≤ ρ
  hrn : ρ ≤ n
  hd : 0 < δ
  reach : 2 * (N+1:ℝ) * δ ≤ ε
  move : 1000 * γ * n ≤ 1 / 9 * (n:ℝ)^(9/8:ℝ) * δ^2
  estimates : ∀ τ : I, Scalar.Estimates (A.toConn.scale τ) L n ρ ζ (Real.exp (γ*n/10))
  size_est : Scalar.Size (ζ/64) C e n ((γ/10)/9)
  large : max 8 (3 * cap H M) ≤ Real.exp (γ*n/10)
  summable : Summable (rowTerm (ratio H M) ζ n)
  tsum : ∑' m, rowTerm (ratio H M) ζ n m ≤ 3 * Real.exp (γ*n/10)

theorem scales (h : ConnExists L) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ N, ∀ ε : ℝ, 0 < ε → Nonempty (Scale L a M N ε) := by
  obtain ⟨γ,hγ,hc⟩ := h
  have he : 0 < γ/10 := by positivity
  obtain ⟨ζ,hz,hζ⟩ := rowTerm_sum (ratio H M) _ (ratio_one H M) he
  obtain ⟨ρ,N,C,e,hr,hA⟩ := hc (ζ/64) (by positivity)
  refine ⟨N,fun ε hε => ?_⟩
  let δ := ε / (2 * (N+1:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hb := Scalar.eventually_estimates (γ:=γ) (N:=N) (C:=C) (e:=e) L hz he hr
  have hsize := Scalar.size_eventually (show 0 < ζ/64 by positivity) (show 0 < (γ/10)/9 by positivity) C e
  obtain ⟨n,hn,hrn,hconn,hm,⟨hb',hsize'⟩,hl⟩ :=
    ((eventually_ge_atTop (1:ℕ)).and
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ρ).and
        (hA.and ((move_eventually γ hd).and ((hb.and hsize).and
          (Scalar.eventually_power (max 8 (3 * cap H M)) 0 he)))))).exists
  obtain ⟨A⟩ := hconn
  have htime : γ / 10 * n = γ*n/10 := by ring
  obtain ⟨hs,ht,_⟩ := hζ ζ n hz le_rfl hn
  refine ⟨⟨γ,ζ,ρ,C,δ,e,n,A,ha,hγ,hz,hr,hrn,hd,?_,hm,?_,hsize',?_,hs,?_⟩⟩
  · rw [mul_div_cancel₀ _ (by positivity : 2 * (N+1:ℝ) ≠ 0)]
  · simpa only [htime] using hb' A
  · simpa [htime] using hl
  · simpa only [htime] using ht

namespace Scale

variable (d : Scale L a M N ε)

def X := Real.exp (d.γ*d.n)
def D := Real.exp (d.γ*d.n/10)
def tiny := (d.X^800)⁻¹
def rate (m : ℕ) := d.D * d.D * cap H M * rowTerm (ratio H M) d.ζ d.n m
def conn (τ : I) := d.A.toConn.scale τ

theorem hn : 1 ≤ (d.n:ℝ) := d.hr.trans d.hrn

theorem hg : 0 ≤ d.γ * d.n := mul_nonneg d.hγ.le (Nat.cast_nonneg _)

theorem dpos : 0 < d.D := Real.exp_pos _
theorem xpos : 0 < d.X := Real.exp_pos _
theorem tpos : 0 < d.tiny := inv_pos.mpr (pow_pos d.xpos _)
theorem dle : d.D ≤ d.X := Real.exp_le_exp.mpr (by linarith [d.hg])
theorem eight : 8 ≤ d.X := (le_max_left _ _).trans (d.large.trans d.dle)
theorem xone : 1 ≤ d.X := by linarith [d.eight]
theorem small : d.tiny ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ d.xone)
theorem m_le : M ≤ d.X := by
  have h : max 1 M ≤ cap H M :=
    le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) (base_one H)
  have h' : 3 * cap H M ≤ d.X := (le_max_right _ _).trans (d.large.trans d.dle)
  linarith [le_max_right (1:ℝ) M,cap_one H M]

theorem rate_nonneg (m : ℕ) : 0 ≤ d.rate m :=
  mul_nonneg (mul_nonneg (mul_nonneg d.dpos.le d.dpos.le) (zero_le_one.trans (cap_one H M)))
    (Rows.rate_nonneg (ratio_one H M) (zero_le_one.trans d.hn) d.hz m)

theorem rate_summable : Summable d.rate := d.summable.mul_left _

theorem rate_tsum : ∑' m, d.rate m ≤ d.X := by
  unfold rate
  rw [tsum_mul_left]
  have hc : 3 * cap H M ≤ d.D := (le_max_right _ _).trans d.large
  have hp := d.dpos
  have hC := zero_le_one.trans (cap_one H M)
  calc
    _ ≤ d.D * d.D * cap H M * (3 * d.D) := mul_le_mul_of_nonneg_left d.tsum (by positivity)
    _ = d.D * d.D * d.D * (3 * cap H M) := by ring
    _ ≤ d.D * d.D * d.D * d.D := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ d.X := by
      unfold D X
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith [d.hg]

theorem noise : Real.exp (-(999 * d.γ * d.n)) ≤ d.tiny * d.D := by
  unfold tiny X D
  rw [← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith [d.hg]

end Scale
end Bost.An.Rows
