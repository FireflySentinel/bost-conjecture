import Bost.An.Rows.Joint

/-!
# Absolute estimates including the transport factor
-/
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal
namespace Bost.An.Rows
open Kernel
variable {H : Type} [Group H] {m : ℕ} {A : Type*} [NormedRing A]

omit [Group H] in
theorem letters_eq (p : H → ℝ≥0∞) (g : Fin m → H) :
    ((List.ofFn g).map p).prod = letters p g := by
  rw [List.map_ofFn,Fin.prod_ofFn]; rfl

omit [Group H] in
theorem product_le (p : H → A) (g : Fin (m+1) → H) :
    ‖product p g‖ₑ ≤ letters (fun i => ‖p i‖ₑ) g := by
  unfold product
  rw [← letters_eq]
  generalize hl : List.ofFn g = l
  have hc : l.length = m+1 := by rw [← hl,List.length_ofFn]
  cases l with
  | nil => simp at hc
  | cons a l =>
    clear hl hc
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons]
      exact (enorm_mul_le' _ _).trans (mul_le_mul' le_rfl (ih b))

variable {L : WordLen H} {a M ε : ℝ} {N : ℕ}
namespace Scale

variable (d : Scale L a M N ε)

def envelope (B : H → ℝ≥0∞) (g : Fin (m+1) → H) (u : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (d.D * d.D) * major L a B d.n d.ρ d.ζ g u

def cost (B : H → ℝ≥0∞) (g : Fin (m+1) → H) : ℝ≥0∞ :=
  ∫⁻ u in simplex m, d.envelope B g u

def costG (B : H → ℝ≥0∞) (g : Fin (m+1) → H) : ℝ≥0∞ :=
  ∑ _ : ↥(choices m), d.cost B g

theorem costs {B : H → ℝ≥0∞} (h : Moment L a M B) (m : ℕ) :
    ∑' g : Fin (m+1) → H, d.costG B g ≤ ENNReal.ofReal (d.rate m) := by
  have h₁ : ∑' g : Fin (m+1) → H, d.costG B g =
      mass (m:=m) (fun g _ u => d.envelope B g u) := by
    simp only [mass,costG,cost,Finset.sum_const,Finset.card_univ,Fintype.card_coe]
  rw [h₁]
  unfold envelope
  rw [mass_mul _ ENNReal.ofReal_ne_top,rate,mul_assoc (d.D * d.D),
    ENNReal.ofReal_mul (mul_nonneg d.dpos.le d.dpos.le)]
  exact mul_le_mul' le_rfl (major_mass h d.hr d.hrn d.hz m)

theorem costG_ne_top {B : H → ℝ≥0∞} (h : Moment L a M B) (g : Fin (m+1) → H) :
    d.costG B g ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum (f:=fun j : Fin (m+1) → H => d.costG B j) g).trans (d.costs h m))

theorem costs_summable {B : H → ℝ≥0∞} (h : Moment L a M B) (m : ℕ) :
    Summable (fun g : Fin (m+1) → H => (d.costG B g).toReal) :=
  ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (d.costs h m))

theorem costs_tsum {B : H → ℝ≥0∞} (h : Moment L a M B) (m : ℕ) :
    ∑' g : Fin (m+1) → H, (d.costG B g).toReal ≤ d.rate m := by
  rw [← ENNReal.tsum_toReal_eq (d.costG_ne_top h)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (d.costs h m)).trans_eq
    (ENNReal.toReal_ofReal (d.rate_nonneg m))

variable {P : Piece} {x : Chart H} {t : Fin x.m → ℝ} {u : Fin m → ℝ}
  {J : Finset ℤ} {g : Fin (m+1) → H} {τ : I}

theorem kernel_length (hp : P.Long) (ht : t ∈ simplex x.m) (hu : u ∈ simplex m)
    (hne : d.kernel τ P x t g J u ≠ 0) :
    2 ≤ len (x.clock t u) 0 m ∧ len (x.clock t u) 0 m ≤ 9 := by
  have hh := x.track ht hu g
  refine ⟨le_of_not_gt fun h => hne ?_,hh.duration hu⟩
  simp only [kernel,Chart.entry,coeff,weighted,Piece.off hp (d.conn τ) (x.path g) hh.mono (Or.inl h),
    entry,zero_mul,Gr.zero_apply,mul_zero,zero_div]

theorem kernel_estimate (hp : P.Long) (ht : t ∈ simplex x.m)
    (hJ : J ∈ choices m) (hu : u ∈ simplex m) (B : H → ℝ≥0∞)
    (s : ℝ) (hs : d.kernel τ P x t g J u ≠ 0 →
      (d.conn τ).logZ (x.path g) 0 m (x.clock t u) - a * size L g ≤ s) :
    letters B g * ‖d.kernel τ P x t g J u‖ₑ ≤
      ENNReal.ofReal (Real.exp s * d.D) * major L a B d.n d.ρ d.ζ g u := by
  by_cases hne : d.kernel τ P x t g J u = 0
  · simp [hne]
  have h := d.kernel_length hp ht hu hne
  have hm : 0 < m := by
    by_contra! hm
    have he : len (x.clock t u) 0 m = 0 := by
      simp only [len,show m = 0 by omega,Nat.cast_zero,add_zero,sub_self]
    linarith [h.1]
  rw [← ofReal_norm,Real.norm_eq_abs]
  exact coeff_le P d.hr d.hrn d.hz d.dpos.le (d.estimates τ) hm
    (x.track ht hu g) hu x.old hJ B a s (hs hne)

theorem kernel_le (hp : P.Long) (ht : t ∈ simplex x.m)
    (hJ : J ∈ choices m) (hu : u ∈ simplex m) (B : H → ℝ≥0∞) (τ : I)
    (g : Fin (m+1) → H) :
    letters B g * ‖d.kernel τ P x t g J u‖ₑ ≤ d.envelope B g u := by
  refine d.kernel_estimate hp ht hJ hu B (d.γ*d.n/10) (fun _ => ?_)
  have h := x.track ht hu g
  exact (sub_le_self _ (mul_nonneg d.ha.le (Nat.cast_nonneg _))).trans
    (log_le d.A d.hγ h.tame h.mono (h.duration hu) τ)

theorem kernel_far (hp : P.Long) (ht : t ∈ simplex x.m) (hJ : J ∈ choices m)
    (hu : u ∈ simplex m) (B : H → ℝ≥0∞) (g : Fin (m+1) → H)
    (h : d.kernel 1 P x t g J u ≠ 0 →
      ¬Near d.A (x.clock t u) (x.path g) 0 (time u m) d.δ) :
    letters B g * ‖d.kernel 1 P x t g J u‖ₑ ≤ ENNReal.ofReal d.tiny * d.envelope B g u := by
  refine (d.kernel_estimate hp ht hJ hu B (-(999 * d.γ * d.n)) (fun he => ?_)).trans ?_
  · have hl := d.kernel_length hp ht hu he
    have hh := x.track ht hu g
    have h₀ : x.clock t u 0 + 2 ≤ x.clock t u m := by
      simp only [len,zero_add] at hl; linarith [hl.1]
    have h₁ : x.clock t u m ≤ x.clock t u 0 + 9 := by
      simp only [len,zero_add] at hl; linarith [hl.2]
    have h₂ := move_or_loss d.A d.hγ d.hd d.move hh.tame hh.mono h₀ h₁
    have h₃ : ¬Near d.A (x.clock t u) (x.path g) (x.clock t u 0) (x.clock t u m) d.δ := by
      rw [x.clock_zero,x.clock_nonneg t u (by omega)]
      exact h he
    rw [conn,show ((1 : I):ℝ) = 1 by rfl,Conn.scale_one]
    exact (sub_le_self _ (mul_nonneg d.ha.le (Nat.cast_nonneg _))).trans (h₂.resolve_left h₃)
  · rw [envelope,← mul_assoc,← ENNReal.ofReal_mul d.tpos.le,← mul_assoc d.tiny]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right d.noise d.dpos.le)) le_rfl

theorem kernel_tail (hp : P.Long) (ht : t ∈ simplex x.m) (hJ : J ∈ choices m)
    (hu : u ∈ simplex m) (B : H → ℝ≥0∞) (τ : I) (g : Fin (m+1) → H) {k : ℕ}
    (hk : k ≤ size L g) :
    letters B g * ‖d.kernel τ P x t g J u‖ₑ ≤
      ENNReal.ofReal (Real.exp (-a*k)) * d.envelope B g u := by
  refine (d.kernel_estimate hp ht hJ hu B (-a*k + d.γ*d.n/10) (fun _ => ?_)).trans_eq ?_
  · have h := x.track ht hu g
    have he := log_le d.A d.hγ h.tame h.mono (h.duration hu) τ
    unfold conn
    linarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ size L g by exact_mod_cast hk) d.ha.le]
  · rw [Real.exp_add,envelope,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_assoc]; rfl

end Scale
end Bost.An.Rows
