import Bost.Loc.Step

/-! # Propagation through a sequence of localised Bott operators -/

open scoped Matrix.Norms.Operator
noncomputable section

namespace Bost
namespace Loc

variable {G : Type*} [Group G] {ι : Type*} {𝕜 : Type*} [RCLike 𝕜]
    (m : ℕ) (L : ℝ) (t : ℕ → ℝ)

def active (n : ℕ) (x : EFin G) : Prop :=
  ∀ k < n, |L * gap m k x - t k| ≤ 2

def rel (n : ℕ) (l : ι → EFin G) (e : ℝ) (i : ι) (g : G) (j : ι) : Prop :=
  dist1 (l i) (g • l j) ≤ e ∧ (l i = g • l j ∨ active m L t n (l i))

theorem rel_family (n : ℕ) (l : ι → EFin G) : RelF (rel m L t n l) where
  refl := by intro e i he; simp [rel, he]
  comp := by
    intro e d i j k g h he hd hij hjk
    constructor
    · rw [mul_smul]
      refine (dist1_triangle _ (g • l j) _).trans (add_le_add hij.1 ?_)
      rw [dist1_smul]; exact hjk.1
    · rcases hij.2 with h1 | h1
      · rw [h1, mul_smul]
        rcases hjk.2 with h2 | h2
        · exact Or.inl (by rw [h2])
        · right; intro a ha; rw [gap_smul]; exact h2 a ha
      · exact Or.inr h1

def χ (n : ℕ) (x : EFin G) : ℝ := ramp (L * gap m n x - t n)

variable {m L t}
theorem inactive {n : ℕ} {x y : EFin G} (hL : 0 ≤ L)
    (hd : L * dist1 x y ≤ 1 / 2) (hx : ¬ |L * gap m n x - t n| ≤ 1) :
    (χ m L t n x = 0 ∨ χ m L t n x = 1) ∧ χ m L t n y = χ m L t n x := by
  have ha := abs_le.mp (abs_gap_sub_le m n x y)
  have hl := mul_le_mul_of_nonneg_left ha.1 hL
  have hr := mul_le_mul_of_nonneg_left ha.2 hL
  rw [abs_le, not_and_or] at hx
  unfold χ
  rcases hx with hx | hx
  · rw [ramp_of_le (show L * gap m n x - t n ≤ -(1 / 2) by linarith),
      ramp_of_le (by linarith)]; simp
  · rw [ramp_of_ge (show 1 / 2 ≤ L * gap m n x - t n by linarith),
      ramp_of_ge (by linarith)]; simp

theorem rel_ctrl {l : ι → EFin G} {e : ℝ} (hL : 32 / winW m ≤ L)
    (he : e ≤ winW m / 8) (hl : ∀ i, (l i).1.support.ncard ≤ m)
    {P : Matrix ι ι (Ell1 G 𝕜)} (hP : Supp (rel m L t (m + 1) l e) P) :
    Ctrl (fun i => newLab m L t (l i)) P := by
  intro i j g h
  rw [smul_newLab]
  obtain ⟨hd,hh | ha⟩ := hP i j g h
  · exact congrArg (newLab m L t) hh
  · exact newLab_congr hL (hl i) (hd.trans he) fun k hk =>
      (ha k (Nat.lt_succ_iff.mpr hk)).trans (by norm_num)

end Loc
end Bost
