import Bost.An.Conn.DirectSum

/-! # Summing the column and kernel energies -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {b : ℤ → H} {v : ℤ → ℝ} {n : ℕ} {ζ ε : ℝ}

def Fix.lagC (f : Fix) := 4 * (Cmu 1)^2 * f.colC * ∑' j, decay j

namespace Par

def κ : ℝ := √(121 + ∑' j, lagHS j)

theorem κ_nonneg : 0 ≤ κ := Real.sqrt_nonneg _

theorem totalHS (l : ℕ) : 121 + ∑ j ∈ Finset.range l, lagHS j ≤ κ^2 := by
  have hs : Summable lagHS := by
    have h := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (show Function.Injective (fun i : ℕ => i+1) from Nat.succ_injective)).mul_left (4:ℝ)
    exact h.congr fun j => by simp [lagHS,add_comm,div_eq_mul_inv]
  have he (j : ℕ) : 0 ≤ lagHS j := by unfold lagHS; positivity
  rw [κ,Real.sq_sqrt (add_nonneg (by norm_num) (tsum_nonneg he))]
  exact add_le_add le_rfl (hs.sum_le_tsum _ (fun j _ => he j))

theorem totalCol (hn : p.Adm n) (h₁ : f.lagC*(p.R:ℝ)^(-(1/8):ℝ) ≤ ε^2/2)
    (h₂ : p.trC*(n:ℝ)^(-(3/8):ℝ) ≤ ε^2/2) (b : ℤ → H) (i : ℤ) :
    p.trC*(n:ℝ)^(9/8:ℝ) + ∑ j ∈ Finset.range (p.lev n), p.lagEnergy n b j i ≤
      (ε * (n:ℝ)^(3/4:ℝ) * ell L b i)^2 := by
  have h : (0:ℝ) < n := by exact_mod_cast hn.pos
  have h₃ : 1 ≤ (ell L b i)^2 := one_le_pow₀ (one_le_ell L b i)
  let Z := (n:ℝ)^(3/2:ℝ)*(ell L b i)^2
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hh : p.trC*(n:ℝ)^(9/8:ℝ) ≤ ε^2/2*Z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)^(3/2:ℝ)) h₃) (by positivity))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₂ (by positivity))
    rw [mul_assoc,← Real.rpow_add h]
    norm_num
  have he : ∑ j ∈ Finset.range (p.lev n), p.lagEnergy n b j i ≤ ε^2/2*Z := by
    simp only [lagEnergy,← Finset.mul_sum]
    have hf := decay_sum.sum_le_tsum (Finset.range (p.lev n))
      (fun j _ => by unfold decay; positivity)
    refine le_trans (mul_le_mul_of_nonneg_left hf (by unfold Fix.colC; positivity)) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₁ hz)
    unfold Fix.lagC Z
    ring
  refine (add_le_add hh he).trans (le_of_eq ?_)
  unfold Z
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast h.le]
  norm_num
  ring

def layers {X : Type} (l : ℕ) (x : X) (g : ℕ → X) : Option (Fin l) → X
  | none => x
  | some i => g i

theorem sum_layers {X : Type} (l : ℕ) (x : X) (g : ℕ → X) (F : X → ℝ) :
    ∑ a, F (layers l x g a) = F x + ∑ j ∈ Finset.range l, F (g j) := by
  rw [Fintype.sum_option,← Fin.sum_univ_eq_sum_range]; rfl

theorem Adm.curv (hn : p.Adm n) (hε : 0 ≤ ε)
    (h₁ : f.lagC*(p.R:ℝ)^(-(1/8):ℝ) ≤ ε^2/2)
    (h₂ : p.trC*(n:ℝ)^(-(3/8):ℝ) ≤ ε^2/2)
    (hz : (κ+1) * (ε + √2 * (p.R:ℝ)^(-(1/4):ℝ)) ≤ ζ) : hn.Curv ζ := by
  intro v b s₀ ss I hb hv hs hI
  refine hn.directSum hv ss I hs hI
    (layers (p.lev n) (fun _ => p.trC*(n:ℝ)^(9/8:ℝ)) (p.lagEnergy n b))
    (layers (p.lev n) 121 lagHS) (layers (p.lev n) (p.trMat n b v) (p.lagMat n b v))
    ?_ hε ?_ κ_nonneg ?_ ?_ hz
  · rintro (_|j)
    · exact hn.trRep hb hv s₀
    · exact hn.lagRep hb hv j.isLt _
  · intro i
    exact (sum_layers _ _ _ (fun g : ℤ → ℝ => g i)).le.trans (totalCol hn h₁ h₂ b i)
  · exact (sum_layers _ _ _ id).le.trans (totalHS _)
  · intro s i j
    rw [hn.M hb,coM,ite_eq_left hb,sum_layers _ _ _ (fun g : ℝ → ℤ → ℤ → ℝ => g s i j)]
    simp only [trMat,lagMat,endE,← Finset.mul_sum]
    ring

end Par
end Bost.An.Cn
