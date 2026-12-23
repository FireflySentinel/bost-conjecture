module

public import Bost.LocallyCompact.HaarTailBound
public import Bost.LocallyCompact.HaarPathKernel
public import Bost.LocallyCompact.HaarWeightedEntry

@[expose] public section

noncomputable section
open Bost.An Bost.An.Ops Bost.An.Kernel
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

variable {G : Type*} [Group G] {m : ℕ}

def tailWordForm (P : TailTerm) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : Gr ℝ :=
  P.form C (kernelLabels x u) (kernelTimes v t) m 0

def tailWordCoefficient (P : TailTerm) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (I J : Finset ℤ) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : ℝ :=
  Real.exp (C.logZ (kernelLabels x u) 0 m (kernelTimes v t)) * entry (tailWordForm P C x v u t) m I J

theorem tailWordForm_zero_of_short (P : TailTerm) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (hv : Monotone v) (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (h : (∑ j, (t j:ℝ)) < 2) : tailWordForm P C x v u t = 0 := by
  apply P.off C _ (kernelTimes_mono v hv t (by linarith))
  rw [kernelTimes_length]
  exact Or.inl h

theorem tailWordForm_atMost (P : TailTerm) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) : AtMost (m+4) (tailWordForm P C x v u t) :=
  Bost.An.Scalar.Frame.atMost_tailTerm P C _ _ (tame_kernelLabels x u) m 0

theorem abs_weightedTailWordCoefficient_le (P : TailTerm) (C : Conn G) (x : History G) (v : ℤ → ℝ)
    (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (I J : Finset ℤ)
    (hm : 0 < m) (hi : ∀ i ∈ I, i < 0) (hj : J ⊆ Finset.Ioo 0 (m:ℤ))
    {n ζ κ V V' gain B L : ℝ} (hn : 1 ≤ n) (hζ : 0 < ζ) (hκ : 0 < κ) (hB : 0 ≤ B)
    {a : ℝ} (hκa : 2*κ ≤ a) (hL : 0 ≤ L)
    (d : ℤ → ℝ) (hd : ∀ i, i ∈ I ∪ future m → 0 ≤ d i)
    (hpath : ∑ i ∈ I ∪ future m, d i ≤ V+L) (hfinal : V' ≤ L)
    (hq : C.logZ (kernelLabels x u) 0 m (kernelTimes v t) ≤ (κ/2)*(V+L)+gain)
    (hcoef : ∀ H, H ⊆ I ∪ future m →
      |tailWordForm P C x v u t H| ≤
        B*(ζ*n)^H.card*(1+(H.card:ℝ)/n)^((H.card:ℝ)/4)*(∏ i ∈ H, (1+d i))) :
    let D := 1+2/κ
    let B' := B*16*D^4*Real.exp gain
    |tailWordCoefficient P C x v I J u t * ((ζ*n)^J.card/(ζ*n)^I.card)*Real.exp (κ*(V'-V))| ≤
      B'*((32*D*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*L) := by
  dsimp only
  let D := 1+2/κ
  let B' := B*16*D^4*Real.exp gain
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hW : 0 ≤ (ζ*n)^J.card/(ζ*n)^I.card := by positivity
  have hJ : ((J.card+1:ℕ):ℝ) ≤ 2^m := by
    have hc := Finset.card_le_card hj
    rw [Int.card_Ioo] at hc
    exact_mod_cast (show J.card+1 ≤ 2^m by have := Nat.lt_two_pow_self (n := m); omega)
  have h := degreeWeighted_entry_le_of_degree (tailWordForm P C x v u t) m 4 I J hm hi hj
    hn hζ hκ hB d hd hpath hfinal hq (tailWordForm_atMost P C x v u t)
    (by norm_num : (0:ℝ) ≤ 16) (fun _ hk => degree_factor_four_le hn hk) hcoef
  rw [tailWordCoefficient,abs_mul,abs_mul,abs_mul,abs_of_nonneg hW,
    abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (Real.exp_nonneg _)]
  refine (le_of_eq (by ring)).trans (h.trans ?_)
  have hexp : Real.exp ((2*κ)*L) ≤ Real.exp (a*L) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκa hL)
  calc
    _ ≤ (2:ℝ)^m*(B*16*D^4)*((16*D*ζ)*n*(1+(m:ℝ)/n)^(1/4:ℝ))^m*Real.exp (a*L)*Real.exp gain := by gcongr
    _ = _ := by
      simp only [mul_pow]
      rw [show (32:ℝ) = 2*16 by norm_num,mul_pow]
      ring

end Bost.LocallyCompact.HaarWords
