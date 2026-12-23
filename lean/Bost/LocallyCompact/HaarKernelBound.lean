module

public import Bost.LocallyCompact.HaarCoefficientBound
public import Bost.LocallyCompact.HaarPathKernel
public import Bost.LocallyCompact.HaarTailWeighted
public import Bost.An.Scalar.Kernel

@[expose] public section

noncomputable section
open Set
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.An.Gr Bost.An.Scalar

variable {G : Type*} [Group G]

private def haarDegreeWeight (n ζ : ℝ) (k : ℕ) : ℝ :=
  ζ*n*(1+(k:ℝ)/n)^(1/4:ℝ)

private theorem haarDegreeWeight_pow {n ζ : ℝ} (hn : 0 < n) (k : ℕ) :
    (haarDegreeWeight n ζ k)^k = (ζ*n)^k*(1+(k:ℝ)/n)^((k:ℝ)/4) := by
  unfold haarDegreeWeight
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  congr 2
  ring

private theorem haarDegreeWeight_nonneg {n ζ : ℝ} (hn : 0 < n) (hζ : 0 ≤ ζ) (k : ℕ) :
    0 ≤ haarDegreeWeight n ζ k := by unfold haarDegreeWeight; positivity

private theorem haarDegreeWeight_mono {n ζ : ℝ} (hn : 0 < n) (hζ : 0 ≤ ζ) :
    Monotone (haarDegreeWeight n ζ) := by
  intro i j h
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hζ hn.le)
  exact Real.rpow_le_rpow (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hn.le) 1) (by norm_num)

private def haarFrame (C : Conn G) (b : ℤ → G) (v : ℤ → ℝ) (hb : Tame b) (hv : Monotone v)
    (n ζ B P s₀ : ℝ) (hn : 0 < n) (hζ : 0 < ζ) (hscale : 1 ≤ ζ*n) (hB : 0 ≤ B) (hP : 1 ≤ P)
    (hsmall : B ≤ ζ^2*n*Real.sqrt n) (d : ℤ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hβ : ∀ s i, |C.beta v b s i| ≤ B)
    (hΩ : ∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Icc s₀ (s₀+9)) → I.card = 2*ss.length →
      |(ss.map fun s => twoForm (C.M v b s)).prod I| ≤ haarExteriorWeight n ζ d I) : Frame G where
  C := C
  b := b
  v := v
  tame := hb
  mono := hv
  degreeWeight := haarDegreeWeight n ζ
  cutWeight I := ∏ i ∈ I, (1+d i)
  B := B
  P := P
  E := Real.exp ((9*B/(ζ*n))^2/2)
  start := s₀
  degree_nonneg := haarDegreeWeight_nonneg hn hζ.le
  degree_mono := haarDegreeWeight_mono hn hζ.le
  degree_one := by
    exact hscale.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)))
  cut_one I := Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hd i)
  cut_empty := by simp
  cut_mul {I J} hJ := le_of_eq (by rw [mul_comm,Finset.prod_sdiff hJ])
  hB := hB
  hP := hP
  hE := Real.one_le_exp (by positivity)
  short k hk := by
    rw [haarDegreeWeight_pow hn]
    have he : 9*B/Real.sqrt k = (9*B/(ζ*n)/Real.sqrt k)*(ζ*n) := by
      field_simp [(mul_pos hζ hn).ne']
    rw [he,mul_pow]
    refine (mul_le_mul_of_nonneg_right (shortCoefficient_growth_le (by positivity) hk) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity))
  pulse k _ := by rw [haarDegreeWeight_pow hn]; exact pulseCoefficient_growth_le hn hζ.le hB hsmall k
  beta := hβ
  curv ss I hs hI := by rw [haarDegreeWeight_pow hn]; exact hΩ ss I hs hI

theorem abs_residualWordForm_le (k : ResidualKind) (C : Conn G) (x : History G) (v₀ : ℤ → ℝ)
    (hv₀ : Monotone v₀) {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hT : (∑ j, (t j:ℝ)) ≤ 9)
    (n ζ B P : ℝ) (hn : 0 < n) (hζ : 0 < ζ) (hscale : 1 ≤ ζ*n) (hB : 0 ≤ B) (hP : 1 ≤ P)
    (hsmall : B ≤ ζ^2*n*Real.sqrt n) (d : ℤ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hβ : ∀ s i, |C.beta (kernelTimes v₀ t) (kernelLabels x u) s i| ≤ B)
    (hΩ : ∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Icc 0 9) → I.card = 2*ss.length →
      |(ss.map fun s => twoForm (C.M (kernelTimes v₀ t) (kernelLabels x u) s)).prod I| ≤ haarExteriorWeight n ζ d I)
    (hM' : ∀ j s i l,
      |Conn.pd (fun v => C.M v (kernelLabels x u) s i l) j (kernelTimes v₀ t)| ≤ P/9)
    (hβ' : ∀ j s i, |Conn.pd (fun v => C.beta v (kernelLabels x u) s i) j (kernelTimes v₀ t)| ≤ P/9)
    (ha : ∀ s i, |C.a (kernelTimes v₀ t) (kernelLabels x u) s i| ≤ P/2)
    (hPB : 9*B ≤ P/2) (hcut : ∀ s, 2*|deriv cut s| ≤ P) (I : Finset ℤ) :
    |residualWordForm k C x v₀ u t I| ≤
      (256:ℝ)^(m+1)*(Real.exp ((9*B/(ζ*n))^2/2)*P*Real.exp ((9*B/(ζ*n))^2/2))^3 *
        haarExteriorWeight n (64*ζ) d I := by
  let b := kernelLabels x u
  let v := kernelTimes v₀ t
  have hz : v 0 = 0 := by simp [v,kernelTimes,Bost.An.Rows.extendT]
  have hΩ' : ∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Icc (0:ℝ) (0+9)) → I.card = 2*ss.length →
      |(ss.map fun s => twoForm (C.M v b s)).prod I| ≤ haarExteriorWeight n ζ d I := by simpa only [zero_add] using hΩ
  let F := haarFrame C b v (tame_kernelLabels x u) (kernelTimes_mono v₀ hv₀ t hT) n ζ B P 0 hn hζ hscale hB hP
    hsmall d hd hβ hΩ'
  have haux : F.Auxiliary := ⟨hM',hβ',ha,hPB,hcut⟩
  have hW : F.Within 0 m := by
    refine ⟨by simp [F,haarFrame,hz],?_⟩
    change v (0+(m:ℤ)) ≤ 0+9
    have hlen : len v 0 m ≤ 9 := (kernelTimes_length v₀ t).trans_le hT
    simpa only [len,hz,sub_zero,zero_add] using hlen
  have hw : F.w 64 I = haarExteriorWeight n (64*ζ) d I := by
    change ((64:ℝ)*haarDegreeWeight n ζ I.card)^I.card * _ = _
    rw [show (64:ℝ)*haarDegreeWeight n ζ I.card = haarDegreeWeight n (64*ζ) I.card by
      simp only [haarDegreeWeight,mul_assoc],haarDegreeWeight_pow hn]
    rfl
  cases k with
  | even =>
    have h := (Frame.bound_R haux hW).le I
    rw [hw] at h
    change |R F.C F.b F.v m 0 I| ≤ (256:ℝ)^(m+1)*F.loss^3*haarExteriorWeight n (64*ζ) d I
    exact h
  | odd =>
    have h := (Frame.bound_S haux hW).le I
    rw [hw] at h
    change |S F.C F.b F.v m 0 I| ≤ (256:ℝ)^(m+1)*F.loss^3*haarExteriorWeight n (64*ζ) d I
    exact h

theorem abs_tailWordForm_le (k : TailTerm) (C : Conn G) (x : History G) (v₀ : ℤ → ℝ)
    (hv₀ : Monotone v₀) {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal)
    (hT : (∑ j, (t j:ℝ)) ≤ 9)
    (n ζ B P : ℝ) (hn : 0 < n) (hζ : 0 < ζ) (hscale : 1 ≤ ζ*n) (hB : 0 ≤ B) (hP : 1 ≤ P)
    (hsmall : B ≤ ζ^2*n*Real.sqrt n) (d : ℤ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hβ : ∀ s i, |C.beta (kernelTimes v₀ t) (kernelLabels x u) s i| ≤ B)
    (hΩ : ∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Icc 0 9) → I.card = 2*ss.length →
      |(ss.map fun s => twoForm (C.M (kernelTimes v₀ t) (kernelLabels x u) s)).prod I| ≤ haarExteriorWeight n ζ d I)
    (hM' : ∀ j s i l,
      |Conn.pd (fun v => C.M v (kernelLabels x u) s i l) j (kernelTimes v₀ t)| ≤ P/9)
    (hβ' : ∀ j s i, |Conn.pd (fun v => C.beta v (kernelLabels x u) s i) j (kernelTimes v₀ t)| ≤ P/9)
    (ha : ∀ s i, |C.a (kernelTimes v₀ t) (kernelLabels x u) s i| ≤ P/2)
    (hPB : 9*B ≤ P/2) (hcut : ∀ s, 2*|deriv cut s| ≤ P) (I : Finset ℤ) :
    |tailWordForm k C x v₀ u t I| ≤
      (32768:ℝ)^(m+1)*(Real.exp ((9*B/(ζ*n))^2/2)*P*Real.exp ((9*B/(ζ*n))^2/2))^3 *
        haarExteriorWeight n (64*ζ) d I := by
  let b := kernelLabels x u
  let v := kernelTimes v₀ t
  have hz : v 0 = 0 := by simp [v,kernelTimes,Bost.An.Rows.extendT]
  have hΩ' : ∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Icc (0:ℝ) (0+9)) → I.card = 2*ss.length →
      |(ss.map fun s => twoForm (C.M v b s)).prod I| ≤ haarExteriorWeight n ζ d I := by simpa only [zero_add] using hΩ
  let F := haarFrame C b v (tame_kernelLabels x u) (kernelTimes_mono v₀ hv₀ t hT) n ζ B P 0 hn hζ hscale hB hP
    hsmall d hd hβ hΩ'
  have haux : F.Auxiliary := ⟨hM',hβ',ha,hPB,hcut⟩
  have hW : F.Within 0 m := by
    refine ⟨by simp [F,haarFrame,hz],?_⟩
    change v (0+(m:ℤ)) ≤ 0+9
    have hlen : len v 0 m ≤ 9 := (kernelTimes_length v₀ t).trans_le hT
    simpa only [len,hz,sub_zero,zero_add] using hlen
  have hw : F.w 64 I = haarExteriorWeight n (64*ζ) d I := by
    change ((64:ℝ)*haarDegreeWeight n ζ I.card)^I.card * _ = _
    rw [show (64:ℝ)*haarDegreeWeight n ζ I.card = haarDegreeWeight n (64*ζ) I.card by
      simp only [haarDegreeWeight,mul_assoc],haarDegreeWeight_pow hn]
    rfl
  have h := (Frame.bound_tailTerm k haux hW).le I
  rw [hw] at h
  exact h

end Bost.LocallyCompact.HaarWords
