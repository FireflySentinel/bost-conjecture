module

public import Bost.LocallyCompact.HaarKernelBound
public import Bost.An.Scalar.Uniform

@[expose] public section

noncomputable section
open Set Filter
open scoped NNReal

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Gr Bost.An.Scalar

theorem abs_residualWordForm_le_of_auxiliary {G : Type*} [Group G]
    (k : ResidualKind) (C : Conn G) (x : History G) (v₀ : ℤ → ℝ) (hv₀ : Monotone v₀)
    {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal) (hT : (∑ j, (t j:ℝ)) ≤ 9)
    (n ζ B M U : ℝ) (hn : 0 < n) (hζ : 0 < ζ) (hscale : 1 ≤ ζ*n) (hB : 0 ≤ B)
    (hsmall : B ≤ ζ^2*n*Real.sqrt n) (d : ℤ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hβ : ∀ s i, |C.beta (kernelTimes v₀ t) (kernelLabels x u) s i| ≤ B)
    (hΩ : ∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Icc 0 9) → I.card = 2*ss.length →
      |(ss.map fun s => twoForm (C.M (kernelTimes v₀ t) (kernelLabels x u) s)).prod I| ≤
        haarExteriorWeight n ζ d I)
    (haux : ∀ s i j l, |C.a (kernelTimes v₀ t) (kernelLabels x u) s i| ≤ M ∧
      |Conn.pd (fun v => C.M v (kernelLabels x u) s i j) l (kernelTimes v₀ t)| ≤ 4*M ∧
      |Conn.pd (fun v => C.beta v (kernelLabels x u) s i) l (kernelTimes v₀ t)| ≤ 4*M)
    (hcut : ∀ s, 2*|deriv Kernel.cut s| ≤ U) (I : Finset ℤ) :
    let P := max 1 (max U (max (36*M) (18*B)))
    |residualWordForm k C x v₀ u t I| ≤
      (256:ℝ)^(m+1)*(Real.exp ((9*B/(ζ*n))^2/2)*P*Real.exp ((9*B/(ζ*n))^2/2))^3 *
        haarExteriorWeight n (64*ζ) d I := by
  dsimp only
  let P := max 1 (max U (max (36*M) (18*B)))
  have hP : 1 ≤ P := le_max_left _ _
  have hPU : U ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have hPM : 36*M ≤ P := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hPB : 18*B ≤ P := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM : 0 ≤ M := (abs_nonneg _).trans (haux 0 0 0 0).1
  have hP₁ : 4*M ≤ P/9 := by linarith
  have hP₂ : M ≤ P/2 := by linarith
  exact abs_residualWordForm_le k C x v₀ hv₀ u t hT n ζ B P hn hζ hscale hB hP
    hsmall d hd hβ hΩ (fun l s i j => (haux s i j l).2.1.trans hP₁)
    (fun l s i => (haux s i i l).2.2.trans hP₁)
    (fun s i => (haux s i i i).1.trans hP₂) (by linarith) (fun s => (hcut s).trans hPU) I

private theorem eventually_rpow_le_linear (C : ℝ) {η ε : ℝ} (hη : η < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^η ≤ ε*n := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hη)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (C/ε),eventually_gt_atTop 0] with n hn hnNat
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hnNat
  have hC : C ≤ ε*(n:ℝ)^(1-η) := by
    have h' := (div_le_iff₀ hε).1 hn
    simpa only [Function.comp_apply, mul_comm] using h'
  calc _ ≤ (ε*(n:ℝ)^(1-η))*(n:ℝ)^η := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = ε*n := by rw [mul_assoc, ← Real.rpow_add hn₀, sub_add_cancel, Real.rpow_one]

theorem eventually_residualAuxiliary_le_rpow (Cb Cm U : ℝ) (e : ℕ) {ζ γ ν : ℝ}
    (hν : ν < 1/2)
    (_ : 0 ≤ Cb) (hζ : 0 < ζ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ B M : ℝ, 0 ≤ B → B ≤ Cb*(n:ℝ)^(1+ν) → M ≤ Cm*(n:ℝ)^e →
      let P := max 1 (max U (max (36*M) (18*B)))
      let E := Real.exp ((9*B/(ζ*n))^2/2)
      (E*P*E)^3 ≤ Real.exp (γ*n) := by
  let ε := γ/9
  have hε : 0 < ε := by positivity
  let C₀ := (9*Cb/ζ)^2/2
  filter_upwards [eventually_ge_atTop 1, eventually_power (36*Cm) (e:ℝ) hε,
    eventually_power (18*Cb) (1+ν) hε, eventually_power U 0 hε, eventually_rpow_le_linear C₀ (η := ν*2) (by linarith) hε] with n hn hM hB hU hE
  intro B M hB₀ hBn hMn
  dsimp only
  let F := Real.exp (ε*n)
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn₁
  have hP : max 1 (max U (max (36*M) (18*B))) ≤ F := by
    refine max_le (Real.one_le_exp (by positivity)) (max_le (by simpa using hU) (max_le ?_ ?_))
    · exact (mul_le_mul_of_nonneg_left hMn (by norm_num : (0:ℝ) ≤ 36)).trans
        (by simpa only [mul_assoc,Real.rpow_natCast] using hM)
    · exact (mul_le_mul_of_nonneg_left hBn (by norm_num : (0:ℝ) ≤ 18)).trans
        (by simpa only [mul_assoc] using hB)
  have he : Real.exp ((9*B/(ζ*n))^2/2) ≤ F := by
    refine Real.exp_le_exp.mpr ?_
    have hs : 9*B/(ζ*n) ≤ 9*(Cb*(n:ℝ)^(1+ν))/(ζ*n) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBn (by norm_num)) (by positivity)
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) (by norm_num)).trans ?_
    have heq : (9*(Cb*(n:ℝ)^(1+ν))/(ζ*n))^2/2 = C₀*(n:ℝ)^(ν*2) := by
      have hpow : (n:ℝ)^(1+ν)/(n:ℝ) = (n:ℝ)^ν := by
        conv_lhs => rhs; rw [← Real.rpow_one (n:ℝ)]
        rw [← Real.rpow_sub hn₀]
        congr 1
        ring
      calc
        _ = (9*Cb/ζ)^2*((n:ℝ)^(1+ν)/(n:ℝ))^2/2 := by
          field_simp [hn₀.ne',hζ.ne']
        _ = _ := by rw [hpow,← Real.rpow_mul_natCast hn₀.le]; norm_num only [Nat.cast_ofNat]; unfold C₀; ring
    exact heq.le.trans hE
  calc
    _ ≤ (F*F*F)^3 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul (mul_le_mul he hP (by positivity) (Real.exp_nonneg _)) he (Real.exp_nonneg _) (by positivity)) 3
    _ = Real.exp (γ*n) := by
      simp only [F,← Real.exp_add,← Real.exp_nat_mul]
      congr 1
      unfold ε
      ring

theorem eventually_residualAuxiliary_le (Cb Cm U : ℝ) (e : ℕ) {ζ γ : ℝ}
    (hCb : 0 ≤ Cb) (hζ : 0 < ζ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ B M : ℝ, 0 ≤ B → B ≤ Cb*(n:ℝ)^(9/8:ℝ) → M ≤ Cm*(n:ℝ)^e →
      let P := max 1 (max U (max (36*M) (18*B)))
      let E := Real.exp ((9*B/(ζ*n))^2/2)
      (E*P*E)^3 ≤ Real.exp (γ*n) := by
  have h := eventually_residualAuxiliary_le_rpow Cb Cm U e (ν := 1/8) (by norm_num) hCb hζ hγ
  simpa only [show (1:ℝ)+1/8 = 9/8 by norm_num] using h

theorem eventually_residualWordForm_le_rpow {G : Type*} [Group G]
    (Cb Cm U : ℝ) (e : ℕ) {ζ γ ν : ℝ} (hν : ν < 1/2) (hCb : 0 ≤ Cb) (hζ : 0 < ζ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ), Monotone v →
      ∀ {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal), (∑ j, (t j:ℝ)) ≤ 9 →
      ∀ (B M : ℝ), 0 ≤ B → B ≤ Cb*(n:ℝ)^(1+ν) → M ≤ Cm*(n:ℝ)^e →
      ∀ (d : ℤ → ℝ), (∀ i, 0 ≤ d i) →
      (∀ s i, |C.beta (kernelTimes v t) (kernelLabels x u) s i| ≤ B) →
      (∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Icc 0 9) → I.card = 2*ss.length →
        |(ss.map fun s => twoForm (C.M (kernelTimes v t) (kernelLabels x u) s)).prod I| ≤
          haarExteriorWeight n ζ d I) →
      (∀ s i j l, |C.a (kernelTimes v t) (kernelLabels x u) s i| ≤ M ∧
        |Conn.pd (fun v' => C.M v' (kernelLabels x u) s i j) l (kernelTimes v t)| ≤ 4*M ∧
        |Conn.pd (fun v' => C.beta v' (kernelLabels x u) s i) l (kernelTimes v t)| ≤ 4*M) →
      (∀ s, 2*|deriv Kernel.cut s| ≤ U) → ∀ I : Finset ℤ,
      |residualWordForm k C x v u t I| ≤ (256:ℝ)^(m+1)*Real.exp (γ*n)*haarExteriorWeight n (64*ζ) d I := by
  have hN := (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1/ζ))
  have hB := ((tendsto_rpow_atTop (sub_pos.2 hν)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (Cb/ζ^2))
  filter_upwards [eventually_ge_atTop 1,hN,hB,eventually_residualAuxiliary_le_rpow Cb Cm U e hν hCb hζ hγ]
    with n hn hnζ hnB haux
  intro k C x v hv m u t ht B M hB₀ hBn hMn d hd hβ hΩ hgrad hcut I
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hscale : 1 ≤ ζ*(n:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hζ).mp hnζ
  have hB' : Cb ≤ ζ^2*(n:ℝ)^(1/2-ν) := by
    have h : Cb ≤ (n:ℝ)^(1/2-ν) * ζ^2 := (div_le_iff₀ (sq_pos_of_pos hζ)).mp hnB
    rw [mul_comm]
    exact h
  have hpow : (n:ℝ)^(1/2-ν)*(n:ℝ)^(1+ν) = (n:ℝ)*Real.sqrt n := by
    rw [← Real.rpow_add hn₀,show (1/2-ν)+(1+ν) = 1+1/2 by ring,
      Real.rpow_add hn₀,Real.rpow_one,Real.sqrt_eq_rpow]
  have hsmall : B ≤ ζ^2*(n:ℝ)*Real.sqrt n := by
    refine hBn.trans ((mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg hn₀.le _)).trans_eq ?_)
    rw [mul_assoc,hpow,← mul_assoc]
  have he := abs_residualWordForm_le_of_auxiliary k C x v hv u t ht n ζ B M U hn₀ hζ hscale hB₀
    hsmall d hd hβ hΩ hgrad hcut I
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (haux B M hB₀ hBn hMn) (by positivity))
    (haarExteriorWeight_nonneg hn₀.le (by positivity) d hd I))

theorem eventually_residualWordForm_le {G : Type*} [Group G]
    (Cb Cm U : ℝ) (e : ℕ) {ζ γ : ℝ} (hCb : 0 ≤ Cb) (hζ : 0 < ζ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ResidualKind) (C : Conn G) (x : History G) (v : ℤ → ℝ), Monotone v →
      ∀ {m : ℕ} (u : Fin (m+1) → HaarLabel G) (t : Fin m → NNReal), (∑ j, (t j:ℝ)) ≤ 9 →
      ∀ (B M : ℝ), 0 ≤ B → B ≤ Cb*(n:ℝ)^(9/8:ℝ) → M ≤ Cm*(n:ℝ)^e →
      ∀ (d : ℤ → ℝ), (∀ i, 0 ≤ d i) →
      (∀ s i, |C.beta (kernelTimes v t) (kernelLabels x u) s i| ≤ B) →
      (∀ (ss : List ℝ) (I : Finset ℤ), (∀ s ∈ ss, s ∈ Icc 0 9) → I.card = 2*ss.length →
        |(ss.map fun s => twoForm (C.M (kernelTimes v t) (kernelLabels x u) s)).prod I| ≤
          haarExteriorWeight n ζ d I) →
      (∀ s i j l, |C.a (kernelTimes v t) (kernelLabels x u) s i| ≤ M ∧
        |Conn.pd (fun v' => C.M v' (kernelLabels x u) s i j) l (kernelTimes v t)| ≤ 4*M ∧
        |Conn.pd (fun v' => C.beta v' (kernelLabels x u) s i) l (kernelTimes v t)| ≤ 4*M) →
      (∀ s, 2*|deriv Kernel.cut s| ≤ U) → ∀ I : Finset ℤ,
      |residualWordForm k C x v u t I| ≤ (256:ℝ)^(m+1)*Real.exp (γ*n)*haarExteriorWeight n (64*ζ) d I := by
  have h := eventually_residualWordForm_le_rpow (G := G) Cb Cm U e (ν := 1/8) (by norm_num) hCb hζ hγ
  simpa only [show (1:ℝ)+1/8 = 9/8 by norm_num] using h

end Bost.LocallyCompact.HaarWords
