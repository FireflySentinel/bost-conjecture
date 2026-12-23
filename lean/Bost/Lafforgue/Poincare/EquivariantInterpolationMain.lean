module

public import Bost.Lafforgue.Poincare.EquivariantHatSteps
public import Bost.Lafforgue.Poincare.EquivariantStepDensity

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem shellPair_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (A : C.ShellSteps ι) (B : C.ShellSteps κ)
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)) (x : Option ι → ℂ) (y : Option κ → ℂ) :
    C.hatPair (B.hatStep (-s) q y) (T (A.hatStep s p x)) =
      ∑ i, ∑ j, C.hatPair (B.hatAtom (-s) q j) (T (A.hatAtom s p i))*x i*y j := by
  rw [A.hatAtom_sum]
  change C.hatPairCLM (B.hatStep (-s) q y) (T (∑ i,x i • A.hatAtom s p i)) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [T.map_smul,C.hatPairCLM_apply,C.hatPair_smul_right,B.hatAtom_sum]
  have he : C.hatPair (∑ j,y j • B.hatAtom (-s) q j) (T (A.hatAtom s p i)) =
      ∑ j,y j*C.hatPair (B.hatAtom (-s) q j) (T (A.hatAtom s p i)) := by
    change C.hatPairLeftLin (T (A.hatAtom s p i)) (∑ j,y j • B.hatAtom (-s) q j) = _
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem shellPair_atom_compat {ι κ : Type*} [Fintype ι] [Fintype κ] (A : C.ShellSteps ι) (B : C.ShellSteps κ)
    {s t : ℝ} {p q r u : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ u)]
    (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (T' : (ℂ × C.wLp t r) →L[ℂ] (ℂ × C.wLp t r))
    (F : ℂ × C.Amb → ℂ × C.Amb)
    (hT : ∀ x, C.hatEmbed s p (T x) = F (C.hatEmbed s p x))
    (hT' : ∀ x, C.hatEmbed t r (T' x) = F (C.hatEmbed t r x))
    (i : Option ι) (j : Option κ) :
    C.hatPair (B.hatAtom (-s) q j) (T (A.hatAtom s p i)) =
      C.hatPair (B.hatAtom (-t) u j) (T' (A.hatAtom t r i)) := by
  rw [C.hatPair_eq_pairHat,C.hatPair_eq_pairHat,hT,hT',A.hatAtom_embed_independent s t p r i,B.hatAtom_embed_independent (-s) (-t) q u j]

theorem hatPair_swap {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (x : ℂ × C.wLp s p) (y : ℂ × C.wLp (-s) q) :
    C.hatPair y x = x.1*y.1 + ∫ z, Lam.bil V ((x.2 : C.Amb) z) ((y.2 : C.Amb) z) ∂C.vol := by
  unfold hatPair
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (.of_forall fun z => Lam.bil_comm _ _ _)

theorem shellPair_interpolation_bound {s s₀ s₁ : ℝ} {p p₀ p₁ q q₀ q₁ : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    [p.HolderConjugate q] [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁]
    (hpt : p ≠ ∞) (hpt₀ : p₀ ≠ ∞) (hpt₁ : p₁ ≠ ∞) (hqt : q ≠ ∞) (hqt₀ : q₀ ≠ ∞) (hqt₁ : q₁ ≠ ∞)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hsθ : (1-θ)*s₀+θ*s₁=s)
    (hpθ : (1-θ)*(p.toReal/p₀.toReal)+θ*(p.toReal/p₁.toReal)=1)
    (hqθ : (1-θ)*(q.toReal/q₀.toReal)+θ*(q.toReal/q₁.toReal)=1)
    (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (T₀ : (ℂ × C.wLp s₀ p₀) →L[ℂ] (ℂ × C.wLp s₀ p₀))
    (T₁ : (ℂ × C.wLp s₁ p₁) →L[ℂ] (ℂ × C.wLp s₁ p₁))
    (F : ℂ × C.Amb → ℂ × C.Amb)
    (hT : ∀ x, C.hatEmbed s p (T x) = F (C.hatEmbed s p x))
    (hT₀ : ∀ x, C.hatEmbed s₀ p₀ (T₀ x) = F (C.hatEmbed s₀ p₀ x))
    (hT₁ : ∀ x, C.hatEmbed s₁ p₁ (T₁ x) = F (C.hatEmbed s₁ p₁ x))
    {M₀ M₁ : ℝ} (hM₀ : ‖T₀‖ ≤ M₀) (hM₁ : ‖T₁‖ ≤ M₁)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (A : C.ShellSteps ι) (B : C.ShellSteps κ)
    (x : Option ι → ℂ) (y : Option κ → ℂ) :
    ‖C.hatPair (B.hatStep (-s) q y) (T (A.hatStep s p x))‖ ≤
      (stepNormalization s p.toReal*stepNormalization (-s) q.toReal *
        (2*M₀*Real.exp (2 * |s₀|))^(1-θ)*(2*M₁*Real.exp (2 * |s₁|))^θ) *
          ‖A.hatStep s p x‖*‖B.hatStep (-s) q y‖ := by
  have hM₀' : 0 ≤ M₀ := (norm_nonneg _).trans hM₀
  have hM₁' : 0 ≤ M₁ := (norm_nonneg _).trans hM₁
  by_cases hx : A.hatStep s p x = 0
  · rw [hx,map_zero,← C.hatPairCLM_apply,map_zero,norm_zero,norm_zero,mul_zero,zero_mul]
  by_cases hy : B.hatStep (-s) q y = 0
  · rw [hy,C.hatPair_zero_left,norm_zero,norm_zero,mul_zero]
  let Dx := stepNormalization s p.toReal*‖A.hatStep s p x‖
  let Dy := stepNormalization (-s) q.toReal*‖B.hatStep (-s) q y‖
  have hDx : 0 < Dx := mul_pos (stepNormalization_pos _ _) (norm_pos_iff.2 hx)
  have hDy : 0 < Dy := mul_pos (stepNormalization_pos _ _) (norm_pos_iff.2 hy)
  let M := fun i j => C.hatPair (B.hatAtom (-s) q j) (T (A.hatAtom s p i))
  have h₀ (a : Option ι → ℂ) (b : Option κ → ℂ)
      (ha : A.hatMass s₀ p₀.toReal a ≤ 1) (hb : B.hatMass (-s₀) q₀.toReal b ≤ 1) :
      ‖∑ i,∑ j,M i j*a i*b j‖ ≤ 2*M₀*Real.exp (2 * |s₀|) := by
    have he : (∑ i,∑ j,M i j*a i*b j) = C.hatPair (B.hatStep (-s₀) q₀ b) (T₀ (A.hatStep s₀ p₀ a)) := by
      rw [C.shellPair_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [M]; rw [C.shellPair_atom_compat (q := q) (u := q₀) A B T T₀ F hT hT₀ i j]
    rw [he]
    have hA := A.hatNorm_le_exp_of_mass_le_one s₀ hpt₀ a ha
    have hB := B.hatNorm_le_exp_of_mass_le_one (-s₀) hqt₀ b hb
    rw [abs_neg] at hB
    calc _ ≤ 2*‖B.hatStep (-s₀) q₀ b‖*‖T₀ (A.hatStep s₀ p₀ a)‖ := C.norm_hatPair_le _ _
      _ ≤ 2*(Real.exp |s₀|)*(M₀*Real.exp |s₀|) := by gcongr; exact ((T₀.le_opNorm _).trans (mul_le_mul hM₀ hA (norm_nonneg _) hM₀'))
      _ = _ := by rw [show 2*|s₀| = |s₀|+|s₀| by ring,Real.exp_add]; ring
  have h₁ (a : Option ι → ℂ) (b : Option κ → ℂ)
      (ha : A.hatMass s₁ p₁.toReal a ≤ 1) (hb : B.hatMass (-s₁) q₁.toReal b ≤ 1) :
      ‖∑ i,∑ j,M i j*a i*b j‖ ≤ 2*M₁*Real.exp (2 * |s₁|) := by
    have he : (∑ i,∑ j,M i j*a i*b j) = C.hatPair (B.hatStep (-s₁) q₁ b) (T₁ (A.hatStep s₁ p₁ a)) := by
      rw [C.shellPair_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [M]; rw [C.shellPair_atom_compat (q := q) (u := q₁) A B T T₁ F hT hT₁ i j]
    rw [he]
    have hA := A.hatNorm_le_exp_of_mass_le_one s₁ hpt₁ a ha
    have hB := B.hatNorm_le_exp_of_mass_le_one (-s₁) hqt₁ b hb
    rw [abs_neg] at hB
    calc _ ≤ 2*‖B.hatStep (-s₁) q₁ b‖*‖T₁ (A.hatStep s₁ p₁ a)‖ := C.norm_hatPair_le _ _
      _ ≤ 2*(Real.exp |s₁|)*(M₁*Real.exp |s₁|) := by gcongr; exact ((T₁.le_opNorm _).trans (mul_le_mul hM₁ hA (norm_nonneg _) hM₁'))
      _ = _ := by rw [show 2*|s₁| = |s₁|+|s₁| by ring,Real.exp_add]; ring
  let r₀ := fun i => s₀*A.hatRadius i
  let r₁ := fun i => s₁*A.hatRadius i
  let s'₀ := fun j => -s₀*B.hatRadius j
  let s'₁ := fun j => -s₁*B.hatRadius j
  let a := fun i => (x i/Dx)*(Real.exp (-(s*A.hatRadius i)):ℂ)
  let b := fun j => (y j/Dy)*(Real.exp (-(-s*B.hatRadius j)):ℂ)
  have haN := A.normalizedMass_le_one s hpt x hx
  have hbN := B.normalizedMass_le_one (-s) hqt y hy
  have hpPos : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hpt
  have hpPos₀ : 0 < p₀.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hpt₀
  have hpPos₁ : 0 < p₁.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hpt₁
  have hqPos : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hqt
  have hqPos₀ : 0 < q₀.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hqt₀
  have hqPos₁ : 0 < q₁.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hqt₁
  have h := finite_weighted_bilinear_interpolation_complex M A.hatWeight B.hatWeight r₀ r₁ s'₀ s'₁
    hpPos hpPos₀ hpPos₁ hqPos hqPos₀ hqPos₁ hθ₀ hθ₁ hpθ hqθ h₀ h₁ a b haN hbN
  have hEa (i : Option ι) : a i*(Real.exp ((1-θ)*r₀ i+θ*r₁ i):ℂ) = x i/Dx := by
    have he : (1-θ)*r₀ i+θ*r₁ i = s*A.hatRadius i := by dsimp [r₀,r₁]; nlinarith [congrArg (fun r => r*A.hatRadius i) hsθ]
    rw [he,show a i = (x i/Dx)*(Real.exp (-(s*A.hatRadius i)):ℂ) from rfl,mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,mul_one]
  have hEb (j : Option κ) : b j*(Real.exp ((1-θ)*s'₀ j+θ*s'₁ j):ℂ) = y j/Dy := by
    have he : (1-θ)*s'₀ j+θ*s'₁ j = -s*B.hatRadius j := by dsimp [s'₀,s'₁]; nlinarith [congrArg (fun r => r*B.hatRadius j) hsθ]
    rw [he,show b j = (y j/Dy)*(Real.exp (-(-s*B.hatRadius j)):ℂ) from rfl,mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,mul_one]
  simp only [hEa,hEb] at h
  have he : (∑ i,∑ j,M i j*(x i/Dx)*(y j/Dy)) =
      (1/(Dx*Dy):ℝ) • C.hatPair (B.hatStep (-s) q y) (T (A.hatStep s p x)) := by
    rw [C.shellPair_sum]
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.real_smul,M]
    push_cast
    field_simp
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),one_div,← div_eq_inv_mul,div_le_iff₀ (mul_pos hDx hDy)] at h
  exact h.trans_eq (by dsimp [Dx,Dy]; ring)

theorem shellStep_dense_hat (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {x : ℂ × C.wLp s p | ∃ (N : ℕ) (H : C.ShellSteps (Fin N)) (c : Option (Fin N) → ℂ), x = H.hatStep s p c} := by
  let D := {u : C.wLp s p | ∃ (N : ℕ) (H : C.ShellSteps (Fin N)) (c : Fin N → ℂ), u = H.wLp s p c}
  have hD : Dense ((Set.univ : Set ℂ) ×ˢ D) := dense_univ.prod (C.dense_shellSteps s p hp)
  apply hD.mono
  rintro x ⟨_,N,H,c,hc⟩
  refine ⟨N,H,fun i => i.elim x.1 c,?_⟩
  exact Prod.ext rfl hc

theorem hatPair_continuous_left {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (x : ℂ × C.wLp s p) : Continuous (fun y : ℂ × C.wLp (-s) q => C.hatPair y x) :=
  ((C.hatPairLeftLin (q := q) x).mkContinuous (2*‖x‖) (fun (y : ℂ × C.wLp (-s) q) => (C.norm_hatPair_le y x).trans_eq (by ring))).continuous

theorem hatPair_norm_of_bound_right {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq1 : 1 < q) (hqt : q ≠ ∞) (x : ℂ × C.wLp s p) (M : ℝ)
    (h : ∀ y : ℂ × C.wLp (-s) q, ‖C.hatPair y x‖ ≤ M*‖y‖) : ‖x‖ ≤ M := by
  let : q.HolderConjugate p := inferInstance
  change max ‖x.1‖ ‖x.2‖ ≤ M
  apply max_le
  · have hx := h ((1,0) : ℂ × C.wLp (-s) q)
    have he : C.hatPair ((1,0) : ℂ × C.wLp (-s) q) x = x.1 := by
      unfold hatPair
      have hz : (fun z => Lam.bil V ((0 : C.Amb) z) ((x.2 : C.Amb) z)) =ᵐ[C.vol] (fun _ => 0) := by
        filter_upwards [AEEqFun.coeFn_zero (μ := C.vol) (β := Lam V)] with z hz
        rw [hz]
        simp [Lam.bil]
      change 1*x.1+∫ z,Lam.bil V ((0 : C.Amb) z) ((x.2 : C.Amb) z) ∂C.vol = _
      rw [integral_congr_ae hz,integral_zero,one_mul,add_zero]
    rw [he] at hx
    simpa using hx
  · let z : C.wLp (-(-s)) p := ⟨x.2,by rw [neg_neg]; exact x.2.2⟩
    have hn : ‖z‖ = ‖x.2‖ := by
      rw [C.norm_wLp,C.norm_wLp]
      change (eLpNorm (fun v => wt (-(-s)) v • (x.2 : C.Amb) v) p C.vol).toReal = _
      rw [neg_neg]
    rw [← hn]
    apply C.norm_le_of_bil (s := -s) (p := q) (q := p) hq1 hqt z M
    intro y
    have hy := h ((0,y) : ℂ × C.wLp (-s) q)
    have he : C.hatPair ((0,y) : ℂ × C.wLp (-s) q) x = ∫ z,Lam.bil V ((x.2 : C.Amb) z) ((y : C.Amb) z) ∂C.vol := by
      unfold hatPair
      change 0*x.1+∫ z,Lam.bil V ((y : C.Amb) z) ((x.2 : C.Amb) z) ∂C.vol = _
      rw [zero_mul,zero_add]
      exact integral_congr_ae (.of_forall fun z => Lam.bil_comm _ _ _)
    rw [he] at hy
    simpa using hy

theorem weighted_operator_interpolation {s s₀ s₁ : ℝ} {p p₀ p₁ q q₀ q₁ : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    [p.HolderConjugate q] [p₀.HolderConjugate q₀] [p₁.HolderConjugate q₁]
    (hpt : p ≠ ∞) (hpt₀ : p₀ ≠ ∞) (hpt₁ : p₁ ≠ ∞) (hqt : q ≠ ∞) (hqt₀ : q₀ ≠ ∞) (hqt₁ : q₁ ≠ ∞)
    (hq1 : 1 < q) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hsθ : (1-θ)*s₀+θ*s₁=s)
    (hpθ : (1-θ)*(p.toReal/p₀.toReal)+θ*(p.toReal/p₁.toReal)=1)
    (hqθ : (1-θ)*(q.toReal/q₀.toReal)+θ*(q.toReal/q₁.toReal)=1)
    (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (T₀ : (ℂ × C.wLp s₀ p₀) →L[ℂ] (ℂ × C.wLp s₀ p₀))
    (T₁ : (ℂ × C.wLp s₁ p₁) →L[ℂ] (ℂ × C.wLp s₁ p₁))
    (F : ℂ × C.Amb → ℂ × C.Amb)
    (hT : ∀ x, C.hatEmbed s p (T x) = F (C.hatEmbed s p x))
    (hT₀ : ∀ x, C.hatEmbed s₀ p₀ (T₀ x) = F (C.hatEmbed s₀ p₀ x))
    (hT₁ : ∀ x, C.hatEmbed s₁ p₁ (T₁ x) = F (C.hatEmbed s₁ p₁ x))
    {M₀ M₁ : ℝ} (hM₀ : ‖T₀‖ ≤ M₀) (hM₁ : ‖T₁‖ ≤ M₁) :
    ‖T‖ ≤ stepNormalization s p.toReal*stepNormalization (-s) q.toReal *
        (2*M₀*Real.exp (2 * |s₀|))^(1-θ)*(2*M₁*Real.exp (2 * |s₁|))^θ := by
  let K := stepNormalization s p.toReal*stepNormalization (-s) q.toReal *
        (2*M₀*Real.exp (2 * |s₀|))^(1-θ)*(2*M₁*Real.exp (2 * |s₁|))^θ
  have hM₀' : 0 ≤ M₀ := (norm_nonneg T₀).trans hM₀
  have hM₁' : 0 ≤ M₁ := (norm_nonneg T₁).trans hM₁
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (mul_nonneg (stepNormalization_pos _ _).le (stepNormalization_pos _ _).le)
      (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by positivity) _)
  let A := {x : ℂ × C.wLp s p | ∃ (N : ℕ) (H : C.ShellSteps (Fin N)) (c : Option (Fin N) → ℂ), x = H.hatStep s p c}
  let B := {y : ℂ × C.wLp (-s) q | ∃ (N : ℕ) (H : C.ShellSteps (Fin N)) (c : Option (Fin N) → ℂ), y = H.hatStep (-s) q c}
  have hA : Dense A := C.shellStep_dense_hat s p hpt
  have hB : Dense B := C.shellStep_dense_hat (-s) q hqt
  have hb' (x : ℂ × C.wLp s p) (hx : x ∈ A) (y : ℂ × C.wLp (-s) q) :
      ‖C.hatPair y (T x)‖ ≤ K*‖x‖*‖y‖ := by
    let D := {y : ℂ × C.wLp (-s) q | ‖C.hatPair y (T x)‖ ≤ K*‖x‖*‖y‖}
    have hD : IsClosed D := isClosed_le (C.hatPair_continuous_left (T x)).norm (continuous_const.mul continuous_norm)
    have hBD : B ⊆ D := by
      obtain ⟨N,A,c,rfl⟩ := hx
      rintro y ⟨N',B,d,rfl⟩
      exact C.shellPair_interpolation_bound hpt hpt₀ hpt₁ hqt hqt₀ hqt₁ hθ₀ hθ₁ hsθ hpθ hqθ T T₀ T₁ F hT hT₀ hT₁ hM₀ hM₁ A B c d
    exact closure_minimal hBD hD (hB y)
  have hb (x : ℂ × C.wLp s p) (y : ℂ × C.wLp (-s) q) :
      ‖C.hatPair y (T x)‖ ≤ K*‖x‖*‖y‖ := by
    let D := {x : ℂ × C.wLp s p | ‖C.hatPair y (T x)‖ ≤ K*‖x‖*‖y‖}
    have hD : IsClosed D := isClosed_le ((C.hatPairCLM y).continuous.comp T.continuous).norm ((continuous_const.mul continuous_norm).mul continuous_const)
    exact closure_minimal (fun x hx => hb' x hx y) hD (hA x)
  apply opNorm_le_bound _ hK
  intro x
  exact C.hatPair_norm_of_bound_right hq1 hqt (T x) (K*‖x‖) (hb x)


end Chart

end Bost.Lafforgue
