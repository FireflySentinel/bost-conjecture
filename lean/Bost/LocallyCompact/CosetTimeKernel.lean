module

public import Bost.LocallyCompact.CosetCurvatureBound
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace Bost.LocallyCompact

def orientedInterval (u v t : ℝ) : ℝ :=
  (if v < t ∧ t ≤ u then 1 else 0) - (if u < t ∧ t ≤ v then 1 else 0)

theorem abs_orientedInterval_le (u v t : ℝ) : |orientedInterval u v t| ≤ 1 := by
  unfold orientedInterval
  split_ifs <;> norm_num

theorem orientedInterval_eq_zero_of_notMem {u v t a b : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (ht : t ∉ Icc a b) :
    orientedInterval u v t = 0 := by
  have h₁ : ¬ (v < t ∧ t ≤ u) :=
    fun h => ht ⟨hv.1.trans h.1.le,h.2.trans hu.2⟩
  have h₂ : ¬ (u < t ∧ t ≤ v) :=
    fun h => ht ⟨hu.1.trans h.1.le,h.2.trans hv.2⟩
  simp [orientedInterval,h₁,h₂]

def connectionTimeKernel (σ : Measure ℝ) (ν : ℝ → Measure ℝ) (f : ℝ → ℝ) (u t : ℝ) : ℝ :=
  ∫ w, f (w-u) * ∫ v, orientedInterval u v t ∂ν w ∂σ

theorem abs_connectionTimeKernel_le (σ : Measure ℝ) (ν : ℝ → Measure ℝ)
    [∀ w, IsProbabilityMeasure (ν w)] (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (u t : ℝ)
    (hF : Integrable (fun w => f (w-u)) σ)
    (hI : AEStronglyMeasurable
      (fun w => f (w-u) * ∫ v, orientedInterval u v t ∂ν w) σ) :
    |connectionTimeKernel σ ν f u t| ≤ ∫ w, f (w-u) ∂σ := by
  have ha (w : ℝ) : |∫ v, orientedInterval u v t ∂ν w| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := ν w) (f := fun v => orientedInterval u v t) (C := 1)
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using abs_orientedInterval_le u v t)
    simpa only [Real.norm_eq_abs,MeasureTheory.Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using h
  have he : ∀ w, ‖f (w-u) * ∫ v, orientedInterval u v t ∂ν w‖ ≤ f (w-u) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf _)]
    exact mul_le_of_le_one_right (hf _) (ha w)
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hF.mono' hI (ae_of_all _ he)).abs hF
      (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using he w))

theorem connectionTimeKernel_zero_of_far (σ : Measure ℝ) (ν : ℝ → Measure ℝ)
    (f : ℝ → ℝ) {δ u t : ℝ} (hf : ∀ x, δ < |x| → f x = 0)
    (hν : ∀ w, ∀ᵐ v ∂ν w, v ∈ Icc (w-δ) (w+δ)) (htt : 2*δ < |t-u|) :
    connectionTimeKernel σ ν f u t = 0 := by
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro w
  change f (w-u) * (∫ v, orientedInterval u v t ∂ν w) = 0
  by_cases hu : δ < |w-u|
  · simp [hf _ hu]
  · have huw : u ∈ Icc (w-δ) (w+δ) := by
      have h := abs_le.mp (le_of_not_gt hu)
      exact ⟨by linarith,by linarith⟩
    have ht : t ∉ Icc (w-δ) (w+δ) := by
      intro hh
      have h : |t-u| ≤ 2*δ := abs_le.mpr ⟨by linarith [hh.1,huw.2],by linarith [hh.2,huw.1]⟩
      exact (not_lt_of_ge h) htt
    have hzero : (∫ v, orientedInterval u v t ∂ν w) = 0 :=
      integral_eq_zero_of_ae ((hν w).mono fun v hv => orientedInterval_eq_zero_of_notMem huw hv ht)
    rw [hzero,mul_zero]

theorem connectionTimeKernel_zero_of_window (σ : Measure ℝ) (ν : ℝ → Measure ℝ)
    (f : ℝ → ℝ) {δ u t a b : ℝ} (hf : ∀ x, δ < |x| → f x = 0)
    (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b)
    (hν : ∀ w, ∀ᵐ v ∂ν w, v ∈ Icc (w-δ) (w+δ))
    (ht : t ∉ Icc (a-δ) (b+δ)) :
    connectionTimeKernel σ ν f u t = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hσ] with w hw
  change f (w-u) * (∫ v, orientedInterval u v t ∂ν w) = 0
  by_cases hu : δ < |w-u|
  · simp [hf _ hu]
  · have huw : u ∈ Icc (w-δ) (w+δ) := by
      have h := abs_le.mp (le_of_not_gt hu)
      exact ⟨by linarith,by linarith⟩
    have htw : t ∉ Icc (w-δ) (w+δ) := by
      intro h
      exact ht ⟨by linarith [h.1,hw.1],by linarith [h.2,hw.2]⟩
    have hzero : (∫ v, orientedInterval u v t ∂ν w) = 0 :=
      integral_eq_zero_of_ae ((hν w).mono fun v hv => orientedInterval_eq_zero_of_notMem huw hv htw)
    rw [hzero,mul_zero]

theorem integral_connectionTimeKernel_sq_le (σ : Measure ℝ) (ν : ℝ → Measure ℝ)
    [∀ w, IsProbabilityMeasure (ν w)] (f : ℝ → ℝ) (hfn : ∀ x, 0 ≤ f x)
    {δ a b C : ℝ} (hδ : 0 ≤ δ) (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : ∀ x, δ < |x| → f x = 0) (hσ : ∀ᵐ w ∂σ, w ∈ Icc a b)
    (hν : ∀ w, ∀ᵐ v ∂ν w, v ∈ Icc (w-δ) (w+δ))
    (hF : ∀ u, Integrable (fun w => f (w-u)) σ)
    (hI : ∀ u t, AEStronglyMeasurable
      (fun w => f (w-u) * ∫ v, orientedInterval u v t ∂ν w) σ)
    (hU : ∀ u, (∫ w, f (w-u) ∂σ) ≤ C)
    (hK : Integrable (fun z : ℝ × ℝ => (connectionTimeKernel σ ν f z.1 z.2)^2)) :
    (∫ z : ℝ × ℝ, (connectionTimeKernel σ ν f z.1 z.2)^2) ≤ C^2*(4*δ)*(b-a+2*δ) := by
  refine (stripKernel_sq (fun z => connectionTimeKernel σ ν f z.1 z.2) hK
    (a := a-δ) (b := b+δ) (d := 2*δ) (by linarith) (by positivity) hC ?_ ?_ ?_).trans_eq (by ring)
  · intro z
    exact (abs_connectionTimeKernel_le σ ν f hfn z.1 z.2 (hF z.1) (hI z.1 z.2)).trans (hU z.1)
  · exact fun z hz => connectionTimeKernel_zero_of_window σ ν f hf hσ hν hz
  · intro z hz
    apply connectionTimeKernel_zero_of_far σ ν f hf hν
    rw [lt_abs]
    rcases not_and_or.mp hz with hl | hr
    · exact Or.inl (by linarith [lt_of_not_ge hl])
    · exact Or.inr (by linarith [lt_of_not_ge hr])

end Bost.LocallyCompact
