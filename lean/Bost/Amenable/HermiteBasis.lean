module

public import Bost.Amenable.Hermite
public import Bost.Amenable.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
open MeasureTheory Real Polynomial
open scoped RealInnerProductSpace ComplexConjugate

namespace Bost.Amenable

variable {d : ℕ}

theorem continuous_hermFun (n : ℕ) : Continuous (hermFun n) := by
  unfold hermFun
  have := (herm n).continuous (R := ℝ)
  fun_prop

def hermD (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ i, hermFun (α i) (x i)

theorem continuous_hermD (α : Fin d → ℕ) : Continuous (hermD α) := by
  unfold hermD
  refine continuous_finsetProd _ fun i _ => (continuous_hermFun _).comp ?_
  fun_prop

theorem integral_euclidean_prod (f : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ∏ i, f i (x i) = ∏ i, ∫ t, f i t := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.integral_comp']
  exact integral_fintype_prod_volume_eq_prod f

theorem integrable_euclidean_prod (f : Fin d → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ∏ i, f i (x i)) := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  have h := Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ)) hf
  rw [← volume_pi] at h
  simpa [Function.comp_def] using h

theorem hermD_mul_hermD (α β : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hermD α x * hermD β x = ∏ i, (hermFun (α i) (x i) * hermFun (β i) (x i)) := by
  unfold hermD; rw [Finset.prod_mul_distrib]

theorem integrable_hermD_mul (α β : Fin d → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => hermD α x * hermD β x) := by
  simp_rw [hermD_mul_hermD]
  exact integrable_euclidean_prod (fun i t => hermFun (α i) t * hermFun (β i) t)
    (fun i => integrable_hermFun_mul _ _)

theorem integral_hermD_mul (α β : Fin d → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), hermD α x * hermD β x = if α = β then 1 else 0 := by
  simp_rw [hermD_mul_hermD]
  rw [integral_euclidean_prod (fun i t => hermFun (α i) t * hermFun (β i) t)]
  simp_rw [integral_hermFun_mul]
  by_cases h : α = β
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem memLp_hermD (α : Fin d → ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) => (hermD α x : ℂ)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (continuous_hermD α)).aestronglyMeasurable).2 ?_
  refine (integrable_hermD_mul α α).congr (ae_of_all _ fun x => ?_)
  simp [Complex.norm_real, sq]

def hermDLp (α : Fin d → ℕ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_hermD α).toLp _

theorem inner_hermDLp_left (α : Fin d → ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℂ (hermDLp α) f = ∫ x, (hermD α x : ℂ) * f x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_hermD α).coeFn_toLp] with x hx
  rw [hermDLp, hx]
  simp [RCLike.inner_apply, Complex.conj_ofReal]
  ring

theorem orthonormal_hermDLp : Orthonormal ℂ (hermDLp (d := d)) := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [inner_hermDLp_left]
  have : ∫ x, (hermD α x : ℂ) * (hermDLp β) x = ((∫ x, hermD α x * hermD β x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_hermD β).coeFn_toLp] with x hx
    rw [hermDLp, hx]
    push_cast; ring
  rw [this, integral_hermD_mul]
  split_ifs <;> simp

def hermSpan (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range (hermD (d := d)))

theorem hermD_split (α : Fin d → ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    hermD α x = hermFun (α i) (x i) * ∏ j ∈ Finset.univ.erase i, hermFun (α j) (x j) := by
  exact (Finset.mul_prod_erase _ (fun j => hermFun (α j) (x j)) (Finset.mem_univ i)).symm

theorem hermD_update (α : Fin d → ℕ) (i : Fin d) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hermD (Function.update α i m) x = hermFun m (x i) * ∏ j ∈ Finset.univ.erase i, hermFun (α j) (x j) := by
  rw [hermD_split _ i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem coord_mul_hermD_mem (α : Fin d → ℕ) (i : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) => x i * hermD α x) ∈ hermSpan d := by
  rcases h : α i with _ | k
  · have e : (fun x : EuclideanSpace ℝ (Fin d) => x i * hermD α x) =
        √(1 / 2) • hermD (Function.update α i 1) := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, hermD_update, hermD_split α i, h, ← mul_assoc,
        mul_hermFun_zero, mul_assoc]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have e : (fun x : EuclideanSpace ℝ (Fin d) => x i * hermD α x) =
        √(((k : ℝ) + 2) / 2) • hermD (Function.update α i (k + 2)) +
          √(((k : ℝ) + 1) / 2) • hermD (Function.update α i k) := by
      funext x
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hermD_update,
        hermD_update, hermD_split α i, h, ← mul_assoc, mul_hermFun_succ]
      ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

theorem coord_mul_mem {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : g ∈ hermSpan d) (i : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) => x i * g x) ∈ hermSpan d := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, rfl⟩ := hg
    exact coord_mul_hermD_mem α i
  | zero =>
    have : (fun x : EuclideanSpace ℝ (Fin d) => x i * (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) = 0 := by
      funext x; simp
    rw [this]; exact (hermSpan d).zero_mem
  | add g h _ _ hg hh =>
    have : (fun x : EuclideanSpace ℝ (Fin d) => x i * (g + h) x) =
        (fun x => x i * g x) + (fun x => x i * h x) := by
      funext x; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hg hh
  | smul c g _ hg =>
    have : (fun x : EuclideanSpace ℝ (Fin d) => x i * (c • g) x) = c • (fun x => x i * g x) := by
      funext x; simp; ring
    rw [this]; exact Submodule.smul_mem _ _ hg

theorem hermD_zero (x : EuclideanSpace ℝ (Fin d)) :
    hermD 0 x = hermNorm 0 ^ d * Real.exp (-(‖x‖ ^ 2 / 2)) := by
  unfold hermD hermFun
  simp only [Pi.zero_apply, herm_zero, eval_one, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  congr 2
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_neg_distrib, Finset.sum_div]

theorem gauss_mem : (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-(‖x‖ ^ 2 / 2))) ∈ hermSpan d := by
  have hpos : hermNorm 0 ≠ 0 := by
    unfold hermNorm
    positivity
  have e : (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-(‖x‖ ^ 2 / 2))) =
      (hermNorm 0 ^ d)⁻¹ • hermD 0 := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, hermD_zero, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpos),
      one_mul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem inner_pow_gauss_mem (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, ξ⟫ ^ n * Real.exp (-(‖x‖ ^ 2 / 2))) ∈ hermSpan d := by
  induction n with
  | zero => simpa using gauss_mem
  | succ n ih =>
    have e : (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, ξ⟫ ^ (n + 1) * Real.exp (-(‖x‖ ^ 2 / 2))) =
        ∑ i, ξ i • (fun x => x i * (⟪x, ξ⟫ ^ n * Real.exp (-(‖x‖ ^ 2 / 2)))) := by
      funext x
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [pow_succ, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mul_mem ih i)

theorem eq_zero_of_forall_inner_hermDLp
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf : ∀ α, inner ℂ (hermDLp α) f = 0) : f = 0 := by
  have key : ∀ g ∈ hermSpan d, MemLp (fun x => (g x : ℂ)) 2 ∧ ∫ x, (g x : ℂ) * f x = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨α, rfl⟩ := hg
      exact ⟨memLp_hermD α, by rw [← inner_hermDLp_left]; exact hf α⟩
    | zero => simp
    | add g h _ _ hg hh =>
      have ig : Integrable (fun x => (g x : ℂ) * f x) := hg.1.integrable_mul (Lp.memLp f)
      have ih : Integrable (fun x => (h x : ℂ) * f x) := hh.1.integrable_mul (Lp.memLp f)
      have e1 : (fun x => (((g + h) x : ℝ) : ℂ)) = (fun x => (g x : ℂ)) + (fun x => (h x : ℂ)) := by
        funext x; simp
      have e2 : (fun x => (((g + h) x : ℝ) : ℂ) * f x) =
          fun x => (g x : ℂ) * f x + (h x : ℂ) * f x := by
        funext x; simp [add_mul]
      refine ⟨by rw [e1]; exact hg.1.add hh.1, ?_⟩
      rw [e2, integral_add ig ih, hg.2, hh.2, add_zero]
    | smul c g _ hg =>
      refine ⟨by simpa using hg.1.const_mul (c : ℂ), ?_⟩
      have : ∫ x, (((c • g) x : ℝ) : ℂ) * f x = (c : ℂ) * ∫ x, (g x : ℂ) * f x := by
        rw [← integral_const_mul]
        congr 1; funext x; simp; ring
      rw [this, hg.2, mul_zero]
  have hz := ae_eq_zero_of_orthogonal_gauss (V := EuclideanSpace ℝ (Fin d)) (Lp.memLp f)
    (fun ξ n => by simpa using (key _ (inner_pow_gauss_mem ξ n)).2)
  exact (Lp.eq_zero_iff_ae_eq_zero).2 hz

def hermBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermDLp (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_forall_inner_hermDLp f fun α => ?_
    exact (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨α, rfl⟩))

theorem coe_hermBasis : ⇑(hermBasis d) = hermDLp := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end Bost.Amenable
