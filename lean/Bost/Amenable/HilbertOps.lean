module

public import Bost.Analytic.HilbertModuleCompact
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal lp
open Filter Topology

namespace Bost.Amenable

open Bost.Analytic

universe w

section Module

variable (E : Type w) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev hmod : HilbertModule.{0, 0, w} ℂ ℂ where
  V := E
  right := ContinuousLinearMap.lsmul ℂ ℂ
  right_mul b c x := by
    simp only [ContinuousLinearMap.lsmul_apply, smul_smul, mul_comm]
  right_bound b x := by
    simp only [ContinuousLinearMap.lsmul_apply, norm_smul, le_refl]
  inner x y := ⟪x, y⟫_ℂ
  inner_add x y z := inner_add_right x y z
  inner_smul r x y := by simp only [inner_smul_right, smul_eq_mul]
  inner_right x y b := by
    simp only [ContinuousLinearMap.lsmul_apply, inner_smul_right, mul_comm]
  inner_star x y := by simp only [RCLike.star_def, inner_conj_symm]
  inner_positive x := ⟨(‖x‖ : ℂ), by
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]⟩
  inner_norm x := by
    change ‖⟪x, x⟫_ℂ‖ = _
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  inner_bound x y := norm_inner_le_norm x y

variable {E}

def IsCpt (T : E →L[ℂ] E) : Prop := T ∈ (hmod E).compactOperators

theorem isAdjoint_adjoint (T : E →L[ℂ] E) :
    (hmod E).IsAdjoint T (ContinuousLinearMap.adjoint T) := fun x y =>
  (ContinuousLinearMap.adjoint_inner_right T x y).symm

def toAdj (T : E →L[ℂ] E) : (hmod E).adjointable := ⟨T, _, isAdjoint_adjoint T⟩

theorem IsCpt.comp_left {T : E →L[ℂ] E} (S : E →L[ℂ] E) (h : IsCpt T) : IsCpt (S ∘L T) :=
  (hmod E).adjointable_mul_mem_compact (toAdj S) h

theorem IsCpt.comp_right {T : E →L[ℂ] E} (S : E →L[ℂ] E) (h : IsCpt T) : IsCpt (T ∘L S) :=
  (hmod E).mul_adjointable_mem_compact (toAdj S) h

theorem IsCpt.add {T T' : E →L[ℂ] E} (h : IsCpt T) (h' : IsCpt T') : IsCpt (T + T') :=
  (hmod E).compactOperators.add_mem h h'

theorem IsCpt.sub {T T' : E →L[ℂ] E} (h : IsCpt T) (h' : IsCpt T') : IsCpt (T - T') :=
  (hmod E).compactOperators.sub_mem h h'

theorem IsCpt.neg {T : E →L[ℂ] E} (h : IsCpt T) : IsCpt (-T) :=
  (hmod E).compactOperators.neg_mem h

theorem IsCpt.smul {T : E →L[ℂ] E} (c : ℂ) (h : IsCpt T) : IsCpt (c • T) :=
  (hmod E).compactOperators.smul_mem c h

theorem isCpt_zero : IsCpt (0 : E →L[ℂ] E) := (hmod E).compactOperators.zero_mem

theorem isCpt_sum {ι : Type*} (s : Finset ι) {T : ι → E →L[ℂ] E} (h : ∀ i ∈ s, IsCpt (T i)) :
    IsCpt (∑ i ∈ s, T i) := (hmod E).compactOperators.sum_mem h

theorem isClosed_isCpt : IsClosed {T : E →L[ℂ] E | IsCpt T} :=
  (hmod E).isClosed_compactOperators

theorem isCpt_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → E →L[ℂ] E}
    {T₀ : E →L[ℂ] E} (hT : Tendsto T l (𝓝 T₀)) (h : ∀ᶠ i in l, IsCpt (T i)) : IsCpt T₀ :=
  isClosed_isCpt.mem_of_tendsto hT h

def rk (x y : E) : E →L[ℂ] E := (innerSL ℂ y).smulRight x

omit [CompleteSpace E] in
@[simp] theorem rk_apply (x y z : E) : rk x y z = ⟪y, z⟫_ℂ • x := rfl

theorem isCpt_rk (x y : E) : IsCpt (rk x y) := by
  have h := (hmod E).rankOne_mem_compact x y
  have e : rk x y = (hmod E).rankOne x y := by
    ext z
    simp only [rk_apply]
    rfl
  unfold IsCpt
  rw [e]
  exact h

end Module

section Diagonal

variable {ι : Type*}

theorem memℓp_mul {lam : ι → ℂ} {C : ℝ} (hC : ∀ i, ‖lam i‖ ≤ C) (f : ℓ²(ι, ℂ)) :
    Memℓp (fun i => lam i * f i) 2 := by
  refine memℓp_gen' (C := C ^ 2 * ‖f‖ ^ 2) fun s => ?_
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  have hs := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
  simp only [h2, Real.rpow_two] at hs ⊢
  calc ∑ i ∈ s, ‖lam i * f i‖ ^ 2 ≤ ∑ i ∈ s, C ^ 2 * ‖f i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hC i) 2) (by positivity)
    _ = C ^ 2 * ∑ i ∈ s, ‖f i‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)

def mulL (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖lam i‖ ≤ C) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => lam i * f i, memℓp_mul hC f⟩
      map_add' := fun f g => by ext i; simp [mul_add]; rfl
      map_smul' := fun c f => by ext i; simp; ring }
    C (fun f => by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun s => ?_
      have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
      have hs := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
      simp only [h2, Real.rpow_two, LinearMap.coe_mk, AddHom.coe_mk] at hs ⊢
      calc ∑ i ∈ s, ‖lam i * f i‖ ^ 2 ≤ ∑ i ∈ s, C ^ 2 * ‖f i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hC i) 2) (by positivity)
        _ = C ^ 2 * ∑ i ∈ s, ‖f i‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ C ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (C * ‖f‖) ^ 2 := by ring)

@[simp] theorem mulL_apply (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖lam i‖ ≤ C)
    (f : ℓ²(ι, ℂ)) (i : ι) : mulL lam hC0 hC f i = lam i * f i := rfl

theorem norm_mulL_le (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖lam i‖ ≤ C) :
    ‖mulL lam hC0 hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC0 _

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def diag (b : HilbertBasis ι ℂ E) (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖lam i‖ ≤ C) :
    E →L[ℂ] E :=
  (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (mulL lam hC0 hC)).comp
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem diag_apply (b : HilbertBasis ι ℂ E) (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖lam i‖ ≤ C) (x : E) :
    b.repr (diag b lam hC0 hC x) = mulL lam hC0 hC (b.repr x) := by
  simp [diag]

theorem repr_diag (b : HilbertBasis ι ℂ E) (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖lam i‖ ≤ C) (x : E) (i : ι) :
    b.repr (diag b lam hC0 hC x) i = lam i * b.repr x i := by
  rw [diag_apply]; rfl

theorem diag_basis [DecidableEq ι] (b : HilbertBasis ι ℂ E) (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖lam i‖ ≤ C) (i : ι) : diag b lam hC0 hC (b i) = lam i • b i := by
  apply b.repr.injective
  ext j
  rw [repr_diag, b.repr_self, map_smul, b.repr_self]
  by_cases h : j = i
  · subst h; simp
  · simp [lp.single_apply, h]

theorem norm_diag_le (b : HilbertBasis ι ℂ E) (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖lam i‖ ≤ C) : ‖diag b lam hC0 hC‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x => ?_
  rw [← b.repr.norm_map, diag_apply, ← b.repr.norm_map x]
  exact (mulL lam hC0 hC).le_of_opNorm_le (norm_mulL_le lam hC0 hC) _

theorem inner_diag (b : HilbertBasis ι ℂ E) (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖lam i‖ ≤ C) (i : ι) (x : E) :
    ⟪b i, diag b lam hC0 hC x⟫_ℂ = lam i * ⟪b i, x⟫_ℂ := by
  rw [← b.repr_apply_apply, repr_diag, b.repr_apply_apply]

theorem diag_sub (b : HilbertBasis ι ℂ E) (lam mu : ι → ℂ) {C D : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖lam i‖ ≤ C) (hD0 : 0 ≤ D) (hD : ∀ i, ‖mu i‖ ≤ D) :
    diag b lam hC0 hC - diag b mu hD0 hD =
      diag b (lam - mu) (add_nonneg hC0 hD0)
        (fun i => (norm_sub_le _ _).trans (add_le_add (hC i) (hD i))) := by
  ext x
  apply b.repr.injective
  ext i
  simp only [sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, repr_diag]
  ring

theorem diag_congr (b : HilbertBasis ι ℂ E) {lam mu : ι → ℂ} (h : lam = mu) {C D : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ i, ‖lam i‖ ≤ C) (hD0 : 0 ≤ D) (hD : ∀ i, ‖mu i‖ ≤ D) :
    diag b lam hC0 hC = diag b mu hD0 hD := by
  subst h
  ext x
  apply b.repr.injective
  ext i
  simp only [repr_diag]

theorem isCpt_diag_finite [CompleteSpace E] [DecidableEq ι] (b : HilbertBasis ι ℂ E) (lam : ι → ℂ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ i, ‖lam i‖ ≤ C) (s : Finset ι) (hs : ∀ i ∉ s, lam i = 0) :
    IsCpt (diag b lam hC0 hC) := by
  have e : diag b lam hC0 hC = ∑ i ∈ s, lam i • rk (b i) (b i) := by
    ext x
    apply b.repr.injective
    ext j
    rw [repr_diag, b.repr_apply_apply, b.repr_apply_apply, sum_apply,
      inner_sum]
    simp only [smul_apply, rk_apply, inner_smul_right,
      orthonormal_iff_ite.1 b.orthonormal j, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · rfl
    · rw [hs j hj, zero_mul]
  rw [e]
  exact isCpt_sum s fun i _ => (isCpt_rk _ _).smul _

theorem isCpt_diag [CompleteSpace E] [DecidableEq ι] (b : HilbertBasis ι ℂ E) (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖lam i‖ ≤ C) (h0 : Tendsto lam cofinite (𝓝 0)) : IsCpt (diag b lam hC0 hC) := by
  classical
  refine isClosed_isCpt.mem_of_tendsto (b := Filter.atTop) (f := fun n : ℕ =>
    diag b (fun i => if (1 : ℝ) / (n + 1) ≤ ‖lam i‖ then lam i else 0) hC0
      (fun i => by split_ifs <;> simp [hC i, hC0])) ?_ (Eventually.of_forall fun n => ?_)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, diag_sub]
    have hn' : (1 : ℝ) / (n + 1) ≤ 1 / (N + 1) := by
      gcongr
    refine lt_of_le_of_lt (norm_diag_le b _ (le_of_lt (by positivity : (0 : ℝ) < 1 / (n + 1)))
      (fun i => ?_)) (lt_of_le_of_lt hn' hN)
    simp only [Pi.sub_apply]
    split_ifs with h
    · rw [sub_self, norm_zero]; positivity
    · rw [zero_sub, norm_neg]; exact (not_le.1 h).le
  · have hfin : {i | (1 : ℝ) / (n + 1) ≤ ‖lam i‖}.Finite := by
      have := (tendsto_nhds.1 (tendsto_norm_zero.comp h0)) (Set.Iio ((1 : ℝ) / (n + 1)))
        isOpen_Iio (by simp; positivity)
      simpa [Filter.mem_cofinite, Set.compl_def, not_lt] using this
    refine isCpt_diag_finite b _ hC0 _ hfin.toFinset fun i hi => ?_
    rw [Set.Finite.mem_toFinset] at hi
    simp only [Set.mem_ofPred_eq] at hi
    simp only [hi, ↓reduceIte]

end Diagonal

end Bost.Amenable
