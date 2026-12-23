module

public import Bost.KTheory.ToeplitzFinite
public import Bost.KTheory.Complexification
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Bost.Analytic.FiniteCornerApproximation

@[expose] public section

noncomputable section


open scoped Classical Topology unitInterval
open Filter MeasureTheory

namespace Bost.KTheory.Toeplitz

abbrev LoopCircle := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def mode (n : ℤ) (a : A) : C(LoopCircle, A) :=
  ⟨fun t => fourier n t • a, (fourier n).continuous.smul continuous_const⟩

omit [CompleteSpace A] in
theorem mode_apply (n : ℤ) (a : A) (t : LoopCircle) : mode n a t = fourier n t • a := rfl

omit [CompleteSpace A] in
theorem norm_mode_le (n : ℤ) (a : A) : ‖mode n a‖ ≤ ‖a‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg a)).2 fun t => by
    rw [mode_apply, norm_smul, fourier_apply, Circle.norm_coe, one_mul]

omit [CompleteSpace A] in
theorem mode_add (n : ℤ) (a b : A) : mode n (a+b) = mode n a + mode n b := by
  ext t
  simp [mode_apply, smul_add]

omit [CompleteSpace A] in
theorem mode_mul (n m : ℤ) (a b : A) : mode n a * mode m b = mode (n+m) (a*b) := by
  ext t
  simp [mode_apply, smul_smul, mul_comm]

omit [CompleteSpace A] in
theorem mode_smul (n : ℤ) (c : ℂ) (a : A) : mode n (c • a) = c • mode n a := by
  ext t
  simp [mode_apply, smul_smul, mul_comm]

omit [CompleteSpace A] in
theorem mode_zero (n : ℤ) : mode n (0 : A) = 0 := by ext t; simp [mode_apply]

omit [CompleteSpace A] in
theorem mode_one : mode 0 (1 : A) = 1 := by ext t; simp [mode_apply]

omit [CompleteSpace A] in
theorem summable_norm_mode (a : Laurent A) :
    Summable (fun g : Multiplicative ℤ => ‖mode (Multiplicative.toAdd g) (a g)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _g => norm_mode_le _ _) a.summable_norm

theorem summable_mode (a : Laurent A) : Summable (fun g : Multiplicative ℤ => mode (Multiplicative.toAdd g) (a g)) :=
  (summable_norm_mode a).of_norm

def evalLaurent (a : Laurent A) : C(LoopCircle, A) := ∑' g : Multiplicative ℤ, mode (Multiplicative.toAdd g) (a g)

theorem evalLaurent_zero : evalLaurent (0 : Laurent A) = 0 := by simp [evalLaurent, mode_zero]

theorem evalLaurent_add (a b : Laurent A) : evalLaurent (a+b) = evalLaurent a + evalLaurent b := by
  simp only [evalLaurent, Ell1.add_apply, mode_add]
  exact (summable_mode a).tsum_add (summable_mode b)

theorem evalLaurent_smul (c : ℂ) (a : Laurent A) : evalLaurent (c • a) = c • evalLaurent a := by
  simp only [evalLaurent, Ell1.smul_apply, mode_smul]
  exact (summable_mode a).tsum_const_smul c

theorem norm_evalLaurent_le (a : Laurent A) : ‖evalLaurent a‖ ≤ ‖a‖ := by
  rw [evalLaurent, Ell1.norm_eq_tsum]
  exact (norm_tsum_le_tsum_norm (summable_norm_mode a)).trans
    ((summable_norm_mode a).tsum_le_tsum (fun g => norm_mode_le _ _) a.summable_norm)

def evalLaurentL : Laurent A →L[ℂ] C(LoopCircle, A) :=
  ({ toFun := evalLaurent
     map_add' := evalLaurent_add
     map_smul' := evalLaurent_smul } : Laurent A →ₗ[ℂ] C(LoopCircle, A)).mkContinuous 1
    (fun a => by simpa using norm_evalLaurent_le a)

theorem evalLaurentL_apply (a : Laurent A) : evalLaurentL a = evalLaurent a := rfl

theorem continuous_evalLaurent : Continuous (evalLaurent (A := A)) := evalLaurentL.continuous

omit [CompleteSpace A] in
theorem evalLaurent_single (g : Multiplicative ℤ) (a : A) :
    evalLaurent (Ell1.single g a) = mode (Multiplicative.toAdd g) a := by
  rw [evalLaurent, tsum_eq_single g]
  · rw [Ell1.single_apply_self]
  · intro b h
    rw [Ell1.single_apply_of_ne h, mode_zero]

omit [CompleteSpace A] in
theorem evalLaurent_one : evalLaurent (1 : Laurent A) = 1 := by
  have h : (1 : Laurent A) = Ell1.single 1 1 := by ext g; simp [Ell1.one_apply]
  rw [h, evalLaurent_single]
  exact mode_one

theorem evalLaurent_mul (a b : Laurent A) : evalLaurent (a*b) = evalLaurent a * evalLaurent b := by
  have hsingle (g h : Multiplicative ℤ) (u v : A) :
      evalLaurent (Ell1.single g u * Ell1.single h v) =
        evalLaurent (Ell1.single g u) * evalLaurent (Ell1.single h v) := by
    rw [Ell1.single_mul_single, evalLaurent_single, evalLaurent_single, evalLaurent_single, mode_mul]
    rfl
  have hleft (g : Multiplicative ℤ) (u : A) : ∀ b : Laurent A,
      evalLaurent (Ell1.single g u * b) = evalLaurent (Ell1.single g u) * evalLaurent b := by
    intro b
    have hb := b.hasSum_single
    have h₁ := (hb.mul_left (Ell1.single g u)).map (evalLaurentL (A := A)).toLinearMap.toAddMonoidHom
      evalLaurentL.continuous
    have h₂ := (hb.map (evalLaurentL (A := A)).toLinearMap.toAddMonoidHom evalLaurentL.continuous).mul_left
      (evalLaurent (Ell1.single g u))
    refine h₁.unique ?_
    convert h₂ using 1
    · funext h
      exact hsingle g h u (b h)
    · rfl
  have ha := a.hasSum_single
  have h₁ := (ha.mul_right b).map (evalLaurentL (A := A)).toLinearMap.toAddMonoidHom evalLaurentL.continuous
  have h₂ := (ha.map (evalLaurentL (A := A)).toLinearMap.toAddMonoidHom evalLaurentL.continuous).mul_right
    (evalLaurent b)
  refine h₁.unique ?_
  convert h₂ using 1
  · funext g
    exact hleft g (a g) b
  · rfl

theorem integral_fourier_mode (n : ℤ) : ∫ t : LoopCircle, fourier n t ∂AddCircle.haarAddCircle =
    if n = 0 then (1 : ℂ) else 0 := by
  split_ifs with h
  · subst n
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index h zero_lt_one)

theorem coefficient_mode (k n : ℤ) (a : A) :
    fourierCoeff (mode n a) k = if n = k then a else 0 := by
  unfold fourierCoeff
  simp_rw [mode_apply, smul_smul, ← fourier_add]
  rw [integral_smul_const, integral_fourier_mode]
  by_cases h : n = k
  · subst n; simp
  · have hne : -k+n ≠ 0 := by omega
    simp [h, hne]

omit [CompleteSpace A] in
theorem norm_fourierCoeff_le (f : C(LoopCircle, A)) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  unfold fourierCoeff
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖) ?_).trans ?_
  · exact ae_of_all _ fun x => by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact ContinuousMap.norm_coe_le_norm _ _
  · simp

def coefficientL (n : ℤ) : C(LoopCircle, A) →L[ℂ] A :=
  ({ toFun f := fourierCoeff f n
     map_add' f g := congrFun (fourierCoeff.add
       (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
       (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))) n
     map_smul' c f := fourierCoeff.const_smul f c n } : C(LoopCircle, A) →ₗ[ℂ] A).mkContinuous 1
       (fun f => by simpa using norm_fourierCoeff_le f n)

theorem coeff_evalLaurent (a : Laurent A) (n : ℤ) : fourierCoeff (evalLaurent a) n = coeff a n := by
  change coefficientL n (evalLaurent a) = _
  rw [evalLaurent, (coefficientL n).map_tsum (summable_mode a), tsum_eq_single (Multiplicative.ofAdd n)]
  · change fourierCoeff (mode n (a (Multiplicative.ofAdd n))) n = _
    rw [coefficient_mode, ite_eq_left rfl]
    rfl
  · intro g hg
    change fourierCoeff (mode (Multiplicative.toAdd g) (a g)) n = 0
    rw [coefficient_mode]
    have hne : Multiplicative.toAdd g ≠ n := fun h => hg (Multiplicative.toAdd.injective h)
    simp [hne]

theorem evalLaurent_sub (a b : Laurent A) : evalLaurent (a-b) = evalLaurent a - evalLaurent b :=
  map_sub evalLaurentL a b

theorem evalLaurent_pow (a : Laurent A) (n : ℕ) : evalLaurent (a^n) = evalLaurent a^n := by
  induction n with
  | zero => simp [evalLaurent_one]
  | succ n ih => rw [pow_succ, evalLaurent_mul, ih, pow_succ]

theorem evalLaurent_sum {ι : Type*} (s : Finset ι) (f : ι → Laurent A) :
    evalLaurent (∑ i ∈ s, f i) = ∑ i ∈ s, evalLaurent (f i) :=
  map_sum evalLaurentL f s

theorem norm_le_of_radius_eval (a : Laurent A) {r : ℕ} (ha : radius a r) :
    ‖a‖ ≤ (2 * (r : ℝ) + 1) * ‖evalLaurent a‖ := by
  let t := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have h : (∑' k : ℤ, ‖coeff a k‖) = ∑ k ∈ t, ‖coeff a k‖ := tsum_eq_sum (s := t) fun k hk => by
    have hkr : k < -(r : ℤ) ∨ (r : ℤ) < k := by
      rw [Finset.mem_Icc, not_and_or] at hk
      omega
    rw [ha k hkr, norm_zero]
  have hc : (t.card : ℝ) = 2 * (r : ℝ) + 1 := by
    change ((Finset.Icc (-(r : ℤ)) (r : ℤ)).card : ℝ) = _
    rw [Int.card_Icc]
    have he : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2*r+1 := by omega
    rw [he]
    push_cast
    ring
  calc
    ‖a‖ = ∑' k : ℤ, ‖coeff a k‖ := by
      rw [Ell1.norm_eq_tsum]
      exact ((Equiv.refl ℤ : ℤ ≃ Multiplicative ℤ).tsum_eq (fun g => ‖a g‖)).symm
    _ = ∑ k ∈ t, ‖coeff a k‖ := h
    _ ≤ ∑ _k ∈ t, ‖evalLaurent a‖ := Finset.sum_le_sum fun k _ => by
      rw [← coeff_evalLaurent a k]
      exact norm_fourierCoeff_le _ _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]

def scalarPolynomial (c : ℤ →₀ ℂ) : C(LoopCircle, ℂ) := c.sum fun k u => u • fourier k

theorem exists_scalarPolynomial (f : C(LoopCircle, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℤ →₀ ℂ, ‖scalarPolynomial c - f‖ < ε := by
  let S := Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))
  have hd : Dense (S : Set C(LoopCircle, ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top
  obtain ⟨g, hg, hgf⟩ := Metric.mem_closure_iff.mp (hd f) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  exact ⟨c, by rw [scalarPolynomial, hc, ← dist_eq_norm, dist_comm]; exact hgf⟩

def synthesis (c : ℤ →₀ ℂ) (a : A) : Laurent A :=
  ∑ k ∈ c.support, Ell1.single (Multiplicative.ofAdd k) (c k • a)

theorem continuous_synthesis (c : ℤ →₀ ℂ) : Continuous (synthesis c : A → Laurent A) :=
  continuous_finsetSum _ fun k _ => (Ell1.continuous_single (Multiplicative.ofAdd k)).comp
    (continuous_const.smul continuous_id)

theorem evalLaurent_synthesis_apply (c : ℤ →₀ ℂ) (a : A) (t : LoopCircle) :
    evalLaurent (synthesis c a) t = scalarPolynomial c t • a := by
  rw [synthesis, evalLaurent_sum, scalarPolynomial, Finsupp.sum]
  simp only [ContinuousMap.sum_apply, evalLaurent_single, mode_apply, ContinuousMap.smul_apply,
    Finset.sum_smul, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  rfl

theorem radius_synthesis (c : ℤ →₀ ℂ) (a : A) {r : ℕ}
    (hc : ∀ k ∈ c.support, k.natAbs ≤ r) : radius (synthesis c a) r := by
  intro k hk
  rw [coeff, synthesis, Ell1.coe_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hkj : k ≠ j := by
    intro e
    subst j
    have h := hc k hj
    omega
  exact Ell1.single_apply_of_ne (fun e => hkj (Multiplicative.ofAdd.injective e)) _

omit [NormedAlgebra ℂ A] in
theorem radius_sum_approx {ι : Type*} (s : Finset ι) {a : ι → Laurent A} {r : ℕ}
    (ha : ∀ j ∈ s, radius (a j) r) : radius (∑ j ∈ s, a j) r := by
  intro k hk
  rw [coeff, Ell1.coe_sum]
  exact Finset.sum_eq_zero fun j hj => ha j hj k hk

section Uniform

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Set

theorem exists_uniform_laurentApprox {f : X → C(LoopCircle,A)} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (q : X → Laurent A), Continuous q ∧
      (∀ x, radius (q x) r) ∧ (∀ x, ‖evalLaurent (q x) - f x‖ < ε) ∧
      (∀ x y, f x = f y → q x = q y) := by
  classical
  obtain ⟨M,hM⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (x : X) (t : LoopCircle) : ‖f x t‖ ≤ B :=
    (ContinuousMap.norm_coe_le_norm _ _).trans ((hM _ ⟨x,rfl⟩).trans (le_max_left _ _))
  have hEval : Continuous (fun w : LoopCircle × X => f w.2 w.1) :=
    continuous_eval.comp ((hf.comp continuous_snd).prodMk continuous_fst)
  have hU (t : LoopCircle) : ∀ᶠ y in 𝓝 t, ∀ x : X, ‖f x t-f x y‖ < ε/4 := by
    have h : ∀ᶠ y in 𝓝 t, ∀ x ∈ (univ : Set X), ‖f x t-f x y‖ < ε/4 := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hcont : Continuous (fun w : LoopCircle × X => ‖f w.2 t-f w.2 w.1‖) :=
        (((continuous_eval_const t).comp (hf.comp continuous_snd)).sub hEval).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simp; linarith : ‖f x t-f x t‖ < ε/4))
    simpa using h
  have hV (t : LoopCircle) : ∃ U : Set LoopCircle, U ⊆ {y | ∀ x : X, ‖f x t-f x y‖ < ε/4} ∧
      IsOpen U ∧ t ∈ U := mem_nhds_iff.mp (hU t)
  choose U hsub hopen hmem using hV
  have hc : (univ : Set LoopCircle) ⊆ ⋃ t, U t := fun t _ => mem_iUnion.mpr ⟨t,hmem t⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hopen hc
  let U' (i : ↥F) := U i.val
  have hcover : (univ : Set LoopCircle) ⊆ ⋃ i, U' i := by
    intro t ht
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hF ht)
    obtain ⟨hxF,hxt⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨x,hxF⟩,hxt⟩
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ U' (fun i => hopen _) (locallyFinite_of_finite U') hcover
  let ψ (i : ↥F) : C(LoopCircle,ℂ) := ⟨fun t => (φ i t : ℂ), Complex.continuous_ofReal.comp (φ i).continuous⟩
  let η := ε / (4 * ((F.card : ℝ)+1) * (B+1))
  have hη : 0 < η := by positivity
  choose c hc using fun i : ↥F => exists_scalarPolynomial (ψ i) hη
  let R := (Finset.univ.biUnion fun i : ↥F => (c i).support).sup Int.natAbs
  let q (x : X) := ∑ i : ↥F, synthesis (c i) (f x i.val)
  have hq : Continuous q := continuous_finsetSum _ fun i _ => (continuous_synthesis (c i)).comp
    ((continuous_eval_const i.val).comp hf)
  refine ⟨R,q,hq,?_,?_,?_⟩
  · intro x
    apply radius_sum_approx
    intro i _
    apply radius_synthesis
    intro k hk
    apply Finset.le_sup
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩
  · intro x
    have hφsum (t : LoopCircle) : ∑ i : ↥F, φ i t = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ t)
    have hψsum (t : LoopCircle) : ∑ i : ↥F, ψ i t = 1 := by
      change ∑ i : ↥F, (φ i t : ℂ) = 1
      rw [← Complex.ofReal_sum, hφsum, Complex.ofReal_one]
    have hp (t : LoopCircle) : ‖evalLaurent (q x) t - f x t‖ ≤ ε/2 := by
      have he : evalLaurent (q x) t - f x t =
          (∑ i : ↥F, (scalarPolynomial (c i) t - ψ i t) • f x i.val) +
            ∑ i : ↥F, ψ i t • (f x i.val-f x t) := by
        simp only [q, evalLaurent_sum, ContinuousMap.sum_apply, evalLaurent_synthesis_apply,
          sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hψsum, one_smul]
        abel
      have h₁ : ‖∑ i : ↥F, (scalarPolynomial (c i) t-ψ i t) • f x i.val‖ ≤ ε/4 := by
        calc
          _ ≤ ∑ i : ↥F, ‖(scalarPolynomial (c i) t-ψ i t) • f x i.val‖ := norm_sum_le _ _
          _ ≤ ∑ _i : ↥F, η*B := Finset.sum_le_sum fun i _ => by
            rw [norm_smul]
            apply mul_le_mul _ (hb _ _) (norm_nonneg _) hη.le
            exact ((ContinuousMap.norm_coe_le_norm (scalarPolynomial (c i)-ψ i) t).trans_lt (hc i)).le
          _ = (F.card : ℝ) * (η*B) := by simp [nsmul_eq_mul]
          _ ≤ ε/4 := by
            dsimp [η]
            have hden : 0 < 4 * ((F.card : ℝ)+1) * (B+1) := by positivity
            field_simp [hden.ne']
            nlinarith [mul_nonneg hB (Nat.cast_nonneg (α := ℝ) F.card)]
      have h₂ : ‖∑ i : ↥F, ψ i t • (f x i.val-f x t)‖ ≤ ε/4 := by
        calc
          _ ≤ ∑ i : ↥F, ‖ψ i t • (f x i.val-f x t)‖ := norm_sum_le _ _
          _ ≤ ∑ i : ↥F, φ i t * (ε/4) := Finset.sum_le_sum fun i _ => by
            by_cases hz : φ i t = 0
            · simp [ψ,hz]
            · have ht : t ∈ U i.val := hφ i (subset_closure hz)
              rw [norm_smul]
              change ‖(φ i t : ℂ)‖ * _ ≤ _
              rw [Complex.norm_real, Real.norm_of_nonneg (φ.nonneg _ _)]
              exact mul_le_mul_of_nonneg_left ((hsub _ ht x).le) (φ.nonneg _ _)
          _ = ε/4 := by rw [← Finset.sum_mul,hφsum,one_mul]
      rw [he]
      exact (norm_add_le _ _).trans (by linarith)
    exact ((ContinuousMap.norm_le _ (by positivity)).2 hp).trans_lt (by linarith)
  · intro x y h
    simp only [q,h]

theorem evalLaurent_injective : Function.Injective (evalLaurent (A := A)) := by
  intro a b h
  ext g
  change coeff a (Multiplicative.toAdd g) = coeff b (Multiplicative.toAdd g)
  rw [← coeff_evalLaurent, ← coeff_evalLaurent, h]

omit [NormedAlgebra ℂ A] in
theorem radius_add_approx {a b : Laurent A} {r : ℕ} (ha : radius a r) (hb : radius b r) :
    radius (a+b) r := by
  intro k hk
  change coeff a k + coeff b k = 0
  rw [ha k hk, hb k hk, zero_add]

omit [NormedAlgebra ℂ A] in
theorem radius_sub_approx {a b : Laurent A} {r : ℕ} (ha : radius a r) (hb : radius b r) :
    radius (a-b) r := by
  intro k hk
  change coeff a k - coeff b k = 0
  rw [ha k hk, hb k hk, sub_zero]

theorem radius_smul_approx (c : ℂ) {a : Laurent A} {r : ℕ} (ha : radius a r) : radius (c • a) r := by
  intro k hk
  change c • coeff a k = 0
  rw [ha k hk, smul_zero]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem radius_mono_approx {a : Laurent A} {r s : ℕ} (ha : radius a r) (hrs : r ≤ s) : radius a s :=
  fun k hk => ha k (by omega)

theorem exists_relative_laurentApprox {f : I × X → C(LoopCircle,A)} (hf : Continuous f)
    {a₀ a₁ : X → Laurent A} (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (r₀ : ℕ)
    (hr₀ : ∀ x, radius (a₀ x) r₀) (hr₁ : ∀ x, radius (a₁ x) r₀)
    (h₀ : ∀ x, f (0,x) = evalLaurent (a₀ x)) (h₁ : ∀ x, f (1,x) = evalLaurent (a₁ x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (q : I × X → Laurent A), Continuous q ∧
      (∀ w, radius (q w) r) ∧ (∀ w, ‖evalLaurent (q w) - f w‖ < ε) ∧
      (∀ x, q (0,x) = a₀ x) ∧ (∀ x, q (1,x) = a₁ x) ∧
      (∀ x y, (∀ s : I, f (s,x) = f (s,y)) → ∀ s : I, q (s,x) = q (s,y)) := by
  obtain ⟨r,p,hp,hr,hc,he⟩ := exists_uniform_laurentApprox hf (by positivity : 0 < ε/4)
  let c (s : I) : ℂ := ((s : ℝ) : ℂ)
  let q (w : I × X) := p w + (1-c w.1) • (a₀ w.2-p (0,w.2)) + c w.1 • (a₁ w.2-p (1,w.2))
  have hcont : Continuous (fun w : I×X => c w.1) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hq : Continuous q := (hp.add ((continuous_const.sub hcont).smul
    ((ha₀.comp continuous_snd).sub (hp.comp (continuous_const.prodMk continuous_snd))))).add
      (hcont.smul ((ha₁.comp continuous_snd).sub (hp.comp (continuous_const.prodMk continuous_snd))))
  let R := max r r₀
  have hpr (w) : radius (p w) R := radius_mono_approx (hr w) (le_max_left _ _)
  have h₀r (x) : radius (a₀ x) R := radius_mono_approx (hr₀ x) (le_max_right _ _)
  have h₁r (x) : radius (a₁ x) R := radius_mono_approx (hr₁ x) (le_max_right _ _)
  refine ⟨R,q,hq,?_,?_,?_,?_,?_⟩
  · intro w
    exact radius_add_approx (radius_add_approx (hpr w)
      (radius_smul_approx _ (radius_sub_approx (h₀r _) (hpr _))))
        (radius_smul_approx _ (radius_sub_approx (h₁r _) (hpr _)))
  · intro w
    have hc₀ : ‖1-c w.1‖ ≤ 1 := by
      change ‖1-((w.1 : ℝ) : ℂ)‖ ≤ 1
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr w.1.property.2)]
      linarith [w.1.property.1]
    have hc₁ : ‖c w.1‖ ≤ 1 := by
      change ‖((w.1 : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg w.1.property.1]
      exact w.1.property.2
    have hb₀ : ‖evalLaurent (a₀ w.2-p (0,w.2))‖ ≤ ε/4 := by
      rw [evalLaurent_sub, ← h₀ w.2, ← norm_neg, neg_sub]
      exact (hc (0,w.2)).le
    have hb₁ : ‖evalLaurent (a₁ w.2-p (1,w.2))‖ ≤ ε/4 := by
      rw [evalLaurent_sub, ← h₁ w.2, ← norm_neg, neg_sub]
      exact (hc (1,w.2)).le
    have hdecomp : evalLaurent (q w)-f w = (evalLaurent (p w)-f w) +
        (1-c w.1) • evalLaurent (a₀ w.2-p (0,w.2)) +
          c w.1 • evalLaurent (a₁ w.2-p (1,w.2)) := by
      dsimp only [q]
      rw [evalLaurent_add, evalLaurent_add, evalLaurent_smul, evalLaurent_smul]
      abel
    rw [hdecomp]
    have he₀ : ‖(1-c w.1) • evalLaurent (a₀ w.2-p (0,w.2))‖ ≤ ε/4 := by
      rw [norm_smul]
      exact (mul_le_mul hc₀ hb₀ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have he₁ : ‖c w.1 • evalLaurent (a₁ w.2-p (1,w.2))‖ ≤ ε/4 := by
      rw [norm_smul]
      exact (mul_le_mul hc₁ hb₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmid := norm_add_le (evalLaurent (p w)-f w)
      ((1-c w.1) • evalLaurent (a₀ w.2-p (0,w.2)))
    exact (norm_add_le _ _).trans_lt (by linarith [(hc w).le])
  · intro x
    have h : c 0 = 0 := by simp [c]
    dsimp only [q]
    rw [h, sub_zero, one_smul, zero_smul, add_zero]
    abel
  · intro x
    have h : c 1 = 1 := by simp [c]
    dsimp only [q]
    rw [h, sub_self, zero_smul, one_smul, add_zero]
    abel
  · intro x y h s
    have ha₀eq : a₀ x = a₀ y := evalLaurent_injective ((h₀ x).symm.trans ((h 0).trans (h₀ y)))
    have ha₁eq : a₁ x = a₁ y := evalLaurent_injective ((h₁ x).symm.trans ((h 1).trans (h₁ y)))
    simp only [q,ha₀eq,ha₁eq,he (s,x) (s,y) (h s), he (0,x) (0,y) (h 0),he (1,x) (1,y) (h 1)]

end Uniform

section ClosedLoop

variable {V : Type*} [NormedAddCommGroup V]

def intervalExtend (f : C(I,V)) (t : ℝ) : V :=
  if h : t ∈ Set.Icc (0 : ℝ) 1 then f ⟨t,h⟩ else f 0

theorem intervalExtend_apply (f : C(I,V)) (t : I) : intervalExtend f t = f t := by
  simp [intervalExtend, t.property]

def descendLoop (f : C(I,V)) (h : f 0 = f 1) : C(LoopCircle,V) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (intervalExtend f)
  continuous_toFun := by
    apply AddCircle.liftIco_zero_continuous
    · have h₀ := intervalExtend_apply f (0 : I)
      have h₁ := intervalExtend_apply f (1 : I)
      exact h₀.trans (h.trans h₁.symm)
    · apply continuousOn_iff_continuous_domRestrict.mpr
      convert f.continuous using 1
      ext x
      exact intervalExtend_apply f x

theorem descendLoop_apply (f : C(I,V)) (h : f 0 = f 1) (t : I) :
    descendLoop f h ((t : ℝ) : LoopCircle) = f t := by
  by_cases ht : t = 1
  · subst t
    have hz : ((1 : ℝ) : LoopCircle) = ((0 : ℝ) : LoopCircle) := by
      simp
    change AddCircle.liftIco 1 0 (intervalExtend f) ((1 : ℝ) : LoopCircle) = _
    rw [hz, AddCircle.liftIco_zero_coe_apply (by simp : (0 : ℝ) ∈ Set.Ico 0 1)]
    exact (intervalExtend_apply f (0 : I)).trans h
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
    change AddCircle.liftIco 1 0 (intervalExtend f) ((t : ℝ) : LoopCircle) = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1,hlt⟩]
    exact intervalExtend_apply f t

theorem loopCircle_surjective : Function.Surjective (fun t : I => ((t : ℝ) : LoopCircle)) := by
  intro x
  have h : x ∈ ((fun t : ℝ => (t : LoopCircle)) '' Set.Icc (0 : ℝ) 1) := by
    rw [show ((fun t : ℝ => (t : LoopCircle)) '' Set.Icc (0 : ℝ) 1) = Set.univ from by
      simpa using AddCircle.coe_image_Icc_eq (1 : ℝ) (0 : ℝ)]
    trivial
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨⟨t,ht⟩,rfl⟩

theorem norm_descendLoop_sub (f g : C(I,V)) (hf : f 0=f 1) (hg : g 0=g 1) :
    ‖descendLoop f hf - descendLoop g hg‖ ≤ ‖f-g‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  obtain ⟨s,rfl⟩ := loopCircle_surjective t
  change ‖descendLoop f hf ((s:ℝ):LoopCircle)-descendLoop g hg ((s:ℝ):LoopCircle)‖ ≤ _
  rw [descendLoop_apply,descendLoop_apply]
  exact ContinuousMap.norm_coe_le_norm (f-g) s

def closedLoopDescend : {f : C(I,V) // f 0=f 1} → C(LoopCircle,V) := fun f => descendLoop f.1 f.2

theorem continuous_closedLoopDescend : Continuous (closedLoopDescend (V := V)) := by
  apply (show LipschitzWith 1 (closedLoopDescend (V := V)) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  change dist (descendLoop f.1 f.2) (descendLoop g.1 g.2) ≤ 1*dist f.1 g.1
  simpa [dist_eq_norm] using norm_descendLoop_sub f.1 g.1 f.2 g.2

def closedLoopFamily {X : Type*} [TopologicalSpace X] (F : C(X × I,V))
    (h : ∀ x, F (x,0)=F (x,1)) : X → C(LoopCircle,V) :=
  fun x => descendLoop (F.curry x) (h x)

theorem continuous_closedLoopFamily {X : Type*} [TopologicalSpace X] (F : C(X × I,V))
    (h : ∀ x, F (x,0)=F (x,1)) : Continuous (closedLoopFamily F h) :=
  continuous_closedLoopDescend.comp (F.curry.continuous.subtype_mk h)

theorem closedLoopFamily_apply {X : Type*} [TopologicalSpace X] (F : C(X × I,V))
    (h : ∀ x, F (x,0)=F (x,1)) (x : X) (t : I) :
    closedLoopFamily F h x ((t:ℝ):LoopCircle) = F (x,t) :=
  descendLoop_apply _ _ _

end ClosedLoop

theorem evalLaurent_monomial_apply (p : A) (k : ℤ) (t : LoopCircle) :
    evalLaurent (monomial p k) t = 1-p + fourier k t • p := by
  rw [monomial, evalLaurent_add, evalLaurent_single, evalLaurent_single]
  change mode 0 (1-p) t + mode k p t = _
  rw [mode_apply, mode_apply, fourier_zero, one_smul]

theorem evalLaurent_monomial_interval (p : A) (k : ℤ) (t : I) :
    evalLaurent (monomial p k) ((t : ℝ) : LoopCircle) =
      1-p + Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℝ) : ℂ)) • p := by
  rw [evalLaurent_monomial_apply, fourier_coe_apply]
  norm_num

section Reality

theorem evalLaurent_apply_tsum (a : Laurent A) (t : LoopCircle) :
    evalLaurent a t = ∑' g : Multiplicative ℤ, fourier (Multiplicative.toAdd g) t • a g := by
  change ContinuousMap.evalCLM ℂ t (evalLaurent a) = _
  rw [evalLaurent, (ContinuousMap.evalCLM ℂ t).map_tsum (summable_mode a)]
  rfl

theorem summable_evalLaurent (a : Laurent A) (t : LoopCircle) :
    Summable (fun g : Multiplicative ℤ => fourier (Multiplicative.toAdd g) t • a g) :=
  (summable_mode a).map (ContinuousMap.evalCLM ℂ t) (ContinuousMap.evalCLM ℂ t).continuous

def conjugateLaurent (C : A →L[ℝ] A) : Laurent A →+ Laurent A :=
  Ell1.mapAdd (Multiplicative ℤ) C.toLinearMap.toAddMonoidHom
    ⟨‖C‖, C.le_opNorm⟩

theorem conjugateLaurent_apply (C : A →L[ℝ] A) (a : Laurent A) (g : Multiplicative ℤ) :
    conjugateLaurent C a g = C (a g) := rfl

theorem continuous_conjugateLaurent (C : A →L[ℝ] A) : Continuous (conjugateLaurent C) :=
  Ell1.continuous_mapAdd _ _

theorem radius_conjugateLaurent (C : A →L[ℝ] A) {a : Laurent A} {r : ℕ} (ha : radius a r) :
    radius (conjugateLaurent C a) r := by
  intro k hk
  change C (coeff a k) = 0
  rw [ha k hk, map_zero]

theorem evalLaurent_conjugateLaurent (C : A →L[ℝ] A)
    (hC : ∀ (z : ℂ) (a : A), C (z • a) = star z • C a) (a : Laurent A) (t : LoopCircle) :
    evalLaurent (conjugateLaurent C a) t = C (evalLaurent a (-t)) := by
  rw [evalLaurent_apply_tsum, evalLaurent_apply_tsum, C.map_tsum (summable_evalLaurent a (-t))]
  apply tsum_congr
  intro g
  rw [conjugateLaurent_apply, hC]
  have h : fourier (Multiplicative.toAdd g) (-t) = star (fourier (Multiplicative.toAdd g) t) := by
    rw [fourier_apply, zsmul_neg, fourier_neg']
    rfl
  rw [h, star_star]

def realityAverage (C : A →L[ℝ] A) (a : Laurent A) : Laurent A :=
  ((1/2 : ℂ)) • (a + conjugateLaurent C a)

theorem continuous_realityAverage (C : A →L[ℝ] A) : Continuous (realityAverage C) := by
  unfold realityAverage
  exact (continuous_const (y := (1/2 : ℂ))).smul (continuous_id.add (continuous_conjugateLaurent C))

theorem radius_realityAverage (C : A →L[ℝ] A) {a : Laurent A} {r : ℕ} (ha : radius a r) :
    radius (realityAverage C a) r :=
  radius_smul_approx _ (radius_add_approx ha (radius_conjugateLaurent C ha))

theorem realityAverage_of_fixed (C : A →L[ℝ] A) (a : Laurent A)
    (ha : ∀ g, C (a g) = a g) : realityAverage C a = a := by
  ext g
  change (1/2 : ℂ) • (a g + C (a g)) = a g
  rw [ha]
  module

theorem norm_realityAverage_error (C : A →L[ℝ] A)
    (hC : ∀ (z : ℂ) (a : A), C (z • a) = star z • C a)
    (a : Laurent A) (f : C(LoopCircle,A)) (hf : ∀ t, C (f (-t)) = f t) :
    ‖evalLaurent (realityAverage C a)-f‖ ≤ (1+‖C‖)*‖evalLaurent a-f‖/2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have he : evalLaurent (realityAverage C a) t-f t =
      (1/2 : ℂ) • ((evalLaurent a t-f t) + C (evalLaurent a (-t)-f (-t))) := by
    dsimp only [realityAverage]
    rw [evalLaurent_smul, evalLaurent_add]
    change (1/2 : ℂ) • (evalLaurent a t+evalLaurent (conjugateLaurent C a) t)-f t = _
    rw [evalLaurent_conjugateLaurent C hC, map_sub, hf]
    module
  change ‖evalLaurent (realityAverage C a) t-f t‖ ≤ _
  rw [he, norm_smul]
  have hn : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
  rw [hn]
  have h₁ : ‖evalLaurent a t-f t‖ ≤ ‖evalLaurent a-f‖ := ContinuousMap.norm_coe_le_norm (evalLaurent a-f) t
  have h₂ : ‖C (evalLaurent a (-t)-f (-t))‖ ≤ ‖C‖*‖evalLaurent a-f‖ :=
    (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (evalLaurent a-f) (-t)) (norm_nonneg _))
  have h := norm_add_le (evalLaurent a t-f t) (C (evalLaurent a (-t)-f (-t)))
  linarith

end Reality

section RealCoefficients

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
open Bost.KTheory

def cplxConjugation : Cplx E →L[ℝ] Cplx E :=
  ({ toFun a := ⟨a.re,-a.im⟩
     map_add' a b := by ext <;> simp [add_comm]
     map_smul' r a := by ext <;> simp } : Cplx E →ₗ[ℝ] Cplx E).mkContinuous 2
    (fun a => (Cplx.norm_le_l1 ⟨a.re,-a.im⟩).trans (by
      change 2*(‖a.re‖+‖-a.im‖) ≤ 2*‖a‖
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_left (Cplx.l1_le_norm a) zero_le_two))

omit [CompleteSpace E] in
theorem cplxConjugation_apply (a : Cplx E) : cplxConjugation a = ⟨a.re,-a.im⟩ := rfl

omit [CompleteSpace E] in
theorem cplxConjugation_smul (z : ℂ) (a : Cplx E) :
    cplxConjugation (z • a) = star z • cplxConjugation a := by
  ext <;> simp [cplxConjugation_apply, sub_eq_add_neg]; abel

theorem realityAverage_im_zero (a : Laurent (Cplx E)) (g : Multiplicative ℤ) :
    (realityAverage cplxConjugation a g).im = 0 := by
  change ((1/2 : ℂ) • (a g+cplxConjugation (a g))).im = 0
  simp [cplxConjugation_apply]

theorem exists_relative_real_laurentApprox {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : I×X → C(LoopCircle,Cplx E)} (hf : Continuous f)
    (hfreal : ∀ w t, cplxConjugation (f w (-t)) = f w t)
    {a₀ a₁ : X → Laurent (Cplx E)} (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (r₀ : ℕ)
    (hr₀ : ∀ x, radius (a₀ x) r₀) (hr₁ : ∀ x, radius (a₁ x) r₀)
    (him₀ : ∀ x g, (a₀ x g).im=0) (him₁ : ∀ x g, (a₁ x g).im=0)
    (h₀ : ∀ x, f (0,x)=evalLaurent (a₀ x)) (h₁ : ∀ x, f (1,x)=evalLaurent (a₁ x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (q : I×X → Laurent (Cplx E)), Continuous q ∧
      (∀ w, radius (q w) r) ∧ (∀ w g, (q w g).im=0) ∧ (∀ w, ‖evalLaurent (q w)-f w‖ < ε) ∧
      (∀ x, q (0,x)=a₀ x) ∧ (∀ x, q (1,x)=a₁ x) ∧
      (∀ x y, (∀ s : I, f (s,x)=f (s,y)) → ∀ s : I, q (s,x)=q (s,y)) := by
  let C := cplxConjugation (E := E)
  let η := ε/(1+‖C‖)
  have hη : 0 < η := by positivity
  obtain ⟨r,p,hp,hr,he,hp₀,hp₁,hrel⟩ := exists_relative_laurentApprox hf ha₀ ha₁ r₀ hr₀ hr₁ h₀ h₁ hη
  let q := fun w => realityAverage C (p w)
  refine ⟨r,q,(continuous_realityAverage C).comp hp,fun w => radius_realityAverage C (hr w),
    fun w g => realityAverage_im_zero (p w) g,?_,?_,?_,?_⟩
  · intro w
    have h := norm_realityAverage_error C cplxConjugation_smul (p w) (f w) (hfreal w)
    exact h.trans_lt (by
      have hpos : 0 < 1+‖C‖ := by positivity
      have hh := mul_lt_mul_of_pos_left (he w) hpos
      have heη : (1+‖C‖)*η=ε := by dsimp [η]; field_simp
      rw [heη] at hh
      linarith)
  · intro x
    change realityAverage C (p (0,x)) = a₀ x
    rw [hp₀]
    exact realityAverage_of_fixed C _ fun g => by ext <;> simp [C,cplxConjugation_apply,him₀]
  · intro x
    change realityAverage C (p (1,x)) = a₁ x
    rw [hp₁]
    exact realityAverage_of_fixed C _ fun g => by ext <;> simp [C,cplxConjugation_apply,him₁]
  · intro x y h s
    exact congrArg (realityAverage C) (hrel x y h s)

def cplxInclRingHom : E →+* Cplx E where
  toFun := Cplx.incl
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := rfl
  map_mul' := map_mul _

omit [CompleteSpace E] in
theorem norm_cplxIncl_le (a : E) : ‖cplxInclRingHom a‖ ≤ 2*‖a‖ := by
  refine (Cplx.norm_le_l1 (cplxInclRingHom a)).trans ?_
  change 2*(‖a‖+‖(0:E)‖) ≤ 2*‖a‖
  simp

def complexifyLaurent : Laurent E →+* Laurent (Cplx E) :=
  Ell1.map (Multiplicative ℤ) cplxInclRingHom ⟨2,norm_cplxIncl_le⟩

def cplxRealAddHom : Cplx E →+ E where
  toFun := Cplx.re
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CompleteSpace E] in
theorem norm_cplxRealAddHom_le (a : Cplx E) : ‖cplxRealAddHom a‖ ≤ 1*‖a‖ := by
  change ‖a.re‖ ≤ 1*‖a‖
  rw [one_mul]
  exact Cplx.norm_re_le a

def realPartLaurent : Laurent (Cplx E) →+ Laurent E :=
  Ell1.mapAdd (Multiplicative ℤ) cplxRealAddHom ⟨1,norm_cplxRealAddHom_le⟩

theorem continuous_realPartLaurent : Continuous (realPartLaurent (E := E)) :=
  Ell1.continuous_mapAdd _ _

theorem continuous_complexifyLaurent : Continuous (complexifyLaurent (E := E)) :=
  Ell1.continuous_map _ _

theorem complexifyLaurent_apply (a : Laurent E) (g : Multiplicative ℤ) :
    complexifyLaurent a g = Cplx.incl (a g) := rfl

theorem realPartLaurent_apply (a : Laurent (Cplx E)) (g : Multiplicative ℤ) :
    realPartLaurent a g = (a g).re := rfl

theorem norm_realPartLaurent_le (a : Laurent (Cplx E)) : ‖realPartLaurent a‖ ≤ ‖a‖ := by
  rw [Ell1.norm_eq_tsum, Ell1.norm_eq_tsum]
  exact (realPartLaurent a).summable_norm.tsum_le_tsum
    (fun g => by rw [realPartLaurent_apply]; exact Cplx.norm_re_le _) a.summable_norm

theorem complexifyLaurent_realPartLaurent (a : Laurent (Cplx E)) (h : ∀ g, (a g).im=0) :
    complexifyLaurent (realPartLaurent a) = a := by
  apply Ell1.ext
  intro g
  change Cplx.incl (a g).re = a g
  ext <;> simp [h]

theorem realPartLaurent_complexifyLaurent (a : Laurent E) : realPartLaurent (complexifyLaurent a) = a := by
  ext g
  rfl

theorem complexifyLaurent_injective : Function.Injective (complexifyLaurent (E := E)) :=
  fun a b h => by simpa only [realPartLaurent_complexifyLaurent] using congrArg realPartLaurent h

theorem radius_realPartLaurent {a : Laurent (Cplx E)} {r : ℕ} (ha : radius a r) : radius (realPartLaurent a) r := by
  intro k hk
  change (coeff a k).re=0
  rw [ha k hk]
  rfl

theorem radius_complexifyLaurent {a : Laurent E} {r : ℕ} (ha : radius a r) : radius (complexifyLaurent a) r := by
  intro k hk
  change Cplx.incl (coeff a k)=0
  rw [ha k hk, map_zero]

theorem norm_le_complexifyLaurent (a : Laurent E) : ‖a‖ ≤ ‖complexifyLaurent a‖ := by
  simpa only [realPartLaurent_complexifyLaurent] using norm_realPartLaurent_le (complexifyLaurent a)

end RealCoefficients

end Bost.KTheory.Toeplitz
