module

public import Bost.Analytic.ContinuousSectionSpan
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

noncomputable section
open Set Filter Topology Metric
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.KK.Suspension

section Bound

variable {Y V W : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedAddCommGroup W]

def ofBound (f : Y → V) (hf : Continuous f) (r : C₀(Y, W)) (C : ℝ) (h : ∀ t, ‖f t‖ ≤ C * ‖r t‖) :
    C₀(Y, V) where
  toFun := f
  continuous_toFun := hf
  zero_at_infty' := by
    have ht : Tendsto (fun t : Y => r t) (cocompact Y) (𝓝 (0 : W)) :=
      ZeroAtInftyContinuousMapClass.zero_at_infty r
    have hr : Tendsto (fun t => C * ‖r t‖) (cocompact Y) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := C)).mul ht.norm
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hr).2 ε hε] with x hx
    rw [dist_zero_right]
    exact (h x).trans_lt hx

@[simp] theorem ofBound_apply (f : Y → V) (hf : Continuous f) (r : C₀(Y, W)) (C : ℝ)
    (h : ∀ t, ‖f t‖ ≤ C * ‖r t‖) (t : Y) : ofBound f hf r C h t = f t := rfl

theorem norm_apply_le (v : C₀(Y, V)) (t : Y) : ‖v t‖ ≤ ‖v‖ := v.toBCF.norm_coe_le_norm t

theorem continuous_apply (t : Y) : Continuous fun v : C₀(Y, V) => v t := by
  have h : Continuous fun f : Y →ᵇ V => f t := continuous_eval_const t
  exact h.comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous

theorem continuous_eval : Continuous fun p : C₀(Y, V) × Y => p.1 p.2 := by
  have h : Continuous fun p : (Y →ᵇ V) × Y => p.1 p.2 := ContinuousEval.continuous_eval
  exact h.comp ((ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_fst).prodMk
    continuous_snd)

end Bound

section Field

variable {𝕜 Y V W : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

def fieldFun (T : Y →ᵇ (V →L[𝕜] W)) (v : C₀(Y, V)) : C₀(Y, W) :=
  ofBound (fun t => T t (v t)) (T.continuous.clm_apply v.continuous) v ‖T‖ fun t =>
    ((T t).le_opNorm (v t)).trans (mul_le_mul_of_nonneg_right (T.norm_coe_le_norm t) (norm_nonneg _))

theorem fieldFun_norm_le (T : Y →ᵇ (V →L[𝕜] W)) (v : C₀(Y, V)) : ‖fieldFun T v‖ ≤ ‖T‖ * ‖v‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg T) (norm_nonneg v))).mpr fun t =>
    ((T t).le_opNorm (v t)).trans
      (mul_le_mul (T.norm_coe_le_norm t) (norm_apply_le v t) (norm_nonneg _) (norm_nonneg T))

def field (T : Y →ᵇ (V →L[𝕜] W)) : C₀(Y, V) →L[𝕜] C₀(Y, W) :=
  ({ toFun := fieldFun T
     map_add' v w := ZeroAtInftyContinuousMap.ext fun t => map_add (T t) (v t) (w t)
     map_smul' r v := ZeroAtInftyContinuousMap.ext fun t => map_smul (T t) r (v t) } :
    C₀(Y, V) →ₗ[𝕜] C₀(Y, W)).mkContinuous ‖T‖ (fieldFun_norm_le T)

@[simp] theorem field_apply (T : Y →ᵇ (V →L[𝕜] W)) (v : C₀(Y, V)) (t : Y) :
    field T v t = T t (v t) := rfl

theorem norm_field_le (T : Y →ᵇ (V →L[𝕜] W)) : ‖field T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

def fieldCLM : (Y →ᵇ (V →L[𝕜] W)) →L[𝕜] (C₀(Y, V) →L[𝕜] C₀(Y, W)) := by
  let F : (Y →ᵇ (V →L[𝕜] W)) →ₗ[𝕜] (C₀(Y, V) →L[𝕜] C₀(Y, W)) :=
    { toFun := field
      map_add' _ _ := ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
      map_smul' _ _ := ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  refine LinearMap.mkContinuous (E := Y →ᵇ (V →L[𝕜] W)) (F := C₀(Y, V) →L[𝕜] C₀(Y, W)) F 1 fun T => ?_
  rw [one_mul]
  exact norm_field_le T

@[simp] theorem fieldCLM_apply (T : Y →ᵇ (V →L[𝕜] W)) : fieldCLM T = field T := rfl

def constField (T : V →L[𝕜] W) : C₀(Y, V) →L[𝕜] C₀(Y, W) := field (BoundedContinuousFunction.const Y T)

@[simp] theorem constField_apply (T : V →L[𝕜] W) (v : C₀(Y, V)) (t : Y) :
    constField T v t = T (v t) := rfl

end Field

section Weighted

variable {𝕜 Y V : Type*} [RCLike 𝕜] [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

def weighted (f : C₀(Y, 𝕜)) (v : V) : C₀(Y, V) :=
  ofBound (fun t => f t • v) (f.continuous.smul continuous_const) f ‖v‖ fun t =>
    (norm_smul (f t) v).trans_le (le_of_eq (mul_comm _ _))

@[simp] theorem weighted_apply (f : C₀(Y, 𝕜)) (v : V) (t : Y) : weighted f v t = f t • v := rfl

variable [LocallyCompactSpace Y] [T2Space Y]

theorem dense_weighted {K : Set V} (hK : Dense K) :
    Dense (Submodule.span 𝕜 {p : C₀(Y, V) | ∃ v ∈ K, ∃ g h : C₀(Y, 𝕜), weighted (g * star h) v = p} :
      Set C₀(Y, V)) := by
  intro F
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hev : ∀ᶠ t in cocompact Y, ‖F t‖ < ε / 3 := by
    have h := (ZeroAtInftyContinuousMapClass.zero_at_infty F).norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨L, hL, hLF⟩ := hasBasis_cocompact.eventually_iff.mp hev
  obtain ⟨χ, hχ1, -, hχc, hχI⟩ :=
    exists_continuous_one_zero_of_isCompact hL isClosed_empty (disjoint_empty L)
  let χ0 : C₀(Y, ℝ) := ⟨χ, hχc.is_zero_at_infty⟩
  have hχ0 (t : Y) : ‖χ0 t‖ = χ t := by
    change ‖χ t‖ = χ t
    rw [Real.norm_eq_abs, abs_of_nonneg (hχI t).1]
  have hχk : Continuous fun t => ((χ t : ℝ) : 𝕜) := RCLike.continuous_ofReal.comp χ.continuous
  let χk : C₀(Y, 𝕜) := ofBound (fun t => ((χ t : ℝ) : 𝕜)) hχk χ0 1 fun t => by
    rw [RCLike.norm_ofReal, one_mul, hχ0, abs_of_nonneg (hχI t).1]
  have hsq (t : Y) : ‖(((χ t : ℝ) : 𝕜) ^ 2)‖ ≤ χ t := by
    rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (hχI t).1]
    nlinarith [(hχI t).1, (hχI t).2]
  have hsq1 (t : Y) : χ t ≤ 1 := (hχI t).2
  let Φ₀ : C(OnePoint Y, V) → C₀(Y, V) := fun G =>
    ofBound (fun t => (((χ t : ℝ) : 𝕜) ^ 2) • G t) ((hχk.pow 2).smul (G.continuous.comp OnePoint.continuous_coe))
      χ0 ‖G‖ fun t => by
        rw [norm_smul, hχ0, mul_comm]
        exact mul_le_mul (G.norm_coe_le_norm _) (hsq t) (norm_nonneg _) (norm_nonneg _)
  have hΦ₀ (G : C(OnePoint Y, V)) : ‖Φ₀ G‖ ≤ 1 * ‖G‖ := by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_
    change ‖(((χ t : ℝ) : 𝕜) ^ 2) • G t‖ ≤ ‖G‖
    rw [norm_smul]
    calc _ ≤ 1 * ‖G‖ := mul_le_mul ((hsq t).trans (hsq1 t)) (G.norm_coe_le_norm _) (norm_nonneg _)
          zero_le_one
      _ = ‖G‖ := one_mul _
  let Φ : C(OnePoint Y, V) →L[𝕜] C₀(Y, V) :=
    ({ toFun := Φ₀
       map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => smul_add _ _ _
       map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => smul_comm _ _ _ } :
      C(OnePoint Y, V) →ₗ[𝕜] C₀(Y, V)).mkContinuous 1 hΦ₀
  let S := Submodule.span 𝕜 {p : C(OnePoint Y, V) | ∃ (v : V) (_ : v ∈ K) (f : C(OnePoint Y, 𝕜)),
    Bost.Analytic.weightedConstant f v = p}
  let T := Submodule.span 𝕜
    {p : C₀(Y, V) | ∃ v ∈ K, ∃ g h : C₀(Y, 𝕜), weighted (g * star h) v = p}
  have hST : S ≤ T.comap Φ.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, f, rfl⟩
    let g : C₀(Y, 𝕜) := ofBound (fun t => ((χ t : ℝ) : 𝕜) * f t)
      (hχk.mul (f.continuous.comp OnePoint.continuous_coe)) χ0 ‖f‖ fun t => by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hχI t).1, hχ0, mul_comm]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (hχI t).1
    refine Submodule.subset_span ⟨v, hv, g, χk, ZeroAtInftyContinuousMap.ext fun t => ?_⟩
    change (((χ t : ℝ) : 𝕜) * f t * star ((χ t : ℝ) : 𝕜)) • v = (((χ t : ℝ) : 𝕜) ^ 2) • (f t • v)
    rw [RCLike.star_def, RCLike.conj_ofReal, smul_smul]
    congr 1
    ring
  obtain ⟨G, hGS, hG⟩ := Metric.mem_closure_iff.mp
    (Bost.Analytic.dense_weightedConstants (𝕜 := 𝕜) hK (ZeroAtInftyContinuousMap.toOnePoint F))
    (ε / 3) (by positivity)
  refine ⟨Φ G, hST hGS, ?_⟩
  have h₁ : dist F (Φ (ZeroAtInftyContinuousMap.toOnePoint F)) ≤ ε / 3 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_
    change dist (F t) ((((χ t : ℝ) : 𝕜) ^ 2) • F t) ≤ ε / 3
    rw [dist_eq_norm]
    by_cases ht : t ∈ L
    · rw [hχ1 ht, Pi.one_apply, RCLike.ofReal_one, one_pow, one_smul, sub_self, norm_zero]
      positivity
    · have hF : ‖F t‖ < ε / 3 := hLF ht
      have hc : ‖(1 : 𝕜) - ((χ t : ℝ) : 𝕜) ^ 2‖ ≤ 1 := by
        rw [← RCLike.ofReal_pow, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
          abs_le]
        constructor <;> nlinarith [(hχI t).1, (hχI t).2]
      calc ‖F t - (((χ t : ℝ) : 𝕜) ^ 2) • F t‖ = ‖((1 : 𝕜) - ((χ t : ℝ) : 𝕜) ^ 2) • F t‖ := by
            rw [sub_smul, one_smul]
        _ ≤ 1 * ‖F t‖ := by rw [norm_smul]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ ε / 3 := by linarith
  have h₂ : dist (Φ (ZeroAtInftyContinuousMap.toOnePoint F)) (Φ G) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖Φ (ZeroAtInftyContinuousMap.toOnePoint F - G)‖
          ≤ 1 * ‖ZeroAtInftyContinuousMap.toOnePoint F - G‖ :=
            Φ.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) _
      _ < ε / 3 := by rw [one_mul, ← dist_eq_norm]; exact hG
  calc dist F (Φ G) ≤ dist F (Φ (ZeroAtInftyContinuousMap.toOnePoint F)) +
        dist (Φ (ZeroAtInftyContinuousMap.toOnePoint F)) (Φ G) := dist_triangle _ _ _
    _ < ε := by linarith

end Weighted

section Uniform

variable {P Y V W : Type*} [TopologicalSpace P] [TopologicalSpace Y] [T2Space Y]
  [NormedAddCommGroup V] [NormedAddCommGroup W]

theorem totallyBounded_range (v : C₀(Y, V)) : TotallyBounded (range v) :=
  (isCompact_range (ZeroAtInftyContinuousMap.toOnePoint v).continuous).totallyBounded.subset
    (by rintro _ ⟨t, rfl⟩; exact ⟨(t : OnePoint Y), rfl⟩)

theorem continuous_of_lipschitz_family (Φ : P → V → W) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ p x y, ‖Φ p x - Φ p y‖ ≤ L * ‖x - y‖) (hc : ∀ x, Continuous fun p => Φ p x)
    (v : C₀(Y, V)) (F : P → C₀(Y, W)) (hF : ∀ p t, F p t = Φ p (v t)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hδ : 0 < ε / (2 * L + 2) := by positivity
  obtain ⟨S, hS, hcov⟩ := Metric.totallyBounded_iff.mp (totallyBounded_range v) _ hδ
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ S, dist (Φ p y) (Φ p₀ y) < ε / (2 * L + 2) :=
    hS.eventually_all.mpr fun y _ => Metric.continuousAt_iff'.mp (hc y).continuousAt _ hδ
  filter_upwards [hev] with p hp
  have hlt : (2 * L + 1) * (ε / (2 * L + 2)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_) hlt
  change dist (F p t) (F p₀ t) ≤ _
  obtain ⟨y, hyS, hy⟩ := mem_iUnion₂.mp (hcov ⟨t, rfl⟩)
  have hy' : ‖v t - y‖ < ε / (2 * L + 2) := by rw [← dist_eq_norm]; exact hy
  rw [hF, hF, dist_eq_norm]
  have h₁ := hL p (v t) y
  have h₂ : ‖Φ p y - Φ p₀ y‖ < ε / (2 * L + 2) := by rw [← dist_eq_norm]; exact hp y hyS
  have h₃ := hL p₀ y (v t)
  rw [norm_sub_rev y (v t)] at h₃
  calc ‖Φ p (v t) - Φ p₀ (v t)‖
        = ‖(Φ p (v t) - Φ p y) + (Φ p y - Φ p₀ y) + (Φ p₀ y - Φ p₀ (v t))‖ := by
          congr 1
          abel
    _ ≤ ‖Φ p (v t) - Φ p y‖ + ‖Φ p y - Φ p₀ y‖ + ‖Φ p₀ y - Φ p₀ (v t)‖ := norm_add₃_le
    _ ≤ (2 * L + 1) * (ε / (2 * L + 2)) := by
      have h₄ : L * ‖v t - y‖ ≤ L * (ε / (2 * L + 2)) := mul_le_mul_of_nonneg_left hy'.le hL0
      nlinarith

end Uniform

section Exponential

variable {𝕜 P Y V : Type*} [NormedField 𝕜] [TopologicalSpace P] [CompactSpace P]
  [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

def toPaths (F : C₀(Y, C(P, V))) : C(P, C₀(Y, V)) where
  toFun s := ofBound (fun t => F t s) ((continuous_eval_const s).comp F.continuous) F 1 fun t => by
    rw [one_mul]
    exact (F t).norm_coe_le_norm s
  continuous_toFun := continuous_of_lipschitz_family (fun s (x : C(P, V)) => x s) 1 zero_le_one
    (fun s x y => by
      rw [one_mul, ← ContinuousMap.sub_apply]
      exact (x - y).norm_coe_le_norm s)
    (fun x => x.continuous) F _ fun _ _ => rfl

@[simp] theorem toPaths_apply (F : C₀(Y, C(P, V))) (s : P) (t : Y) : toPaths F s t = F t s := rfl

omit [CompactSpace P] [T2Space Y] in
theorem continuous_paths (F : C(P, C₀(Y, V))) : Continuous fun q : Y × P => F q.2 q.1 :=
  continuous_eval.comp ((F.continuous.comp continuous_snd).prodMk continuous_fst)

def ofPathsFun (F : C(P, C₀(Y, V))) : C(Y, C(P, V)) :=
  ContinuousMap.curry ⟨fun q : Y × P => F q.2 q.1, continuous_paths F⟩

def ofPaths (F : C(P, C₀(Y, V))) : C₀(Y, C(P, V)) where
  toFun := ofPathsFun F
  continuous_toFun := (ofPathsFun F).continuous
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / 4 := by positivity
    obtain ⟨S, hS, hcov⟩ := Metric.totallyBounded_iff.mp
      (isCompact_range F.continuous).totallyBounded _ hδ
    have hev : ∀ᶠ t in cocompact Y, ∀ y ∈ S, ‖(y : C₀(Y, V)) t‖ < ε / 4 :=
      hS.eventually_all.mpr fun y _ => by
        have h := (ZeroAtInftyContinuousMapClass.zero_at_infty y).norm
        rw [norm_zero] at h
        exact h.eventually (gt_mem_nhds hδ)
    filter_upwards [hev] with t ht
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : (0 : ℝ) ≤ ε / 2)).mpr fun s => ?_)
      (by linarith)
    change ‖F s t‖ ≤ ε / 2
    obtain ⟨y, hyS, hy⟩ := mem_iUnion₂.mp (hcov ⟨s, rfl⟩)
    have h₁ : ‖F s t - y t‖ ≤ ‖F s - y‖ := by
      rw [← ZeroAtInftyContinuousMap.sub_apply]
      exact norm_apply_le _ t
    have h₂ : ‖F s - y‖ < ε / 4 := by rw [← dist_eq_norm]; exact hy
    have h₃ := ht y hyS
    calc ‖F s t‖ ≤ ‖F s t - y t‖ + ‖y t‖ := by
          simpa only [sub_add_cancel] using norm_add_le (F s t - y t) (y t)
      _ ≤ ε / 2 := by linarith

omit [T2Space Y] in
@[simp] theorem ofPaths_apply (F : C(P, C₀(Y, V))) (t : Y) (s : P) : ofPaths F t s = F s t := rfl

theorem norm_toPaths_le (F : C₀(Y, C(P, V))) : ‖toPaths F‖ ≤ ‖F‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun s =>
    (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun t =>
      ((F t).norm_coe_le_norm s).trans (norm_apply_le F t)

omit [T2Space Y] in
theorem norm_ofPaths_le (F : C(P, C₀(Y, V))) : ‖ofPaths F‖ ≤ ‖F‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun t =>
    (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun s =>
      (norm_apply_le (F s) t).trans (F.norm_coe_le_norm s)

def pathsEquiv : C₀(Y, C(P, V)) ≃ₗᵢ[𝕜] C(P, C₀(Y, V)) where
  toFun := toPaths
  invFun := ofPaths
  left_inv _ := ZeroAtInftyContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  right_inv _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  norm_map' F := le_antisymm (norm_toPaths_le F) (by
    have h := norm_ofPaths_le (toPaths F)
    have he : ofPaths (toPaths F) = F :=
      ZeroAtInftyContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
    rw [he] at h
    exact h)

@[simp] theorem pathsEquiv_apply (F : C₀(Y, C(P, V))) (s : P) (t : Y) :
    pathsEquiv (𝕜 := 𝕜) F s t = F t s := rfl

end Exponential

end Bost.KK.Suspension
