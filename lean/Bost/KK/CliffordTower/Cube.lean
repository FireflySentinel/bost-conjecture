module

public import Bost.KK.CliffordTower.Product

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set ContinuousLinearMap CategoryTheory
open scoped BoundedContinuousFunction Kronecker

namespace Bost.KK.CliffordTower

open Analytic Statement

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

section Coordinates

variable {E : Type} [TopologicalSpace E] {n : ℕ}

theorem abs_div_sqrt_le (c : Fin n → C(E, ℝ)) (i : Fin n) (x : E) :
    |c i x / Real.sqrt (1 + ∑ j, c j x ^ 2)| ≤ 1 := by
  have h₀ : 0 < 1 + ∑ j, c j x ^ 2 := by positivity
  have h₁ : c i x ^ 2 ≤ ∑ j, c j x ^ 2 :=
    Finset.single_le_sum (f := fun j => c j x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (Real.sqrt_pos.2 h₀)]
  exact Real.abs_le_sqrt (by linarith)

def normalized (c : Fin n → C(E, ℝ)) (i : Fin n) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => c i x / Real.sqrt (1 + ∑ j, c j x ^ 2))
    ((c i).continuous.div
      (Real.continuous_sqrt.comp (continuous_const.add
        (continuous_finsetSum _ fun j _ => (c j).continuous.pow 2)))
      fun x => (Real.sqrt_pos.2 (by positivity)).ne')
    1 (abs_div_sqrt_le c i)

theorem normalized_apply (c : Fin n → C(E, ℝ)) (i : Fin n) (x : E) :
    normalized c i x = c i x / Real.sqrt (1 + ∑ j, c j x ^ 2) := rfl

def Proper (c : Fin n → C(E, ℝ)) : Prop :=
  Tendsto (fun x => ∑ j, c j x ^ 2) (cocompact E) atTop

theorem tendsto_normalized (c : Fin n → C(E, ℝ)) (hc : Proper c) :
    Tendsto (1 - ∑ i, normalized c i * normalized c i : E →ᵇ ℝ) (cocompact E) (𝓝 0) := by
  have h : ((1 - ∑ i, normalized c i * normalized c i : E →ᵇ ℝ) : E → ℝ) =
      fun x => (1 + ∑ j, c j x ^ 2)⁻¹ := by
    funext x
    have h₀ : 0 < 1 + ∑ j, c j x ^ 2 := by positivity
    have hs : ∑ i, normalized c i x * normalized c i x =
        (∑ j, c j x ^ 2) / (1 + ∑ j, c j x ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [normalized_apply, div_mul_div_comm, Real.mul_self_sqrt h₀.le, sq]
    rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sum_apply]
    change 1 - ∑ i, normalized c i x * normalized c i x = _
    rw [hs]
    field_simp
    ring
  rw [h]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hc)

def extend (c : Fin n → C(E, ℝ)) : Fin (n + 1) → C(E × ℝ, ℝ) :=
  Fin.snoc (α := fun _ => C(E × ℝ, ℝ)) (fun i => (c i).comp ⟨Prod.fst, continuous_fst⟩)
    ⟨Prod.snd, continuous_snd⟩

theorem extend_castSucc (c : Fin n → C(E, ℝ)) (i : Fin n) (p : E × ℝ) :
    extend c i.castSucc p = c i p.1 := by
  simp [extend]

theorem extend_last (c : Fin n → C(E, ℝ)) (p : E × ℝ) : extend c (Fin.last n) p = p.2 := by
  simp [extend]

theorem sum_extend (c : Fin n → C(E, ℝ)) (p : E × ℝ) :
    ∑ j, extend c j p ^ 2 = (∑ j, c j p.1 ^ 2) + p.2 ^ 2 := by
  rw [Fin.sum_univ_castSucc, extend_last]
  simp only [extend_castSucc]

theorem proper_extend (c : Fin n → C(E, ℝ)) (hc : Proper c) : Proper (extend c) := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨K, hK, h⟩ := hasBasis_cocompact.eventually_iff.mp (tendsto_atTop.1 hc M)
  refine hasBasis_cocompact.eventually_iff.mpr
    ⟨K ×ˢ Metric.closedBall 0 (Real.sqrt |M|), hK.prod (isCompact_closedBall _ _), fun p hp => ?_⟩
  rw [sum_extend]
  by_cases h₁ : p.1 ∈ K
  · have h₂ : Real.sqrt |M| < |p.2| := by
      have h₃ : p.2 ∉ Metric.closedBall (0 : ℝ) (Real.sqrt |M|) := fun h₃ => hp ⟨h₁, h₃⟩
      rwa [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at h₃
    have h₄ : |M| < p.2 ^ 2 := by
      have h₅ := pow_lt_pow_left₀ h₂ (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (abs_nonneg M), sq_abs] at h₅
    have h₆ : 0 ≤ ∑ j, c j p.1 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [le_abs_self M]
  · exact (h h₁).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem tendsto_inv_sq : Tendsto (fun s : ℝ => (1 + s ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 ?_)
  have h := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  refine h.congr fun s => ?_
  change ‖s‖ ^ 2 = s ^ 2
  rw [Real.norm_eq_abs, sq_abs]

omit [TopologicalSpace E] in
theorem uniform_of_bound {K : Set E} {f : ℝ → E → ℝ} (g : ℝ → ℝ)
    (hg : Tendsto g (cocompact ℝ) (𝓝 0)) (h : ∀ s, ∀ x ∈ K, |f s x| ≤ g s) :
    TendstoUniformlyOn f (fun _ => 0) (cocompact ℝ) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hg.eventually (gt_mem_nhds hε)] with s hs x hx
  rw [dist_zero_left, Real.norm_eq_abs]
  exact (h s x hx).trans_lt hs

theorem bound_on (c : Fin n → C(E, ℝ)) {K : Set E} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ∑ j, c j x ^ 2 ≤ R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => ∑ j, c j x ^ 2)
    (continuous_finsetSum _ fun j _ => (c j).continuous.pow 2).continuousOn
  exact ⟨max R 0, le_max_right _ _, fun x hx =>
    (le_abs_self _).trans ((hR x hx).trans (le_max_left _ _))⟩

theorem abs_old_le (a r R s : ℝ) (hr : 0 ≤ r) (ha : a ^ 2 ≤ r) (hR : r ≤ R) :
    |a / Real.sqrt (1 + (r + s ^ 2))| ≤ Real.sqrt (R * (1 + s ^ 2)⁻¹) := by
  have h₀ : 0 < 1 + (r + s ^ 2) := by positivity
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_div (sq_nonneg a)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul (ha.trans hR) (inv_anti₀ (by positivity) (by linarith))
    (inv_nonneg.2 h₀.le) (hr.trans hR)

theorem abs_new_le (r R s : ℝ) (hr : 0 ≤ r) (hR : r ≤ R) :
    |s / Real.sqrt (1 + s ^ 2) - s / Real.sqrt (1 + (r + s ^ 2))| ≤ R * (1 + s ^ 2)⁻¹ := by
  let A := Real.sqrt (1 + s ^ 2)
  let B := Real.sqrt (1 + (r + s ^ 2))
  have hA2 : A ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = 1 + (r + s ^ 2) := Real.sq_sqrt (by positivity)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hAB : A ≤ B := Real.sqrt_le_sqrt (by linarith)
  have hB : 0 < B := hA.trans_le hAB
  have hsA : |s| ≤ A := Real.abs_le_sqrt (by linarith)
  have hd : B - A ≤ r / B := by
    rw [le_div_iff₀ hB]
    nlinarith
  have he : s / A - s / B = s * (B - A) / (A * B) := by
    field_simp
  change |s / A - s / B| ≤ R * (1 + s ^ 2)⁻¹
  rw [he, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.2 hAB), abs_of_pos (mul_pos hA hB),
    ← hA2, div_le_iff₀ (mul_pos hA hB)]
  calc |s| * (B - A) ≤ A * (r / B) := mul_le_mul hsA hd (sub_nonneg.2 hAB) hA.le
    _ ≤ A * (R / B) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hR hB.le) hA.le
    _ ≤ R * (A ^ 2)⁻¹ * (A * B) := by
      have h : R * (A ^ 2)⁻¹ * (A * B) = R * B / A := by field_simp
      rw [h, mul_div_assoc', div_le_div_iff₀ hB hA]
      have h' := mul_le_mul_of_nonneg_left (mul_le_mul hAB hAB hA.le hB.le) (hr.trans hR)
      linarith

end Coordinates

variable {G : Type v} [Group G] [TopologicalSpace G]

def sigma : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

def parity : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

def twist : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem sigma_square : sigma * sigma = 1 := by
  simp [sigma, Matrix.one_fin_two]

theorem parity_square : parity * parity = 1 := by
  simp [parity, Matrix.one_fin_two]

theorem twist_square : twist * twist = -1 := by
  simp [twist, Matrix.one_fin_two]

theorem parity_sigma : parity * sigma = -(sigma * parity) := by
  simp [parity, sigma]

theorem sigma_twist : sigma * twist = -(twist * sigma) := by
  simp [sigma, twist]

theorem parity_twist : parity * twist = -(twist * parity) := by
  simp [parity, twist]

theorem star_sigma : star sigma = sigma := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma]

theorem star_parity : star parity = parity := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parity]

theorem star_twist : star twist = -twist := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twist]

def frame₁ : Frame (Fin 2) 1 where
  grading := parity
  gen _ := sigma
  star_grading := star_parity
  grading_square := parity_square
  star_gen _ := star_sigma
  anti_grading _ := parity_sigma
  anti i j := by
    rw [ite_eq_left (Subsingleton.elim i j), sigma_square, one_add_one_eq_two]

abbrev frame₂ : Frame (Fin 2 × Fin 2) 2 := frame₁.product frame₁

abbrev frame₃ : Frame ((Fin 2 × Fin 2) × Fin 2) 3 := frame₂.product frame₁

def coord₁ : Fin 1 → C(PUnit.{1} × ℝ, ℝ) := fun _ => ⟨Prod.snd, continuous_snd⟩

def coord₂ : Fin 2 → C((PUnit.{1} × ℝ) × ℝ, ℝ) := extend coord₁

def coord₃ : Fin 3 → C(((PUnit.{1} × ℝ) × ℝ) × ℝ, ℝ) := extend coord₂

theorem proper₁ : Proper coord₁ := by
  have h : Tendsto (fun s : ℝ => s ^ 2) (cocompact ℝ) atTop := by
    refine ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp
      (tendsto_norm_cocompact_atTop (E := ℝ))).congr fun s => ?_
    change ‖s‖ ^ 2 = s ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨K, hK, hM⟩ := hasBasis_cocompact.eventually_iff.mp (tendsto_atTop.1 h M)
  refine hasBasis_cocompact.eventually_iff.mpr
    ⟨univ ×ˢ K, isCompact_univ.prod hK, fun p hp => ?_⟩
  rw [Fin.sum_univ_one]
  exact hM fun h₂ => hp ⟨mem_univ _, h₂⟩

theorem proper₂ : Proper coord₂ := proper_extend _ proper₁

theorem proper₃ : Proper coord₃ := proper_extend _ proper₂

def eta (Y : Obj.{u} ℝ G) : Y.Cycle Y.susp :=
  cycle (base Y).step frame₁ (normalized coord₁) (tendsto_normalized coord₁ proper₁)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

section Step

variable {X : Obj.{u} ℝ G} (T : Tower X) {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {n : ℕ} (F : Frame κ n) (c : Fin n → C(T.E, ℝ)) (hc : Proper c)

theorem cls_eta :
    cls (cycle T F (normalized c) (tendsto_normalized c hc)) ≫ cls (eta T.Z) =
      cls (cycle T.step (F.product frame₁) (normalized (extend c))
        (tendsto_normalized (extend c) (proper_extend c hc))) := by
  have hold (i : Fin n) (p : T.E × ℝ) : normalized (extend c) i.castSucc p =
      c i p.1 / Real.sqrt (1 + ((∑ j, c j p.1 ^ 2) + p.2 ^ 2)) := by
    rw [normalized_apply, sum_extend, extend_castSucc]
  have hnew (p : T.E × ℝ) : normalized (extend c) (Fin.last n) p =
      p.2 / Real.sqrt (1 + ((∑ j, c j p.1 ^ 2) + p.2 ^ 2)) := by
    rw [normalized_apply, sum_extend, extend_last]
  have hin (i : Fin n) : Decays T (normalized (extend c) i.castSucc) := by
    intro K hK
    obtain ⟨R, hR, hb⟩ := bound_on c hK
    have hg : Tendsto (fun s : ℝ => Real.sqrt (R * (1 + s ^ 2)⁻¹)) (cocompact ℝ) (𝓝 0) := by
      have h := (tendsto_inv_sq.const_mul R).sqrt
      rwa [mul_zero, Real.sqrt_zero] at h
    refine uniform_of_bound _ hg fun s x hx => ?_
    rw [hold]
    exact abs_old_le _ _ R s (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.single_le_sum (f := fun j => c j x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)) (hb x hx)
  have hout : Decays T (outer T (normalized coord₁) - normalized (extend c) (Fin.last n)) := by
    intro K hK
    obtain ⟨R, hR, hb⟩ := bound_on c hK
    have hg : Tendsto (fun s : ℝ => R * (1 + s ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
      have h := tendsto_inv_sq.const_mul R
      rwa [mul_zero] at h
    refine uniform_of_bound _ hg fun s x hx => ?_
    have hw : outer T (normalized coord₁) (x, s) = s / Real.sqrt (1 + s ^ 2) := by
      change normalized coord₁ 0 (PUnit.unit, s) = _
      rw [normalized_apply, Fin.sum_univ_one]
      rfl
    rw [BoundedContinuousFunction.sub_apply, hw, hnew]
    exact abs_new_le _ R s (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hb x hx)
  let f : T.E × ℝ →ᵇ ℝ := ∑ i, inner T (normalized c) i * normalized (extend c) i.castSucc
  have hf (p : T.E × ℝ) : 0 ≤ f p := by
    rw [BoundedContinuousFunction.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    change 0 ≤ normalized c i p.1 * normalized (extend c) i.castSucc p
    rw [normalized_apply, hold, div_mul_div_comm, ← sq]
    positivity
  let q : T.E × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => Real.sqrt (f p)) (Real.continuous_sqrt.comp f.continuous) (Real.sqrt ‖f‖)
    fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (f.norm_coe_le_norm p))
  have hq : f = q * q :=
    BoundedContinuousFunction.ext fun p => (Real.mul_self_sqrt (hf p)).symm
  exact cls_product T F frame₁ (normalized c) (normalized coord₁) (normalized (extend c))
    (tendsto_normalized c hc) (tendsto_normalized coord₁ proper₁)
    (tendsto_normalized (extend c) (proper_extend c hc)) hin hout q hq

end Step

def symmetry : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℝ :=
  (twist ⊗ₖ sigma) ⊗ₖ twist

theorem star_symmetry : star symmetry = symmetry := by
  have h (A B : Matrix (Fin 2) (Fin 2) ℝ) : star (A ⊗ₖ B) = star A ⊗ₖ star B :=
    Matrix.conjTranspose_kronecker A B
  have h' (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
      star (A ⊗ₖ B) = star A ⊗ₖ star B := Matrix.conjTranspose_kronecker A B
  rw [symmetry, h', h, star_twist, star_sigma]
  ext i j
  simp [Matrix.kroneckerMap_apply]

theorem symmetry_square : symmetry * symmetry = 1 := by
  have h : (-1 : Matrix (Fin 2) (Fin 2) ℝ) = (-1 : ℝ) • 1 := by simp
  rw [symmetry, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, twist_square, sigma_square,
    h, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  norm_num

theorem gen₀ : frame₃.gen 0 = (sigma ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1 := by
  have h : (0 : Fin 3) = (Fin.castSucc (0 : Fin 2)) := rfl
  have h' : (0 : Fin 2) = (Fin.castSucc (0 : Fin 1)) := rfl
  rw [h]
  simp only [frame₃, frame₂, Frame.product, Fin.snoc_castSucc]
  rw [h']
  simp only [Fin.snoc_castSucc]
  rfl

theorem gen₁ : frame₃.gen 1 = (parity ⊗ₖ sigma) ⊗ₖ 1 := by
  have h : (1 : Fin 3) = (Fin.castSucc (1 : Fin 2)) := rfl
  have h' : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h]
  simp only [frame₃, frame₂, Frame.product, Fin.snoc_castSucc]
  rw [h']
  simp only [Fin.snoc_last]
  rfl

theorem gen₂ : frame₃.gen 2 = (parity ⊗ₖ parity) ⊗ₖ sigma := by
  have h : (2 : Fin 3) = Fin.last 2 := rfl
  rw [h]
  simp only [frame₃, frame₂, Frame.product, Fin.snoc_last]
  rfl

theorem grading_symmetry : frame₃.grading * symmetry = -(symmetry * frame₃.grading) := by
  change (parity ⊗ₖ parity) ⊗ₖ parity * symmetry = -(symmetry * (parity ⊗ₖ parity) ⊗ₖ parity)
  rw [symmetry]
  simp only [← Matrix.mul_kronecker_mul]
  rw [parity_twist, parity_sigma]
  ext i j
  simp [Matrix.kroneckerMap_apply]

theorem gen_symmetry (i : Fin 3) : frame₃.gen i * symmetry + symmetry * frame₃.gen i = 0 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  obtain rfl | rfl | rfl := h
  · rw [gen₀, symmetry]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [sigma_twist]
    ext i j
    simp [Matrix.kroneckerMap_apply]
  · rw [gen₁, symmetry]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [parity_twist]
    ext i j
    simp [Matrix.kroneckerMap_apply]
  · rw [gen₂, symmetry]
    simp only [← Matrix.mul_kronecker_mul]
    rw [parity_twist, parity_sigma, sigma_twist]
    ext i j
    simp [Matrix.kroneckerMap_apply]

theorem eta_cube (X : Obj.{u} ℝ G) :
    (cls (eta X) ≫ cls (eta X.susp)) ≫ cls (eta X.susp.susp) = 0 := by
  have h₂ : cls (eta X) ≫ cls (eta X.susp) =
      cls (cycle (base X).step.step frame₂ (normalized coord₂)
        (tendsto_normalized coord₂ proper₂)) :=
    cls_eta (base X).step frame₁ coord₁ proper₁
  have h₃ : cls (cycle (base X).step.step frame₂ (normalized coord₂)
        (tendsto_normalized coord₂ proper₂)) ≫ cls (eta X.susp.susp) =
      cls (cycle (base X).step.step.step frame₃ (normalized coord₃)
        (tendsto_normalized coord₃ proper₃)) :=
    cls_eta (base X).step.step frame₂ coord₂ proper₂
  have h₀ : cls (cycle (base X).step.step.step frame₃ (normalized coord₃)
      (tendsto_normalized coord₃ proper₃)) = 0 :=
    cls_cycle_eq_zero (base X).step.step.step frame₃ (normalized coord₃) _ symmetry star_symmetry
      symmetry_square grading_symmetry gen_symmetry
  rw [h₂]
  exact h₃.trans h₀

end Bost.KK.CliffordTower
