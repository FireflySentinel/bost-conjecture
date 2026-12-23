module

public import Bost.Amenable.Asymptotic.RhoParameter
public import Definitions.Statement.Algebra

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Statement

def bottCoordinate (x : openCube 1) : ℝ := (2 * (x.val 0 : ℝ) - 1) / ((x.val 0 : ℝ) * (1 - x.val 0))

theorem continuous_bottCoordinate : Continuous bottCoordinate := by
  have h : Continuous fun x : openCube 1 => (x.val 0 : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val)
  refine ((continuous_const.mul h).sub continuous_const).div (h.mul (continuous_const.sub h))
    fun x => ?_
  exact mul_ne_zero (openCube_one_coord x).1.ne' (sub_pos.mpr (openCube_one_coord x).2).ne'

theorem isCompact_abs_bottCoordinate_le (R : ℝ) : IsCompact {x | |bottCoordinate x| ≤ R} := by
  have hc : Continuous fun y : Fin 1 → I => (y 0 : ℝ) :=
    continuous_subtype_val.comp (continuous_apply (0 : Fin 1))
  let K : Set (Fin 1 → I) := {y | |2 * (y 0 : ℝ) - 1| ≤ R * ((y 0 : ℝ) * (1 - y 0))}
  have hK : IsCompact K :=
    (isClosed_le ((continuous_const.mul hc).sub continuous_const).abs
      (continuous_const.mul (hc.mul (continuous_const.sub hc)))).isCompact
  have hsub : K ⊆ openCube 1 := by
    intro y hy
    change ¬ ∃ i, y i = 0 ∨ y i = 1
    rintro ⟨i, hi⟩
    rw [Subsingleton.elim i 0] at hi
    change |2 * (y 0 : ℝ) - 1| ≤ R * ((y 0 : ℝ) * (1 - y 0)) at hy
    rcases hi with h | h
    · rw [h, Icc.coe_zero] at hy
      norm_num at hy
    · rw [h, Icc.coe_one] at hy
      norm_num at hy
  have h : {x : openCube 1 | |bottCoordinate x| ≤ R} =
      (Subtype.val : openCube 1 → (Fin 1 → I)) ⁻¹' K := by
    ext x
    have hx := openCube_one_coord x
    have hp : 0 < (x.val 0 : ℝ) * (1 - x.val 0) := mul_pos hx.1 (sub_pos.mpr hx.2)
    change |bottCoordinate x| ≤ R ↔
      |2 * (x.val 0 : ℝ) - 1| ≤ R * ((x.val 0 : ℝ) * (1 - x.val 0))
    rw [bottCoordinate, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [h]
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])

theorem tendsto_bottWeight :
    Tendsto (fun x => (Real.sqrt (1 + bottCoordinate x ^ 2))⁻¹) (cocompact (openCube 1)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(isCompact_abs_bottCoordinate_le ε⁻¹).compl_mem_cocompact] with x hx
  have h : ε⁻¹ < |bottCoordinate x| := not_le.mp hx
  have hs : |bottCoordinate x| ≤ Real.sqrt (1 + bottCoordinate x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
  have h' := h.trans_le hs
  rw [dist_zero_right, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_lt_of_inv_lt₀ hε h'

section Function

variable (g : ℝ → ℝ → ℂ) (hg : Continuous (Function.uncurry g))
  (h₁ : ∀ a b, ‖g a b‖ ≤ (Real.sqrt (1 + a ^ 2))⁻¹)
  (h₂ : ∀ a b, ‖g a b‖ ≤ (Real.sqrt (1 + b ^ 2))⁻¹)

def bottSlice (x : openCube 1) : Susp 1 ℂ where
  toFun y := g (bottCoordinate x) (bottCoordinate y)
  continuous_toFun := hg.comp (continuous_const.prodMk continuous_bottCoordinate)
  zero_at_infty' := squeeze_zero_norm (fun _ => h₂ _ _) tendsto_bottWeight

include hg h₁ h₂ in
theorem exists_bottFunction : ∃ e : Susp 1 (Susp 1 ℂ),
    ∀ x y, e x y = g (bottCoordinate x) (bottCoordinate y) := by
  have hn (f : Susp 1 ℂ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, ‖f y‖ ≤ C) : ‖f‖ ≤ C :=
    (BoundedContinuousFunction.norm_le (f := f.toBCF) hC).mpr h
  have hw (x : openCube 1) : 0 ≤ (Real.sqrt (1 + bottCoordinate x ^ 2))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨⟨⟨bottSlice g hg h₂, ?_⟩, ?_⟩, fun x y => rfl⟩
  · refine continuous_iff_continuousAt.mpr fun x₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp
      (Metric.tendsto_nhds.mp tendsto_bottWeight (ε / 4) (by positivity))
    have h : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, ‖g (bottCoordinate x) (bottCoordinate y) -
        g (bottCoordinate x₀) (bottCoordinate y)‖ < ε / 2 := by
      apply hK.eventually_forall_of_forall_eventually
      intro y _
      have hc : Continuous fun z : openCube 1 × openCube 1 =>
          ‖g (bottCoordinate z.1) (bottCoordinate z.2) -
            g (bottCoordinate x₀) (bottCoordinate z.2)‖ :=
        ((hg.comp ((continuous_bottCoordinate.comp continuous_fst).prodMk
          (continuous_bottCoordinate.comp continuous_snd))).sub
          (hg.comp (continuous_const.prodMk
            (continuous_bottCoordinate.comp continuous_snd)))).norm
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      rw [sub_self, norm_zero]
      exact half_pos hε
    filter_upwards [h] with x hx
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (hn _ (half_pos hε).le fun y => ?_) (half_lt_self hε)
    change ‖g (bottCoordinate x) (bottCoordinate y) -
      g (bottCoordinate x₀) (bottCoordinate y)‖ ≤ ε / 2
    by_cases hy : y ∈ K
    · exact (hx y hy).le
    · have h1 := hKs hy
      change dist (Real.sqrt (1 + bottCoordinate y ^ 2))⁻¹ 0 < ε / 4 at h1
      rw [dist_zero_right, Real.norm_of_nonneg (hw y)] at h1
      refine (norm_sub_le _ _).trans ?_
      have h2 := h₂ (bottCoordinate x) (bottCoordinate y)
      have h3 := h₂ (bottCoordinate x₀) (bottCoordinate y)
      linarith
  · exact squeeze_zero_norm (fun x => hn _ (hw x) fun y => h₁ _ _) tendsto_bottWeight

end Function

def bottEntryValue (i j : Fin 2) (a b : ℝ) : ℂ :=
  !![1, (a : ℂ) + b * Complex.I; (a : ℂ) - b * Complex.I, -1] i j / ((1 + a ^ 2 + b ^ 2 : ℝ) : ℂ)

theorem continuous_bottEntryValue (i j : Fin 2) :
    Continuous (Function.uncurry (bottEntryValue i j)) := by
  have hne (z : ℝ × ℝ) : ((1 + z.1 ^ 2 + z.2 ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hd : Continuous fun z : ℝ × ℝ => ((1 + z.1 ^ 2 + z.2 ^ 2 : ℝ) : ℂ) := by fun_prop
  refine Continuous.div ?_ hd hne
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

theorem norm_bottEntryValue_le (i j : Fin 2) (a b : ℝ) :
    ‖bottEntryValue i j a b‖ ≤ (Real.sqrt (1 + a ^ 2 + b ^ 2))⁻¹ := by
  have hp : 0 < 1 + a ^ 2 + b ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hp
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + a ^ 2 + b ^ 2) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg a, sq_nonneg b])
  have hz (c : ℝ) (hc : c ^ 2 = b ^ 2) :
      ‖(a : ℂ) + c * Complex.I‖ ≤ Real.sqrt (1 + a ^ 2 + b ^ 2) := by
    rw [Complex.norm_add_mul_I, hc]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnum : ‖!![1, (a : ℂ) + b * Complex.I; (a : ℂ) - b * Complex.I, -1] i j‖ ≤
      Real.sqrt (1 + a ^ 2 + b ^ 2) := by
    have hm : ‖(a : ℂ) - b * Complex.I‖ ≤ Real.sqrt (1 + a ^ 2 + b ^ 2) := by
      have h := hz (-b) (neg_sq b)
      rwa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h
    fin_cases i <;> fin_cases j
    · exact norm_one.le.trans h1
    · exact hz b rfl
    · exact hm
    · exact (norm_neg (1 : ℂ)).le.trans (norm_one.le.trans h1)
  rw [bottEntryValue, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp,
    inv_mul_eq_div, le_div_iff₀ hs]
  exact (mul_le_mul_of_nonneg_right hnum hs.le).trans_eq (Real.mul_self_sqrt hp.le)

theorem exists_bottEntry (i j : Fin 2) : ∃ e : Susp 1 (Susp 1 ℂ),
    ∀ x y, e x y = bottEntryValue i j (bottCoordinate x) (bottCoordinate y) := by
  have hmono (a b : ℝ) (h : 1 + a ^ 2 ≤ 1 + b) : (Real.sqrt (1 + b))⁻¹ ≤ (Real.sqrt (1 + a ^ 2))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt h)
  refine exists_bottFunction (bottEntryValue i j) (continuous_bottEntryValue i j)
    (fun a b => (norm_bottEntryValue_le i j a b).trans ?_)
    (fun a b => (norm_bottEntryValue_le i j a b).trans ?_)
  · rw [add_assoc]
    exact hmono a _ (by nlinarith [sq_nonneg b])
  · rw [add_assoc]
    exact hmono b _ (by nlinarith [sq_nonneg a])

def bottEntry (i j : Fin 2) : Susp 1 (Susp 1 ℂ) := (exists_bottEntry i j).choose

theorem bottEntry_apply (i j : Fin 2) (x y : openCube 1) :
    bottEntry i j x y = bottEntryValue i j (bottCoordinate x) (bottCoordinate y) :=
  (exists_bottEntry i j).choose_spec x y

theorem star_bottEntry (i j : Fin 2) : star (bottEntry i j) = bottEntry j i := by
  refine ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y => ?_
  change star (bottEntry i j x y) = bottEntry j i x y
  rw [bottEntry_apply, bottEntry_apply, bottEntryValue, bottEntryValue, star_div₀]
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

theorem bottEntry_idempotent (i j : Fin 2) :
    bottEntry i 0 * bottEntry 0 j + bottEntry i 1 * bottEntry 1 j +
      (if i = 1 then bottEntry i j else 0) + (if j = 1 then bottEntry i j else 0) =
      bottEntry i j := by
  refine ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y => ?_
  have hv (p : Prop) [Decidable p] (e : Susp 1 (Susp 1 ℂ)) :
      (if p then e else 0 : Susp 1 (Susp 1 ℂ)) x y = if p then e x y else 0 := by
    split <;> rfl
  change bottEntry i 0 x y * bottEntry 0 j x y + bottEntry i 1 x y * bottEntry 1 j x y +
    (if i = 1 then bottEntry i j else 0 : Susp 1 (Susp 1 ℂ)) x y +
    (if j = 1 then bottEntry i j else 0 : Susp 1 (Susp 1 ℂ)) x y = bottEntry i j x y
  rw [hv, hv]
  simp only [bottEntry_apply, bottEntryValue]
  set a := bottCoordinate x
  set b := bottCoordinate y
  have hd : ((1 + a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hd' : (1 : ℂ) + (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
    have h := hd
    push_cast at h
    exact h
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring_nf <;> rw [Complex.I_sq] <;> ring

end Bost.Asymptotic
