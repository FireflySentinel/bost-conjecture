module

public import Bost.Lafforgue.Poincare.SpacesDual

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def hatPair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) : ℂ :=
  y.1 * x.1 + ∫ v, Lam.bil V (((y.2 : C.Amb) : V → Lam V) v) (((x.2 : C.Amb) : V → Lam V) v) ∂C.vol

theorem hatPair_add_right {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (y : ℂ × C.wLp (-s) q) (x z : ℂ × C.wLp s p) :
    C.hatPair y (x + z) = C.hatPair y x + C.hatPair y z := by
  change y.1 * (x.1 + z.1) + (∫ v, Lam.bil V (((y.2 : C.Amb) : V → Lam V) v) ((((x.2 + z.2 : C.wLp s p) : C.Amb) : V → Lam V) v) ∂C.vol) = _
  rw [Submodule.coe_add]
  unfold hatPair
  have he := AEEqFun.coeFn_add (x.2 : C.Amb) (z.2 : C.Amb)
  rw [integral_congr_ae (he.mono fun v hv => by rw [hv, Pi.add_apply, Lam.bil_add_right]),
    integral_add (C.integrable_bil y.2.2 x.2.2) (C.integrable_bil y.2.2 z.2.2)]
  ring

theorem hatPair_smul_right {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (y : ℂ × C.wLp (-s) q) (a : ℂ) (x : ℂ × C.wLp s p) :
    C.hatPair y (a • x) = a * C.hatPair y x := by
  change y.1 * (a * x.1) + (∫ v, Lam.bil V (((y.2 : C.Amb) : V → Lam V) v) ((((a • x.2 : C.wLp s p) : C.Amb) : V → Lam V) v) ∂C.vol) = _
  rw [Submodule.coe_smul]
  unfold hatPair
  have he := AEEqFun.coeFn_smul a (x.2 : C.Amb)
  rw [integral_congr_ae (he.mono fun v hv => by rw [hv, Pi.smul_apply, Lam.bil_smul_right])]
  change y.1 * (a * x.1) + (∫ v, a • Lam.bil V (((y.2 : C.Amb) : V → Lam V) v)
    (((x.2 : C.Amb) : V → Lam V) v) ∂C.vol) = _
  rw [integral_smul, smul_eq_mul]
  ring

theorem hatPair_add_left {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (y z : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    C.hatPair (y + z) x = C.hatPair y x + C.hatPair z x := by
  change (y.1 + z.1) * x.1 + (∫ v, Lam.bil V ((((y.2 + z.2 : C.wLp (-s) q) : C.Amb) : V → Lam V) v) (((x.2 : C.Amb) : V → Lam V) v) ∂C.vol) = _
  rw [Submodule.coe_add]
  unfold hatPair
  have he := AEEqFun.coeFn_add (y.2 : C.Amb) (z.2 : C.Amb)
  rw [integral_congr_ae (he.mono fun v hv => by rw [hv, Pi.add_apply, Lam.bil_add_left]),
    integral_add (C.integrable_bil y.2.2 x.2.2) (C.integrable_bil z.2.2 x.2.2)]
  ring

theorem hatPair_smul_left {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (a : ℂ) (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    C.hatPair (a • y) x = a * C.hatPair y x := by
  change (a * y.1) * x.1 + (∫ v, Lam.bil V ((((a • y.2 : C.wLp (-s) q) : C.Amb) : V → Lam V) v) (((x.2 : C.Amb) : V → Lam V) v) ∂C.vol) = _
  rw [Submodule.coe_smul]
  unfold hatPair
  have he := AEEqFun.coeFn_smul a (y.2 : C.Amb)
  rw [integral_congr_ae (he.mono fun v hv => by rw [hv, Pi.smul_apply, Lam.bil_smul_left])]
  change a * y.1 * x.1 + (∫ v, a • Lam.bil V (((y.2 : C.Amb) : V → Lam V) v)
    (((x.2 : C.Amb) : V → Lam V) v) ∂C.vol) = _
  rw [integral_smul, smul_eq_mul]
  ring

theorem hatPair_zero_left {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (x : ℂ × C.wLp s p) : C.hatPair (0 : ℂ × C.wLp (-s) q) x = 0 := by
  rw [← zero_smul ℂ (0 : ℂ × C.wLp (-s) q), C.hatPair_smul_left, zero_mul]

theorem hatPair_sub_left {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (y z : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    C.hatPair (y - z) x = C.hatPair y x - C.hatPair z x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ z, C.hatPair_add_left, C.hatPair_smul_left, neg_one_mul, sub_eq_add_neg]

theorem norm_hatPair_le {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    ‖C.hatPair y x‖ ≤ 2 * ‖y‖ * ‖x‖ := by
  have h₁ := C.norm_integral_bil_le y.2 x.2
  have h₂ := norm_mul y.1 x.1
  have hy₁ : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
  have hy₂ : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
  have hx₁ : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have hx₂ : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  unfold hatPair
  refine (norm_add_le _ _).trans ?_
  rw [h₂]
  linarith [add_le_add (mul_le_mul hy₁ hx₁ (norm_nonneg _) (norm_nonneg _))
      (h₁.trans (mul_le_mul hy₂ hx₂ (norm_nonneg _) (norm_nonneg _)))]

noncomputable def hatPairCLM {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (y : ℂ × C.wLp (-s) q) : (ℂ × C.wLp s p) →L[ℂ] ℂ :=
  ({ toFun := C.hatPair y
     map_add' := C.hatPair_add_right y
     map_smul' := fun a x => C.hatPair_smul_right y a x } : (ℂ × C.wLp s p) →ₗ[ℂ] ℂ).mkContinuous
    (2 * ‖y‖) (C.norm_hatPair_le y)

theorem hatPairCLM_apply {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    C.hatPairCLM y x = C.hatPair y x := rfl

theorem hatPair_norm_of_bound {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (y : ℂ × C.wLp (-s) q) (M : ℝ)
    (h : ∀ x : ℂ × C.wLp s p, ‖C.hatPair y x‖ ≤ M * ‖x‖) : ‖y‖ ≤ M := by
  change max ‖y.1‖ ‖y.2‖ ≤ M
  apply max_le
  · have hy := h (1, 0)
    have h0 : C.hatPair y ((1, 0) : ℂ × C.wLp s p) = y.1 := by
      unfold hatPair
      change y.1 * 1 + (∫ v, Lam.bil V (((y.2 : C.Amb) : V → Lam V) v) ((0 : C.Amb) v) ∂C.vol) = y.1
      have he : (fun z => Lam.bil V (((y.2 : C.Amb) : V → Lam V) z) ((0 : C.Amb) z)) =ᵐ[C.vol] (fun _ => 0) := by
        filter_upwards [AEEqFun.coeFn_zero (μ := C.vol) (β := Lam V)] with z hz
        simp [hz, Lam.bil]
      rw [integral_congr_ae he, integral_zero, mul_one, add_zero]
    simpa [h0] using hy
  · refine C.norm_le_of_bil hp1 hp y.2 M fun x => ?_
    simpa [hatPair] using h (0, x)

theorem hatPair_sub_right {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (y : ℂ × C.wLp (-s) q) (x z : ℂ × C.wLp s p) :
    C.hatPair y (x - z) = C.hatPair y x - C.hatPair y z :=
  map_sub (C.hatPairCLM y).toLinearMap x z

theorem hatPair_unique {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (y z : ℂ × C.wLp (-s) q)
    (h : ∀ x : ℂ × C.wLp s p, C.hatPair y x = C.hatPair z x) : y = z := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm ?_ (norm_nonneg _)
  refine C.hatPair_norm_of_bound hp1 hp (y - z) 0 fun x => ?_
  rw [C.hatPair_sub_left, h, sub_self, norm_zero, zero_mul]

theorem prod_linear_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ℓ : (ℂ × X) →L[ℂ] ℂ) (a : ℂ) (x : X) :
    ℓ (a,x) = a * ℓ (1,0) + (ℓ.comp (ContinuousLinearMap.inr ℂ ℂ X)) x := by
  have he : (a,x) = a • ((1,0) : ℂ × X)+(0,x) := by
    simp
  calc
    _ = ℓ (a • ((1,0) : ℂ × X)+(0,x)) := congrArg ℓ he
    _ = _ := by rw [map_add,map_smul]; rfl

theorem exists_hatDualRep {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (ℓ : (ℂ × C.wLp s p) →L[ℂ] ℂ) :
    ∃ y : ℂ × C.wLp (-s) q, ∀ x : ℂ × C.wLp s p, ℓ x = C.hatPair y x := by
  let L : C.wLp s p →L[ℂ] ℂ := ℓ.comp (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p))
  obtain ⟨w, hw, -⟩ := C.exists_dual_rep (q := q) hp1 hp L
  refine ⟨(ℓ (1, 0), w), fun x => ?_⟩
  calc ℓ x = x.1 * ℓ (1, 0) + L x.2 := prod_linear_apply ℓ x.1 x.2
    _ = C.hatPair (ℓ (1, 0), w) x := by rw [hw]; unfold hatPair; change _ = ℓ (1, 0) * x.1 + _; ring

noncomputable def hatTransposeFun {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (y : ℂ × C.wLp (-s) q) : ℂ × C.wLp (-s) q :=
  Classical.choose (C.exists_hatDualRep (q := q) hp1 hp ((C.hatPairCLM y).comp T))

theorem hatTransposeFun_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) : C.hatPair (C.hatTransposeFun hp1 hp T y) x = C.hatPair y (T x) :=
  (Classical.choose_spec (C.exists_hatDualRep (q := q) hp1 hp ((C.hatPairCLM y).comp T)) x).symm


noncomputable def hatTransposeLin {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)) :
    (ℂ × C.wLp (-s) q) →ₗ[ℂ] (ℂ × C.wLp (-s) q) where
  toFun := C.hatTransposeFun hp1 hp T
  map_add' y z := by
    apply C.hatPair_unique (s := s) hp1 hp
    intro x
    change C.hatPair (C.hatTransposeFun hp1 hp T (y + z)) x =
      C.hatPair (C.hatTransposeFun hp1 hp T y + C.hatTransposeFun hp1 hp T z) x
    simp only [C.hatTransposeFun_pair, C.hatPair_add_left]
  map_smul' a y := by
    apply C.hatPair_unique (s := s) hp1 hp
    intro x
    change C.hatPair (C.hatTransposeFun hp1 hp T (a • y)) x =
      C.hatPair (a • C.hatTransposeFun hp1 hp T y) x
    simp only [C.hatPair_smul_left, C.hatTransposeFun_pair]

theorem hatTransposeLin_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) : C.hatPair (C.hatTransposeLin hp1 hp T y) x = C.hatPair y (T x) :=
  C.hatTransposeFun_pair hp1 hp T y x

theorem hatTransposeLin_bound {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (y : ℂ × C.wLp (-s) q) : ‖C.hatTransposeLin hp1 hp T y‖ ≤ (2 * ‖T‖) * ‖y‖ := by
  refine C.hatPair_norm_of_bound hp1 hp _ _ fun x => ?_
  rw [C.hatTransposeLin_pair]
  calc ‖C.hatPair y (T x)‖ ≤ 2 * ‖y‖ * ‖T x‖ := C.norm_hatPair_le y (T x)
    _ ≤ 2 * ‖y‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (by positivity)
    _ = _ := by ring

noncomputable def hatTranspose {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)) :
    (ℂ × C.wLp (-s) q) →L[ℂ] (ℂ × C.wLp (-s) q) :=
  (C.hatTransposeLin hp1 hp T).mkContinuous (2 * ‖T‖) (C.hatTransposeLin_bound hp1 hp T)

theorem hatTranspose_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) : C.hatPair (C.hatTranspose hp1 hp T y) x = C.hatPair y (T x) :=
  C.hatTransposeLin_pair hp1 hp T y x


end Chart

end Bost.Lafforgue
