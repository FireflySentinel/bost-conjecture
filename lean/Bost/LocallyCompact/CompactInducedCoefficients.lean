module

public import Bost.Analytic.CompactCosetProjection
public import Bost.Analytic.CrossedInvolution
public import Bost.LocallyCompact.C0GroupTranslation
public import Bost.LocallyCompact.KasparovCycle
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section
open Filter Set Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.Analytic

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {K : Subgroup G} (β : IsometricAction 𝕜 K A) [β.PreservesStar]

def compactInducedCoefficientSubalgebra : NonUnitalStarSubalgebra 𝕜 C₀(G, A) where
  carrier := {f | ∀ x (k : K), f (x * (k : G)) = β k⁻¹ (f x)}
  zero_mem' := fun _ k => (map_zero (β k⁻¹)).symm
  add_mem' {f h} hf hh x k := by
    change f (x * (k : G)) + h (x * (k : G)) = β k⁻¹ (f x + h x)
    rw [hf, hh, map_add]
  mul_mem' {f h} hf hh x k := by
    change f (x * (k : G)) * h (x * (k : G)) = β k⁻¹ (f x * h x)
    rw [hf, hh, map_mul]
  smul_mem' r {f} hf x k := by
    change r • f (x * (k : G)) = β k⁻¹ (r • f x)
    rw [hf, β.map_smul]
  star_mem' {f} hf x k := by
    change star (f (x * (k : G))) = β k⁻¹ (star (f x))
    rw [hf, IsometricAction.PreservesStar.map_star]

omit [IsTopologicalGroup G] in
theorem isClosed_compactInducedCoefficientSubalgebra :
    IsClosed (compactInducedCoefficientSubalgebra β : Set C₀(G, A)) := by
  have hEval (x : G) : Continuous fun f : C₀(G, A) => f x :=
    (BoundedContinuousFunction.evalCLM 𝕜 x).continuous.comp isometry_toBCF.continuous
  have h : (compactInducedCoefficientSubalgebra β : Set C₀(G, A)) =
      ⋂ x : G, ⋂ k : K, {f : C₀(G, A) | f (x * (k : G)) = β k⁻¹ (f x)} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun k => isClosed_eq (hEval _) ((β.continuous _).comp (hEval x))

abbrev CompactInducedCoefficients := ↥(compactInducedCoefficientSubalgebra β)

instance compactInducedCoefficients_cstarRing : CStarRing (CompactInducedCoefficients β) where
  norm_mul_self_le f := CStarRing.norm_mul_self_le f.val

instance compactInducedCoefficients_complete [CompleteSpace A] : CompleteSpace (CompactInducedCoefficients β) :=
  letI : IsClosed (compactInducedCoefficientSubalgebra β : Set C₀(G, A)) := isClosed_compactInducedCoefficientSubalgebra β
  IsClosed.completeSpace_coe

def compactInducedCoefficientTranslate (g : G) (f : CompactInducedCoefficients β) : CompactInducedCoefficients β :=
  ⟨c0GroupTranslate g f.val, fun x k => by
    change f.val (g⁻¹ * (x * (k : G))) = β k⁻¹ (f.val (g⁻¹ * x))
    rw [← mul_assoc]
    exact f.property _ _⟩

@[simp] theorem compactInducedCoefficientTranslate_apply (g : G) (f : CompactInducedCoefficients β) (x : G) :
    (compactInducedCoefficientTranslate β g f).val x = f.val (g⁻¹ * x) := rfl

def compactInducedCoefficientEquiv (g : G) : CompactInducedCoefficients β ≃+* CompactInducedCoefficients β where
  toFun := compactInducedCoefficientTranslate β g
  invFun := compactInducedCoefficientTranslate β g⁻¹
  left_inv f := Subtype.ext (by simp only [compactInducedCoefficientTranslate, ← c0GroupTranslate_mul,
    inv_mul_cancel, c0GroupTranslate_one])
  right_inv f := Subtype.ext (by simp only [compactInducedCoefficientTranslate, ← c0GroupTranslate_mul,
    mul_inv_cancel, c0GroupTranslate_one])
  map_add' f h := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_mul' f h := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)

def compactInducedCoefficientAction : IsometricAction 𝕜 G (CompactInducedCoefficients β) where
  toMonoidHom :=
    { toFun := compactInducedCoefficientEquiv β
      map_one' := RingEquiv.ext fun f => Subtype.ext (c0GroupTranslate_one f.val)
      map_mul' g h := RingEquiv.ext fun f => Subtype.ext (c0GroupTranslate_mul g h f.val) }
  norm_toMonoidHom g f := by
    change ‖c0GroupTranslate g f.val‖ = ‖f.val‖
    simpa only [show c0GroupTranslate g (0 : C₀(G, A)) = 0 from ZeroAtInftyContinuousMap.ext fun _ => rfl,
      dist_zero_right] using (isometry_c0GroupTranslate g).dist_eq f.val 0
  smul_toMonoidHom _ _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)

instance compactInducedCoefficientAction_preservesStar : (compactInducedCoefficientAction β).PreservesStar where
  map_star _ _ := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)

instance compactInducedCoefficientAction_stronglyContinuous : (compactInducedCoefficientAction β).StronglyContinuous where
  continuous_orbit f := (continuous_c0GroupTranslate f.val).subtype_mk _

def compactInducedNorm (f : CompactInducedCoefficients β) : G ⧸ K → ℝ :=
  Quotient.lift (fun x => ‖f.val x‖) fun x y h => by
    let k : K := ⟨x⁻¹ * y, (QuotientGroup.eq (s := K)).mp (Quotient.sound h)⟩
    have he : y = x * (k : G) := (mul_inv_cancel_left x y).symm
    rw [he, f.property, β.norm_apply]

def compactInducedNormSection (hK : IsCompact (K : Set G)) (f : CompactInducedCoefficients β) : C₀(G ⧸ K, ℝ) where
  toFun := compactInducedNorm β f
  continuous_toFun := (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr f.val.continuous.norm
  zero_at_infty' := by
    rw [← map_cocompact_compactCosetProjection K hK]
    change Filter.map (compactInducedNorm β f) (Filter.map QuotientGroup.mk (cocompact G)) ≤ _
    rw [Filter.map_map]
    change Tendsto (fun x : G => ‖f.val x‖) (cocompact G) (𝓝 0)
    simpa only [norm_zero, Function.comp_def] using (continuous_norm.tendsto (0 : A)).comp (zero_at_infty f.val)

@[simp] theorem compactInducedNormSection_apply (hK : IsCompact (K : Set G)) (f : CompactInducedCoefficients β) (x : G) :
    compactInducedNormSection β hK f (QuotientGroup.mk x) = ‖f.val x‖ := rfl

section BaseScalars

variable [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]

def compactInducedBaseScalar (φ : C₀(G ⧸ K, ℝ)) (f : CompactInducedCoefficients β) : CompactInducedCoefficients β := by
  let u : C(G, ℝ) := φ.toContinuousMap.comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  let w : C₀(G, A) :=
    { toFun := fun x => u x • f.val x
      continuous_toFun := u.continuous.smul f.val.continuous
      zero_at_infty' := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        have hdist : 0 < ε / (‖φ‖ + 1) := div_pos hε (by positivity)
        filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty f.val) _ hdist] with x hx
        rw [dist_zero_right, norm_smul]
        rw [dist_zero_right] at hx
        have hu : ‖u x‖ ≤ ‖φ‖ := φ.toBCF.norm_coe_le_norm (QuotientGroup.mk x)
        calc
          _ ≤ (‖φ‖ + 1) * ‖f.val x‖ := mul_le_mul_of_nonneg_right (hu.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
          _ < ε := (lt_div_iff₀' (show 0 < ‖φ‖ + 1 by positivity)).mp hx }
  refine ⟨w, fun x k => ?_⟩
  change φ (QuotientGroup.mk (x * (k : G))) • f.val (x * (k : G)) = β k⁻¹ (φ (QuotientGroup.mk x) • f.val x)
  have hq : (QuotientGroup.mk (x * (k : G)) : G ⧸ K) = QuotientGroup.mk x := by
    apply (QuotientGroup.eq (s := K)).mpr
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] using K.inv_mem k.property
  rw [hq, f.property]
  let T : A →ₗ[𝕜] A := ⟨⟨β k⁻¹, map_add _⟩, β.map_smul k⁻¹⟩
  exact ((T.restrictScalars ℝ).map_smul _ _).symm

omit [IsTopologicalGroup G] in
@[simp] theorem compactInducedBaseScalar_apply (φ : C₀(G ⧸ K, ℝ)) (f : CompactInducedCoefficients β) (x : G) :
    (compactInducedBaseScalar β φ f).val x = φ (QuotientGroup.mk x) • f.val x := rfl

variable [T2Space (G ⧸ K)] [LocallyCompactSpace (G ⧸ K)]

theorem exists_compactInducedBaseScalar_close (hK : IsCompact (K : Set G)) (f : CompactInducedCoefficients β)
    {ε : ℝ} (hε : 0 < ε) : ∃ φ : C₀(G ⧸ K, ℝ), HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ ‖f - compactInducedBaseScalar β φ f‖ ≤ ε := by
  obtain ⟨D, hD, htail⟩ := hasBasis_cocompact.mem_iff.mp
    (Metric.tendsto_nhds.mp (zero_at_infty (compactInducedNormSection β hK f)) ε hε)
  obtain ⟨v, hv, _, hvc, hvr⟩ := exists_continuous_one_zero_of_isCompact hD isClosed_empty (disjoint_empty D)
  let φ : C₀(G ⧸ K, ℝ) := ⟨v, hvc.is_zero_at_infty⟩
  refine ⟨φ, hvc, hvr, ?_⟩
  change ‖(f - compactInducedBaseScalar β φ f).val.toBCF‖ ≤ ε
  apply (BoundedContinuousFunction.norm_le hε.le).mpr
  intro x
  let y : G ⧸ K := QuotientGroup.mk x
  change ‖f.val x - v y • f.val x‖ ≤ ε
  by_cases hy : y ∈ D
  · rw [show v y = 1 from hv hy, one_smul, sub_self, norm_zero]
    exact hε.le
  · have hf : ‖f.val x‖ < ε := by
      have htail' := htail hy
      change dist (compactInducedNormSection β hK f (QuotientGroup.mk x)) 0 < ε at htail'
      simpa only [compactInducedNormSection_apply, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using htail'
    calc
      _ = ‖(1 - v y) • f.val x‖ := by rw [sub_smul, one_smul]
      _ = (1 - v y) * ‖f.val x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hvr y).2)]
      _ ≤ ‖f.val x‖ := mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hvr y).1)
      _ ≤ ε := hf.le

end BaseScalars

end Bost.Analytic
