module

public import Bost.LocallyCompact.HaarRegularColumns
public import Bost.LocallyCompact.HaarSupportedConvolution

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped Pointwise InnerProductSpace ENNReal

namespace Bost.LocallyCompact


variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [CompleteSpace A]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarRing A] [CStarRing A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [μ.InnerRegularCompactLTTop]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a))

local notation "P" => haarRegularCovariant α μ ρ hρ

def haarRegularLeftField (u : C(G, A)) : C(G, H →L[𝕜] H) :=
  ⟨fun s => (algebraMap ℝ 𝕜 (modularCharacter s : ℝ)) • ρ (star (u s⁻¹)),
    ((algebraMap_isometry ℝ 𝕜).continuous.comp
      (continuous_subtype_val.comp (continuous_modularCharacter μ))).smul
        (compactRegularLeftField ρ hρ u).continuous⟩

omit [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    [μ.InnerRegular] [μ.InnerRegularCompactLTTop] in
theorem hasCompactSupport_haarRegularLeftField (u : C(G, A)) (hu : HasCompactSupport u) :
    HasCompactSupport (haarRegularLeftField μ ρ hρ u) := by
  have hC : IsCompact (tsupport u)⁻¹ := hu.inv
  refine hC.of_isClosed_subset isClosed_closure (closure_minimal (fun s hs => ?_) hC.isClosed)
  change s⁻¹ ∈ tsupport u
  by_contra he
  exact hs (show (algebraMap ℝ 𝕜 (modularCharacter s : ℝ)) • ρ (star (u s⁻¹)) = 0 by
    rw [image_eq_zero_of_notMem_tsupport he, star_zero, map_zero, smul_zero])

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [StarRing A] [CStarRing A] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    [CompleteSpace H] in
theorem support_haarRegularRightField_subset (v : C(G, A)) (x : G) :
    Function.support (compactRegularRightField α ρ hρ v x) ⊆ tsupport v * {x⁻¹} := by
  intro s hs
  have hx : s * x ∈ tsupport v := by
    by_contra he
    exact hs (show ρ (α s⁻¹ (v (s * x))) = 0 by
      rw [image_eq_zero_of_notMem_tsupport he, map_zero, map_zero])
  exact ⟨s * x, hx, x⁻¹, rfl, mul_inv_cancel_right _ _⟩

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [StarRing A] [CStarRing A] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    [CompleteSpace H] in
theorem hasCompactSupport_haarRegularRightField (v : C(G, A)) (hv : HasCompactSupport v) (x : G) :
    HasCompactSupport (compactRegularRightField α ρ hρ v x) := by
  have hC : IsCompact (tsupport v * {x⁻¹}) := hv.mul isCompact_singleton
  exact hC.of_isClosed_subset isClosed_closure
    (closure_minimal (support_haarRegularRightField_subset α ρ hρ v x) hC.isClosed)

private def sandwichCoeff (u F v : C(G, A)) (x t r : G) : A :=
  u t * α t (F r * α r (v (r⁻¹ * (t⁻¹ * x))))

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [StarRing A] [CStarRing A] in
private theorem continuous_sandwichCoeff (u F v : C(G, A)) (x : G) :
    Continuous fun z : G × G => sandwichCoeff α u F v x z.1 z.2 :=
  (u.continuous.comp continuous_fst).mul (α.continuous_uncurry.comp (continuous_fst.prodMk
    ((F.continuous.comp continuous_snd).mul (α.continuous_uncurry.comp (continuous_snd.prodMk
      (v.continuous.comp (continuous_snd.inv.mul (continuous_fst.inv.mul continuous_const))))))))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] [StarRing A] [CStarRing A] [α.StronglyContinuous] in
private theorem hasCompactSupport_sandwichCoeff (u F v : C(G, A)) (x : G)
    (hu : HasCompactSupport u) (hF : HasCompactSupport F) :
    HasCompactSupport (fun z : G × G => sandwichCoeff α u F v x z.1 z.2) := by
  have hC : IsCompact (tsupport u ×ˢ tsupport F) := hu.prod hF
  refine hC.of_isClosed_subset isClosed_closure (closure_minimal (fun z hz => ?_) hC.isClosed)
  constructor <;> by_contra he <;> apply hz <;> dsimp only [sandwichCoeff]
  · rw [image_eq_zero_of_notMem_tsupport he, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport he, zero_mul, map_zero, mul_zero]

omit [μ.InnerRegularCompactLTTop] in
include hstar in
omit [NormedSpace ℝ A] [CompleteSpace A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℝ 𝕜 H] in
private theorem regularSandwich_inner (u F v : C(G, A)) (x r : G) (e w : H)
    (hu : HasCompactSupport u) (hv : HasCompactSupport v) :
    ⟪haarRegularSupportedColumn μ (haarRegularLeftField μ ρ hρ u)
        (hasCompactSupport_haarRegularLeftField μ ρ hρ u hu) e,
      (P).homogeneous r (F r) (haarRegularSupportedColumn μ (compactRegularRightField α ρ hρ v x)
        (hasCompactSupport_haarRegularRightField α ρ hρ v hv x) w)⟫_𝕜 =
    ∫ t, ⟪e, ρ (sandwichCoeff α u F v x t r) w⟫_𝕜 ∂μ := by
  let U := haarRegularSupportedColumn μ (haarRegularLeftField μ ρ hρ u)
    (hasCompactSupport_haarRegularLeftField μ ρ hρ u hu) e
  let V := haarRegularSupportedColumn μ (compactRegularRightField α ρ hρ v x)
    (hasCompactSupport_haarRegularRightField α ρ hρ v hv x) w
  have hU := haarRegularSupportedColumn_ae μ (haarRegularLeftField μ ρ hρ u)
    (hasCompactSupport_haarRegularLeftField μ ρ hρ u hu) e
  have hV := haarRegularSupportedColumn_ae μ (compactRegularRightField α ρ hρ v x)
    (hasCompactSupport_haarRegularRightField α ρ hρ v hv x) w
  let T (s : G) : 𝕜 := ⟪e, ρ (sandwichCoeff α u F v x s r) w⟫_𝕜
  change ⟪U, (P).homogeneous r (F r) V⟫_𝕜 = ∫ t, T t ∂μ
  rw [MeasureTheory.L2.inner_def, ← integral_modular_smul_comp_inv μ T]
  apply integral_congr_ae
  filter_upwards [hU, haarRegularDiagonal_ae α μ ρ hρ (F r) (haarRegularShift (𝕜 := 𝕜) μ r V),
    haarRegularShift_ae (𝕜 := 𝕜) μ r V, (measurePreserving_mul_left μ r⁻¹).quasiMeasurePreserving.ae hV]
    with s hu' hd hs hv'
  change ⟪U s, haarRegularDiagonal α μ ρ hρ (F r) (haarRegularShift (𝕜 := 𝕜) μ r V) s⟫_𝕜 = _
  rw [hd, hs, hv']
  change (U : G → H) s = (haarRegularLeftField μ ρ hρ u s) e at hu'
  rw [hu']
  simp only [T, sandwichCoeff, inv_inv]
  change ⟪(algebraMap ℝ 𝕜 (modularCharacter s : ℝ)) • (ρ (star (u s⁻¹))) e,
    ρ (α s⁻¹ (F r)) (ρ (α ((r⁻¹ * s)⁻¹) (v ((r⁻¹ * s) * x))) w)⟫_𝕜 =
    (modularCharacter s : ℝ) • ⟪e, ρ (u s⁻¹ * α s⁻¹ (F r * α r (v (r⁻¹ * (s * x))))) w⟫_𝕜
  simp only [mul_inv_rev, inv_inv, mul_assoc]
  simp only [inner_smul_left, RCLike.conj_ofReal, hstar, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, map_mul, _root_.mul_apply_eq_comp, ← α.mul_apply]
  rw [Algebra.smul_def]

include hstar in
theorem haarRegularSandwich (u F v : C(G, A)) (x : G)
    (hu : HasCompactSupport u) (hF : HasCompactSupport F) (hv : HasCompactSupport v) :
    ρ (twistedConvolution α μ u (twistedConvolution α μ F v) x) =
      (haarRegularSupportedColumn μ (haarRegularLeftField μ ρ hρ u)
        (hasCompactSupport_haarRegularLeftField μ ρ hρ u hu)).adjoint.comp
        (((P).integratedHaarAlgHom μ
          (HaarCrossedProduct.ofIntegrable (α := α) F (F.continuous.integrable_of_hasCompactSupport hF))).comp
          (haarRegularSupportedColumn μ (compactRegularRightField α ρ hρ v x)
            (hasCompactSupport_haarRegularRightField α ρ hρ v hv x))) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left 𝕜
  intro e
  let T : A →L[ℝ] 𝕜 := ((innerSL 𝕜 e).comp
    ((ContinuousLinearMap.apply 𝕜 H w).comp (compactCoefficientCLM ρ hρ))).restrictScalars ℝ
  let U := haarRegularSupportedColumn μ (haarRegularLeftField μ ρ hρ u)
    (hasCompactSupport_haarRegularLeftField μ ρ hρ u hu)
  let V := haarRegularSupportedColumn μ (compactRegularRightField α ρ hρ v x)
    (hasCompactSupport_haarRegularRightField α ρ hρ v hv x)
  let L := (innerSL 𝕜 (U e)).restrictScalars ℝ
  have hFi : Integrable (F : G → A) μ := F.continuous.integrable_of_hasCompactSupport hF
  let f := HaarCrossedProduct.ofIntegrable (α := α) F hFi
  have hintegrated : (P).integratedHaarAlgHom μ f = (P).integratedFunction μ F hFi :=
    (P).integratedFunction_congr μ (HaarCrossedProduct.integrable f) hFi (HaarCrossedProduct.coe_ofIntegrable _ _)
  change T (twistedConvolution α μ u (twistedConvolution α μ F v) x) =
    ⟪e, U.adjoint ((P).integratedHaarAlgHom μ f (V w))⟫_𝕜
  rw [ContinuousLinearMap.adjoint_inner_right, hintegrated, (P).integratedFunction_apply]
  change T (twistedConvolution α μ u (twistedConvolution α μ F v) x) =
    L (∫ r, (P).homogeneous r (F r) (V w) ∂μ)
  rw [← L.integral_comp_comm ((P).integrable_homogeneous_apply μ hFi (V w))]
  have hk : Integrable (fun z : G × G => T (sandwichCoeff α u F v x z.1 z.2)) (μ.prod μ) :=
    (T.continuous.comp (continuous_sandwichCoeff α u F v x)).integrable_of_hasCompactSupport
      ((hasCompactSupport_sandwichCoeff α u F v x hu hF).comp_left (map_zero T))
  obtain ⟨Cv, hCv⟩ := hv.exists_bound_of_continuous v.continuous
  have hFv : Continuous (twistedConvolution α μ F v) :=
    continuous_twistedConvolution α μ hFi v.continuous hCv
  obtain ⟨C, hC⟩ := (hasCompactSupport_twistedConvolution α μ hF hv).exists_bound_of_continuous hFv
  have hUi := integrable_twistedConvolution_at α μ (u.continuous.integrable_of_hasCompactSupport hu) hFv hC x
  change T (∫ t, u t * α t (twistedConvolution α μ F v (t⁻¹ * x)) ∂μ) = _
  rw [← T.integral_comp_comm hUi]
  calc
    _ = ∫ t, ∫ r, T (sandwichCoeff α u F v x t r) ∂μ ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      let M : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A (u t)).comp ((α.toContinuousLinearMap t).restrictScalars ℝ)
      have hM := integrable_twistedConvolution_at α μ hFi v.continuous hCv (t⁻¹ * x)
      change T (M (∫ r, F r * α r (v (r⁻¹ * (t⁻¹ * x))) ∂μ)) =
        ∫ r, (T.comp M) (F r * α r (v (r⁻¹ * (t⁻¹ * x)))) ∂μ
      exact ((T.comp M).integral_comp_comm hM).symm
    _ = ∫ r, ∫ t, T (sandwichCoeff α u F v x t r) ∂μ ∂μ := integral_integral_swap hk
    _ = _ := integral_congr_ae (ae_of_all μ fun r => (regularSandwich_inner α μ ρ hρ hstar u F v x r e w hu hv).symm)

include hstar in
theorem exists_haarRegularSandwich_norm_bound (hiso : ∀ a, ‖ρ a‖ = ‖a‖)
    (u v : C(G, A)) (hu : HasCompactSupport u) (hv : HasCompactSupport v) {S : Set G} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : C(G, A)) (hF : HasCompactSupport F) (x : G), x ∈ S →
      ‖twistedConvolution α μ u (twistedConvolution α μ F v) x‖ ≤ C *
        ‖(P).integratedHaarAlgHom μ
          (HaarCrossedProduct.ofIntegrable (α := α) F (F.continuous.integrable_of_hasCompactSupport hF))‖ := by
  let T : Set G := tsupport v * S⁻¹
  have hT : IsCompact T := hv.mul hS.inv
  obtain ⟨b, hb⟩ := hv.exists_bound_of_continuous v.continuous
  let C₀ := max b 0
  let C₁ := C₀ * (μ.real T) ^ (1 / 2 : ℝ)
  let U := haarRegularSupportedColumn μ (haarRegularLeftField μ ρ hρ u)
    (hasCompactSupport_haarRegularLeftField μ ρ hρ u hu)
  refine ⟨‖U‖ * C₁, by dsimp [C₀, C₁]; positivity, fun F hF x hx => ?_⟩
  let V := haarRegularSupportedColumn μ (compactRegularRightField α ρ hρ v x)
    (hasCompactSupport_haarRegularRightField α ρ hρ v hv x)
  have hV : ‖V‖ ≤ C₁ := by
    have hx' : {x⁻¹} ⊆ S⁻¹ := singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hx)
    exact norm_haarRegularSupportedColumn_le μ _ _ hT hT.isClosed.measurableSet
      ((support_haarRegularRightField_subset α ρ hρ v x).trans (Set.mul_subset_mul subset_rfl hx'))
      (le_max_right _ _) (fun g => (hρ _).trans (by rw [α.norm_apply]; exact (hb _).trans (le_max_left _ _)))
  let R := (P).integratedHaarAlgHom μ
    (HaarCrossedProduct.ofIntegrable (α := α) F (F.continuous.integrable_of_hasCompactSupport hF))
  rw [← hiso, haarRegularSandwich α μ ρ hρ hstar u F v x hu hF hv]
  change ‖U.adjoint.comp (R.comp V)‖ ≤ (‖U‖ * C₁) * ‖R‖
  calc
    _ ≤ ‖U.adjoint‖ * ‖R.comp V‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖U‖ * (‖R‖ * C₁) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hV (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end Bost.LocallyCompact
