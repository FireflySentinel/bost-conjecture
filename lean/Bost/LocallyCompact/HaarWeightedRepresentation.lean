module

public import Bost.LocallyCompact.HaarWeightedAlgebra
public import Bost.LocallyCompact.IntegratedRepresentation

@[expose] public section

noncomputable section
open Bost.Analytic MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap

namespace Bost.LocallyCompact

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  {α : IsometricAction 𝕜 G A} {L : ContinuousLength G}

structure WeightedCovariantRepresentation (α : IsometricAction 𝕜 G A) (L : ContinuousLength G) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] where
  action : WeightedAction (𝕜 := 𝕜) L V
  representation : A →ₙₐ[𝕜] (V →L[𝕜] V)
  representation_bound (a : A) : ‖representation a‖ ≤ ‖a‖
  covariant (g : G) (a : A) (x : V) :
    action.action g (representation a x) = representation (α g a) (action.action g x)

namespace WeightedCovariantRepresentation

variable (P : WeightedCovariantRepresentation α L V) (μ : Measure G)

def representationCLM : A →L[𝕜] (V →L[𝕜] V) :=
  ({ toFun := P.representation, map_add' := map_add _, map_smul' := map_smul _ } :
    A →ₗ[𝕜] (V →L[𝕜] V)).mkContinuous 1 fun a => by rw [one_mul]; exact P.representation_bound a

def homogeneous (g : G) (a : A) : V →L[𝕜] V := P.representation a ∘L (P.action.action g).toContinuousLinearMap

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
@[simp] theorem homogeneous_apply (g : G) (a : A) (x : V) :
    P.homogeneous g a x = P.representation a (P.action.action g x) := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
theorem continuous_homogeneous : Continuous (fun z : G × A × V => P.homogeneous z.1 z.2.1 z.2.2) :=
  (P.representationCLM.continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
    (P.action.continuous_apply.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
theorem homogeneous_mul_apply (g h : G) (a b : A) (x : V) :
    P.homogeneous g a (P.homogeneous h b x) = P.homogeneous (g * h) (a * α g b) x := by
  simp only [homogeneous_apply, P.covariant, map_mul]
  rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
theorem homogeneous_bound (g : G) (a : A) (x : V) :
    ‖P.homogeneous g a x‖ ≤ ‖weightedRepresentative L (fun _ : G => a) g‖ * ‖x‖ := by
  rw [homogeneous_apply, weightedRepresentative, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ L.weight g from (Real.exp_pos (L g)).le)]
  calc
    _ ≤ ‖a‖ * ‖P.action.action g x‖ := ((P.representation a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (P.representation_bound a) (norm_nonneg _))
    _ ≤ ‖a‖ * (L.weight g * ‖x‖) := mul_le_mul_of_nonneg_left (P.action.growth g x) (norm_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm ‖a‖]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
theorem integrable_homogeneous_apply {f : G → A} (hf : AEStronglyMeasurable f μ)
    (hw : Integrable (weightedRepresentative L f) μ) (x : V) :
    Integrable (fun g => P.homogeneous g (f g) x) μ :=
  (hw.norm.mul_const ‖x‖).mono'
    (P.continuous_homogeneous.comp_aestronglyMeasurable
      (measurable_id.aestronglyMeasurable.prodMk (hf.prodMk aestronglyMeasurable_const)))
    (ae_of_all _ fun g => P.homogeneous_bound g (f g) x)

def integratedFunction (f : G → A) (hf : AEStronglyMeasurable f μ)
    (hw : Integrable (weightedRepresentative L f) μ) : V →L[𝕜] V :=
  ({ toFun x := ∫ g, P.homogeneous g (f g) x ∂μ
     map_add' x y := by
       simp only [map_add]
       exact integral_add (P.integrable_homogeneous_apply μ hf hw x) (P.integrable_homogeneous_apply μ hf hw y)
     map_smul' c x := by simp only [map_smul, RingHom.id_apply]; exact integral_smul c _ } :
      V →ₗ[𝕜] V).mkContinuous (weightedNorm μ L f) fun x => by
    calc
      _ ≤ ∫ g, ‖P.homogeneous g (f g) x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ g, ‖weightedRepresentative L f g‖ * ‖x‖ ∂μ :=
        integral_mono (P.integrable_homogeneous_apply μ hf hw x).norm (hw.norm.mul_const ‖x‖)
          (fun g => P.homogeneous_bound g (f g) x)
      _ = _ := integral_mul_const _ _

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CompleteSpace V] in
@[simp] theorem integratedFunction_apply (f : G → A) (hf : AEStronglyMeasurable f μ)
    (hw : Integrable (weightedRepresentative L f) μ) (x : V) :
    P.integratedFunction μ f hf hw x = ∫ g, P.homogeneous g (f g) x ∂μ := rfl

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CompleteSpace V] in
theorem norm_integratedFunction_le (f : G → A) (hf : AEStronglyMeasurable f μ)
    (hw : Integrable (weightedRepresentative L f) μ) :
    ‖P.integratedFunction μ f hf hw‖ ≤ weightedNorm μ L f := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro x
  rw [integratedFunction_apply]
  calc
    _ ≤ ∫ g, ‖P.homogeneous g (f g) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g, ‖weightedRepresentative L f g‖ * ‖x‖ ∂μ :=
      integral_mono (P.integrable_homogeneous_apply μ hf hw x).norm (hw.norm.mul_const ‖x‖)
        (fun g => P.homogeneous_bound g (f g) x)
    _ = _ := integral_mul_const _ _

variable [α.StronglyContinuous] [IsMulLeftInvariant μ] [SFinite μ]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem integratedFunction_mul {f k : G → A} (hf : Integrable f μ) (hk : Integrable k μ)
    (hfw : Integrable (weightedRepresentative L f) μ) (hkw : Integrable (weightedRepresentative L k) μ) :
    P.integratedFunction μ (twistedConvolution α μ f k) (integrable_twistedConvolution α μ hf hk).1
      (integrable_weighted_twistedConvolution α μ L hf hk hfw hkw) =
    P.integratedFunction μ f hf.1 hfw * P.integratedFunction μ k hk.1 hkw := by
  apply ContinuousLinearMap.ext
  intro x
  let B (z : G × G) := P.homogeneous z.1 (f z.1) (P.homogeneous z.2 (k z.2) x)
  let C (z : G × G) := B (z.1, z.1⁻¹ * z.2)
  have hB : Integrable B (μ.prod μ) := by
    have hfst : AEStronglyMeasurable (fun z : G × G => z.1) (μ.prod μ) := measurable_fst.aestronglyMeasurable
    have hf' := hf.1.comp_quasiMeasurePreserving (μ := μ.prod μ) quasiMeasurePreserving_fst
    have hk' := (P.integrable_homogeneous_apply μ hk.1 hkw x).1.comp_quasiMeasurePreserving
      (μ := μ.prod μ) quasiMeasurePreserving_snd
    refine ((hfw.norm.mul_prod hkw.norm).mul_const ‖x‖).mono'
      (P.continuous_homogeneous.comp_aestronglyMeasurable (hfst.prodMk (hf'.prodMk hk')))
      (ae_of_all _ fun z => ?_)
    calc
      ‖B z‖ ≤ ‖weightedRepresentative L f z.1‖ * ‖P.homogeneous z.2 (k z.2) x‖ := P.homogeneous_bound _ _ _
      _ ≤ ‖weightedRepresentative L f z.1‖ * (‖weightedRepresentative L k z.2‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (P.homogeneous_bound _ _ _) (norm_nonneg _)
      _ = _ := by rw [mul_assoc]
  have hC : Integrable C (μ.prod μ) := (measurePreserving_prod_inv_mul μ μ).integrable_comp_of_integrable hB
  change (∫ h, P.homogeneous h (twistedConvolution α μ f k h) x ∂μ) =
    ∫ g, P.homogeneous g (f g) (∫ h, P.homogeneous h (k h) x ∂μ) ∂μ
  calc
    _ = ∫ h, ∫ g, C (g,h) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [(integrable_convolutionKernel α μ hf hk).prod_left_ae] with h hh
      let F := (ContinuousLinearMap.apply 𝕜 V (P.action.action h x)).comp P.representationCLM
      have hF (g : G) : C (g,h) = F (convolutionKernel α f k (g,h)) := by
        change P.homogeneous g (f g) (P.homogeneous (g⁻¹ * h) (k (g⁻¹ * h)) x) = _
        rw [P.homogeneous_mul_apply, mul_inv_cancel_left]
        rfl
      simp only [hF]
      exact (F.integral_comp_comm hh).symm
    _ = ∫ z, C z ∂μ.prod μ := (integral_prod_symm _ hC).symm
    _ = ∫ z, B z ∂μ.prod μ := (measurePreserving_prod_inv_mul μ μ).integral_comp
      (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding B
    _ = ∫ g, ∫ h, B (g,h) ∂μ ∂μ := integral_prod _ hB
    _ = _ := integral_congr_ae (ae_of_all _ fun g =>
      (P.homogeneous g (f g)).integral_comp_comm (P.integrable_homogeneous_apply μ hk.1 hkw x))

open WeightedHaarCrossedProduct in
def integratedWeightedHaar (a : WeightedHaarCrossedProduct α μ L) : V →L[𝕜] V :=
  P.integratedFunction μ (unweight L a) (integrable_unweight a.integrable).1
    (by rw [weightedRepresentative_unweight]; exact a.integrable)

open WeightedHaarCrossedProduct in
omit [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CompleteSpace V] in
@[simp] theorem integratedWeightedHaar_apply (a : WeightedHaarCrossedProduct α μ L) (x : V) :
    P.integratedWeightedHaar μ a x = ∫ g, P.homogeneous g (unweight L a g) x ∂μ := rfl

open WeightedHaarCrossedProduct in
omit [CompleteSpace V] in
theorem norm_integratedWeightedHaar_le (a : WeightedHaarCrossedProduct α μ L) :
    ‖P.integratedWeightedHaar μ a‖ ≤ ‖a‖ := by
  unfold integratedWeightedHaar
  exact (P.norm_integratedFunction_le μ _ _ _).trans_eq (by
    rw [weightedNorm, weightedRepresentative_unweight, norm_eq a])

open WeightedHaarCrossedProduct in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem integratedWeightedHaar_mul (a b : WeightedHaarCrossedProduct α μ L) :
    P.integratedWeightedHaar μ (a * b) = P.integratedWeightedHaar μ a * P.integratedWeightedHaar μ b := by
  let f := unweight L a
  let k := unweight L b
  have hf : Integrable f μ := integrable_unweight a.integrable
  have hk : Integrable k μ := integrable_unweight b.integrable
  have hfw : Integrable (weightedRepresentative L f) μ := by
    show Integrable (weightedRepresentative L (unweight L a)) μ
    rw [weightedRepresentative_unweight]
    exact a.integrable
  have hkw : Integrable (weightedRepresentative L k) μ := by
    show Integrable (weightedRepresentative L (unweight L b)) μ
    rw [weightedRepresentative_unweight]
    exact b.integrable
  have hm := P.integratedFunction_mul μ hf hk hfw hkw
  have hmul : P.integratedWeightedHaar μ (a * b) =
      P.integratedFunction μ _ (integrable_twistedConvolution α μ hf hk).1
        (integrable_weighted_twistedConvolution α μ L hf hk hfw hkw) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [integratedWeightedHaar_apply, integratedFunction_apply]
    exact integral_congr_ae ((unweight_mul a b).mono fun g hg => congrArg (fun v => P.homogeneous g v x) hg)
  exact hmul.trans hm

open WeightedHaarCrossedProduct in
def integratedWeightedHaarAlgHom : WeightedHaarCrossedProduct α μ L →ₙₐ[𝕜] (V →L[𝕜] V) where
  toFun := P.integratedWeightedHaar μ
  map_mul' := P.integratedWeightedHaar_mul μ
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    rw [integratedWeightedHaar_apply]
    change (∫ g, P.homogeneous g (unweight L (0 : WeightedHaarCrossedProduct α μ L) g) x ∂μ) = 0
    rw [← show (∫ _ : G, (0 : V) ∂μ) = 0 by simp]
    apply integral_congr_ae
    have h0 : (0 : WeightedHaarCrossedProduct α μ L) =ᵐ[μ] (0 : G → A) := Lp.coeFn_zero A 1 μ
    filter_upwards [h0] with g hg
    simp [unweight, hg]
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [integratedWeightedHaar_apply, _root_.add_apply]
    have hi (c : WeightedHaarCrossedProduct α μ L) : Integrable (fun g => P.homogeneous g (unweight L c g) x) μ :=
      P.integrable_homogeneous_apply μ (integrable_unweight c.integrable).1
        (by rw [weightedRepresentative_unweight]; exact c.integrable) x
    rw [← integral_add (hi a) (hi b)]
    apply integral_congr_ae
    have hab : (a + b : WeightedHaarCrossedProduct α μ L) =ᵐ[μ] (a : G → A) + b :=
      Lp.coeFn_add (show Lp A 1 μ from a) (show Lp A 1 μ from b)
    filter_upwards [hab] with g hg
    simp only [homogeneous_apply, unweight, hg, Pi.add_apply, smul_add, map_add, _root_.add_apply]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [integratedWeightedHaar_apply, _root_.smul_apply, MonoidHom.id_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    have hca : (c • a : WeightedHaarCrossedProduct α μ L) =ᵐ[μ] c • (a : G → A) :=
      Lp.coeFn_smul c (show Lp A 1 μ from a)
    filter_upwards [hca] with g hg
    simp only [homogeneous_apply, unweight, hg, Pi.smul_apply, smul_comm (L.weight g)⁻¹ c,
      map_smul, _root_.smul_apply]

end WeightedCovariantRepresentation
end Bost.LocallyCompact
