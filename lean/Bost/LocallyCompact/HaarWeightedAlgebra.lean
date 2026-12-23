module

public import Bost.LocallyCompact.HaarWeighted
public import Bost.LocallyCompact.HaarCrossedProduct

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal
open Bost.Analytic

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

def WeightedHaarCrossedProduct (_α : IsometricAction 𝕜 G A) (μ : Measure G) (_L : ContinuousLength G) : Type _ :=
  Lp A 1 μ

namespace WeightedHaarCrossedProduct

variable {α : IsometricAction 𝕜 G A} {μ : Measure G} {L : ContinuousLength G}

instance : NormedAddCommGroup (WeightedHaarCrossedProduct α μ L) := inferInstanceAs (NormedAddCommGroup (Lp A 1 μ))
instance : NormedSpace 𝕜 (WeightedHaarCrossedProduct α μ L) := inferInstanceAs (NormedSpace 𝕜 (Lp A 1 μ))
instance : CompleteSpace (WeightedHaarCrossedProduct α μ L) := inferInstanceAs (CompleteSpace (Lp A 1 μ))
instance : CoeFun (WeightedHaarCrossedProduct α μ L) (fun _ => G → A) := ⟨fun a => (show Lp A 1 μ from a)⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem integrable (a : WeightedHaarCrossedProduct α μ L) : Integrable a μ := L1.integrable_coeFn (show Lp A 1 μ from a)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem norm_eq (a : WeightedHaarCrossedProduct α μ L) : ‖a‖ = ∫ g, ‖a g‖ ∂μ :=
  L1.norm_eq_integral_norm (show Lp A 1 μ from a)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
@[ext] theorem ext {a b : WeightedHaarCrossedProduct α μ L} (h : a =ᵐ[μ] b) : a = b := Lp.ext h

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem weight_pos (g : G) : 0 < L.weight g := Real.exp_pos _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem weight_one_le (g : G) : 1 ≤ L.weight g := Real.one_le_exp_iff.mpr (L.nonneg g)

def unweight (L : ContinuousLength G) (f : G → A) (g : G) : A := (L.weight g)⁻¹ • f g

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem weightedRepresentative_unweight (f : G → A) : weightedRepresentative L (unweight L f) = f := by
  funext g
  change L.weight g • ((L.weight g)⁻¹ • f g) = f g
  rw [smul_smul, mul_inv_cancel₀ (weight_pos (L := L) g).ne', one_smul]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[simp] theorem unweight_weightedRepresentative (f : G → A) : unweight L (weightedRepresentative L f) = f := by
  funext g
  change (L.weight g)⁻¹ • (L.weight g • f g) = f g
  rw [smul_smul, inv_mul_cancel₀ (weight_pos (L := L) g).ne', one_smul]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem integrable_unweight {f : G → A} (hf : Integrable f μ) : Integrable (unweight L f) μ := by
  have hc : Continuous (fun g : G => (L.weight g)⁻¹) :=
    (Real.continuous_exp.comp L.continuous_toFun).inv₀ fun g => (weight_pos (L := L) g).ne'
  refine hf.mono (hc.aestronglyMeasurable.smul hf.1) (ae_of_all μ fun g => ?_)
  have h₁ : (L.weight g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (weight_one_le (L := L) g)
  rw [unweight, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (weight_pos (L := L) g).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) h₁

def toUnweighted (a : WeightedHaarCrossedProduct α μ L) : HaarCrossedProduct α μ :=
  HaarCrossedProduct.ofIntegrable (unweight L a) (integrable_unweight a.integrable)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem toUnweighted_coe (a : WeightedHaarCrossedProduct α μ L) :
    toUnweighted a =ᵐ[μ] unweight L a := HaarCrossedProduct.coe_ofIntegrable _ _

def ofIntegrable (f : G → A) (hf : Integrable (weightedRepresentative L f) μ) :
    WeightedHaarCrossedProduct α μ L := (memLp_one_iff_integrable.mpr hf).toLp (weightedRepresentative L f)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_ofIntegrable (f : G → A) (hf : Integrable (weightedRepresentative L f) μ) :
    (ofIntegrable (α := α) f hf) =ᵐ[μ] weightedRepresentative L f := MemLp.coeFn_toLp _

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem toUnweighted_ofIntegrable (f : G → A) (hf : Integrable f μ)
    (hw : Integrable (weightedRepresentative L f) μ) :
    toUnweighted (ofIntegrable (α := α) f hw) = HaarCrossedProduct.ofIntegrable f hf := by
  apply HaarCrossedProduct.ext
  refine (toUnweighted_coe _).trans ?_
  have h : unweight L (ofIntegrable (α := α) f hw) =ᵐ[μ] unweight L (weightedRepresentative L f) :=
    (coe_ofIntegrable (α := α) f hw).mono fun g he => congrArg ((L.weight g)⁻¹ • ·) he
  rw [unweight_weightedRepresentative] at h
  exact h.trans (HaarCrossedProduct.coe_ofIntegrable (α := α) f hf).symm

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem toUnweighted_injective : Function.Injective (toUnweighted (α := α) (μ := μ) (L := L)) := by
  intro a b h
  apply ext
  filter_upwards [toUnweighted_coe a, toUnweighted_coe b] with g ha hb
  have hab : unweight L a g = unweight L b g :=
    ha.symm.trans ((congrArg (fun x : HaarCrossedProduct α μ => x g) h).trans hb)
  have he := congrArg (L.weight g • ·) hab
  simpa only [unweight, smul_smul, mul_inv_cancel₀ (weight_pos (L := L) g).ne', one_smul] using he

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
private theorem coe_zero : (0 : WeightedHaarCrossedProduct α μ L) =ᵐ[μ] (0 : G → A) := Lp.coeFn_zero A 1 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_add (a b : WeightedHaarCrossedProduct α μ L) :
    (a + b : WeightedHaarCrossedProduct α μ L) =ᵐ[μ] a + b :=
  Lp.coeFn_add (show Lp A 1 μ from a) (show Lp A 1 μ from b)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem coe_smul (c : 𝕜) (a : WeightedHaarCrossedProduct α μ L) :
    (c • a : WeightedHaarCrossedProduct α μ L) =ᵐ[μ] c • (a : G → A) :=
  Lp.coeFn_smul c (show Lp A 1 μ from a)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem norm_toUnweighted_le (a : WeightedHaarCrossedProduct α μ L) : ‖toUnweighted a‖ ≤ ‖a‖ := by
  rw [HaarCrossedProduct.norm_eq, norm_eq, integral_congr_ae ((toUnweighted_coe a).mono fun _ h => congrArg norm h)]
  apply integral_mono (integrable_unweight (L := L) a.integrable).norm a.integrable.norm
  intro g
  change ‖(L.weight g)⁻¹ • a g‖ ≤ ‖a g‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (weight_pos (L := L) g).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (weight_one_le (L := L) g))

def forgetWeight : WeightedHaarCrossedProduct α μ L →L[𝕜] HaarCrossedProduct α μ :=
  (show WeightedHaarCrossedProduct α μ L →ₗ[𝕜] HaarCrossedProduct α μ from
    { toFun := toUnweighted
      map_add' a b := by
        apply HaarCrossedProduct.ext
        filter_upwards [toUnweighted_coe (a + b), coe_add a b, toUnweighted_coe a, toUnweighted_coe b,
          HaarCrossedProduct.coe_add (toUnweighted a) (toUnweighted b)] with g h h' ha hb hc
        rw [h, hc, Pi.add_apply, ha, hb, unweight, h', Pi.add_apply, smul_add]
        rfl
      map_smul' c a := by
        apply HaarCrossedProduct.ext
        filter_upwards [toUnweighted_coe (c • a), coe_smul c a, toUnweighted_coe a,
          HaarCrossedProduct.coe_smul c (toUnweighted a)] with g h h' ha hc
        change toUnweighted (c • a) g = (c • toUnweighted a : HaarCrossedProduct α μ) g
        calc
          _ = unweight L (c • a : WeightedHaarCrossedProduct α μ L) g := h
          _ = (L.weight g)⁻¹ • (c • a g) := congrArg ((L.weight g)⁻¹ • ·) h'
          _ = c • ((L.weight g)⁻¹ • a g) := smul_comm _ _ _
          _ = c • toUnweighted a g := congrArg (c • ·) ha.symm
          _ = _ := hc.symm }).mkContinuous 1 fun a => by
    change ‖toUnweighted a‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact norm_toUnweighted_le a

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
@[simp] theorem forgetWeight_apply (a : WeightedHaarCrossedProduct α μ L) : forgetWeight a = toUnweighted a := rfl

variable [α.StronglyContinuous] [IsMulLeftInvariant μ] [SFinite μ]

def product (a b : WeightedHaarCrossedProduct α μ L) : G → A :=
  weightedRepresentative L (twistedConvolution α μ (unweight L a) (unweight L b))

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem integrable_product (a b : WeightedHaarCrossedProduct α μ L) : Integrable (product a b) μ :=
  integrable_weighted_twistedConvolution α μ L (integrable_unweight a.integrable) (integrable_unweight b.integrable)
    (by simpa only [weightedRepresentative_unweight] using a.integrable)
    (by simpa only [weightedRepresentative_unweight] using b.integrable)

instance : Mul (WeightedHaarCrossedProduct α μ L) where
  mul a b := (memLp_one_iff_integrable.mpr (integrable_product a b)).toLp (product a b)

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private theorem coe_mul (a b : WeightedHaarCrossedProduct α μ L) :
    (a * b : WeightedHaarCrossedProduct α μ L) =ᵐ[μ] product a b := MemLp.coeFn_toLp _

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem weightedMul_coe (a b : WeightedHaarCrossedProduct α μ L) :
    (a * b : WeightedHaarCrossedProduct α μ L) =ᵐ[μ]
      weightedRepresentative L (twistedConvolution α μ (unweight L a) (unweight L b)) := coe_mul a b

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem unweight_mul (a b : WeightedHaarCrossedProduct α μ L) :
    unweight L (a * b : WeightedHaarCrossedProduct α μ L) =ᵐ[μ]
      twistedConvolution α μ (unweight L a) (unweight L b) := by
  have he : unweight L (a * b : WeightedHaarCrossedProduct α μ L) =ᵐ[μ] unweight L (product a b) :=
    (coe_mul a b).mono fun g h => congrArg ((L.weight g)⁻¹ • ·) h
  rw [product, unweight_weightedRepresentative] at he
  exact he

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
omit [CompleteSpace A] in
theorem forgetWeight_mul (a b : WeightedHaarCrossedProduct α μ L) :
    forgetWeight (a * b) = forgetWeight a * forgetWeight b := by
  apply HaarCrossedProduct.ext
  calc
    (forgetWeight (a * b) : HaarCrossedProduct α μ) =ᵐ[μ] unweight L (a * b : WeightedHaarCrossedProduct α μ L) :=
      toUnweighted_coe (a * b)
    _ =ᵐ[μ] unweight L (product a b) := (coe_mul a b).mono fun g h => congrArg ((L.weight g)⁻¹ • ·) h
    _ =ᵐ[μ] twistedConvolution α μ (unweight L a) (unweight L b) := by
      rw [product, unweight_weightedRepresentative]
    _ =ᵐ[μ] (forgetWeight a * forgetWeight b : HaarCrossedProduct α μ) :=
      ((HaarCrossedProduct.coe_mul (forgetWeight a) (forgetWeight b)).trans
        (twistedConvolution_congr α μ (toUnweighted_coe a) (toUnweighted_coe b))).symm

omit [CompleteSpace A] in
omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
theorem norm_mul_le (a b : WeightedHaarCrossedProduct α μ L) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq (a * b), norm_eq a, norm_eq b,
    integral_congr_ae ((coe_mul a b).mono fun _ h => congrArg norm h)]
  change weightedNorm μ L (twistedConvolution α μ (unweight L a) (unweight L b)) ≤ _
  simpa only [weightedNorm, weightedRepresentative_unweight] using
    weightedNorm_twistedConvolution_le α μ L (integrable_unweight (L := L) a.integrable)
      (integrable_unweight (L := L) b.integrable)
      (by simpa only [weightedRepresentative_unweight] using a.integrable)
      (by simpa only [weightedRepresentative_unweight] using b.integrable)

instance : NonUnitalNormedRing (WeightedHaarCrossedProduct α μ L) :=
  let f : WeightedHaarCrossedProduct α μ L →L[𝕜] HaarCrossedProduct α μ := forgetWeight
  have hf : Function.Injective f := toUnweighted_injective
  { (inferInstance : NormedAddCommGroup (WeightedHaarCrossedProduct α μ L)),
      hf.nonUnitalRing f (map_zero f) (map_add f) forgetWeight_mul
        (map_neg f) (map_sub f) (map_nsmul f) (map_zsmul f) with
    norm_mul_le := WeightedHaarCrossedProduct.norm_mul_le }

def unweightedAlgHom : WeightedHaarCrossedProduct α μ L →ₙₐ[𝕜] HaarCrossedProduct α μ where
  toFun := forgetWeight
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' := forgetWeight_mul

instance [IsScalarTower 𝕜 A A] : IsScalarTower 𝕜 (WeightedHaarCrossedProduct α μ L)
    (WeightedHaarCrossedProduct α μ L) where
  smul_assoc c a b := toUnweighted_injective <| by
    change unweightedAlgHom ((c • a) * b) = unweightedAlgHom (c • (a * b))
    rw [map_mul, map_smul, map_smul, map_mul, smul_mul_assoc]

instance [SMulCommClass 𝕜 A A] : SMulCommClass 𝕜 (WeightedHaarCrossedProduct α μ L)
    (WeightedHaarCrossedProduct α μ L) where
  smul_comm c a b := toUnweighted_injective <| by
    change unweightedAlgHom (c • (a * b)) = unweightedAlgHom (a * (c • b))
    rw [map_smul, map_mul, map_mul, map_smul, mul_smul_comm]

variable {M : ContinuousLength G}

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem norm_weighted_unweight_le (hle : ∀ g, L g ≤ M g) (f : G → A) (g : G) :
    ‖weightedRepresentative L (unweight M f) g‖ ≤ ‖f g‖ := by
  have hpos := weight_pos (L := M) g
  have hw : L.weight g ≤ M.weight g := Real.exp_le_exp.mpr (hle g)
  change ‖L.weight g • ((M.weight g)⁻¹ • f g)‖ ≤ ‖f g‖
  rw [smul_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (weight_pos (L := L) g).le (inv_nonneg.mpr hpos.le))]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr hpos.le)).trans_eq (mul_inv_cancel₀ hpos.ne'))

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
omit [α.StronglyContinuous] [μ.IsMulLeftInvariant] [SFinite μ] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem integrable_weighted_of_le (hle : ∀ g, L g ≤ M g) (a : WeightedHaarCrossedProduct α μ M) :
    Integrable (weightedRepresentative L (unweight M a)) μ := by
  have hm : AEStronglyMeasurable (fun g : G => L.weight g) μ :=
    (Real.continuous_exp.comp L.continuous_toFun).aestronglyMeasurable
  exact a.integrable.mono (hm.smul (integrable_unweight a.integrable).1) (ae_of_all _ (norm_weighted_unweight_le hle a))

def weightInclusion (hle : ∀ g, L g ≤ M g) :
    WeightedHaarCrossedProduct α μ M →ₙₐ[𝕜] WeightedHaarCrossedProduct α μ L := by
  let F (a : WeightedHaarCrossedProduct α μ M) : WeightedHaarCrossedProduct α μ L :=
    ofIntegrable (unweight M a) (integrable_weighted_of_le hle a)
  have hF (a : WeightedHaarCrossedProduct α μ M) :
      (unweightedAlgHom (L := L)) (F a) = (unweightedAlgHom (L := M)) a :=
    toUnweighted_ofIntegrable _ (integrable_unweight a.integrable) _
  let hf := toUnweighted_injective (α := α) (μ := μ) (L := L)
  refine { toFun := F
           map_zero' := hf (by
             change unweightedAlgHom (F 0) = (unweightedAlgHom (L := L)) 0
             rw [hF, map_zero, map_zero])
           map_add' := fun a b => hf (by
             change unweightedAlgHom (F (a + b)) = unweightedAlgHom (F a + F b)
             rw [map_add, hF, hF, hF, map_add])
           map_smul' := fun c a => hf (by
             change unweightedAlgHom (F (c • a)) = unweightedAlgHom (c • F a)
             rw [map_smul, hF, hF, map_smul])
           map_mul' := fun a b => hf (by
             change unweightedAlgHom (F (a * b)) = unweightedAlgHom (F a * F b)
             rw [map_mul, hF, hF, hF, map_mul]) }

theorem weightInclusion_unweighted (hle : ∀ g, L g ≤ M g) (a : WeightedHaarCrossedProduct α μ M) :
    unweightedAlgHom (weightInclusion hle a) = unweightedAlgHom a :=
  toUnweighted_ofIntegrable _ (integrable_unweight a.integrable) (integrable_weighted_of_le hle a)

theorem weightInclusion_coe (hle : ∀ g, L g ≤ M g) (a : WeightedHaarCrossedProduct α μ M) :
    weightInclusion hle a =ᵐ[μ] weightedRepresentative L (unweight M a) :=
  coe_ofIntegrable (α := α) _ (integrable_weighted_of_le hle a)

theorem weightInclusion_norm_le (hle : ∀ g, L g ≤ M g) (a : WeightedHaarCrossedProduct α μ M) :
    ‖weightInclusion hle a‖ ≤ ‖a‖ := by
  have he := weightInclusion_coe hle a
  rw [norm_eq (weightInclusion hle a), norm_eq a, integral_congr_ae (he.mono fun _ h => congrArg norm h)]
  exact integral_mono (integrable_weighted_of_le hle a).norm a.integrable.norm (norm_weighted_unweight_le hle a)

theorem unweightedAlgHom_zero_surjective :
    Function.Surjective (unweightedAlgHom (α := α) (μ := μ) (L := ContinuousLength.zero)) := by
  intro a
  have hw : Integrable (weightedRepresentative ContinuousLength.zero a) μ := by
    refine a.integrable.congr (ae_of_all _ fun g => ?_)
    change a g = ContinuousLength.zero.weight g • a g
    rw [ContinuousLength.weight_zero, one_smul]
  refine ⟨ofIntegrable a hw, (toUnweighted_ofIntegrable a a.integrable hw).trans ?_⟩
  exact HaarCrossedProduct.ext (HaarCrossedProduct.coe_ofIntegrable a a.integrable)

theorem unweightedAlgHom_zero_isometry :
    Isometry (unweightedAlgHom (α := α) (μ := μ) (L := ContinuousLength.zero)) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  change ‖toUnweighted a‖ = ‖a‖
  rw [HaarCrossedProduct.norm_eq, norm_eq]
  apply integral_congr_ae
  filter_upwards [toUnweighted_coe a] with g hg
  rw [hg, unweight, ContinuousLength.weight_zero, inv_one, one_smul]

end WeightedHaarCrossedProduct
end Bost.LocallyCompact
