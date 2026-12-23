module

public import Bost.LocallyCompact.HaarCrossedProduct
public import Bost.LocallyCompact.HaarInversion
public import Bost.Analytic.CrossedInvolution

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
open Filter MeasureTheory MeasureTheory.Measure Topology

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [StarRing A] [CStarRing A] [StarModule ℝ A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] [α.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

def starRepresentative (f : G → A) (g : G) : A :=
  (modularCharacter g : ℝ) • α g (star (f g⁻¹))

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [α.StronglyContinuous] [α.PreservesStar] in
theorem starRepresentative_congr {f f' : G → A} (hf : f =ᵐ[μ] f') :
    starRepresentative α f =ᵐ[μ] starRepresentative α f' := by
  filter_upwards [(quasiMeasurePreserving_inv_haar μ).ae hf] with g hg
  exact congrArg (fun a => (modularCharacter g : ℝ) • α g (star a)) hg

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [StarModule ℝ A] [α.PreservesStar] in
theorem aestronglyMeasurable_starRepresentative {f : G → A} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (starRepresentative α f) μ := by
  have hd : AEStronglyMeasurable (fun g : G => (modularCharacter g : ℝ)) μ :=
    (NNReal.continuous_coe.comp (continuous_modularCharacter μ)).aestronglyMeasurable
  have hG : AEStronglyMeasurable (fun g : G => g) μ := measurable_id.aestronglyMeasurable
  have hi := hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_haar μ)
  have hs := continuous_star.comp_aestronglyMeasurable hi
  exact hd.smul (α.continuous_uncurry.comp_aestronglyMeasurable (hG.prodMk hs))

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [StarModule ℝ A] [α.StronglyContinuous] [α.PreservesStar] in
theorem enorm_starRepresentative (f : G → A) (g : G) :
    ‖starRepresentative α f g‖ₑ = modularDensity g * ‖f g⁻¹‖ₑ := by
  have h : ‖α g (star (f g⁻¹))‖₊ = ‖f g⁻¹‖₊ := NNReal.eq (by
    change ‖α g (star (f g⁻¹))‖ = ‖f g⁻¹‖
    rw [α.norm_apply, norm_star])
  rw [starRepresentative, enorm_smul, Real.enorm_of_nonneg (NNReal.coe_nonneg _)]
  simp only [modularDensity, ENNReal.ofReal_coe_nnreal, enorm_eq_nnnorm, h]

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [StarModule ℝ A] [α.StronglyContinuous] [α.PreservesStar] in
theorem lintegral_enorm_starRepresentative {f : G → A} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ g, ‖starRepresentative α f g‖ₑ ∂μ) = ∫⁻ g, ‖f g‖ₑ ∂μ := by
  simp_rw [enorm_starRepresentative]
  exact lintegral_modular_mul_comp_inv μ hf.enorm

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [StarModule ℝ A] [α.PreservesStar] in
theorem integrable_starRepresentative {f : G → A} (hf : Integrable f μ) :
    Integrable (starRepresentative α f) μ :=
  ⟨aestronglyMeasurable_starRepresentative α μ hf.1, by
    change (∫⁻ g, ‖starRepresentative α f g‖ₑ ∂μ) < ∞
    rw [lintegral_enorm_starRepresentative α μ hf.1]
    exact hf.2⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℝ A] [α.StronglyContinuous] [α.PreservesStar] in
private theorem action_real_smul (g : G) (s : ℝ) (a : A) : α g (s • a) = s • α g a :=
  LinearMapClass.map_smul_of_tower (α.toContinuousLinearMap g) s a

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [CStarRing A] [α.StronglyContinuous] in
theorem starRepresentative_involutive (f : G → A) (g : G) :
    starRepresentative α (starRepresentative α f) g = f g := by
  have hd : (modularCharacter g : ℝ) * (modularCharacter g⁻¹ : ℝ) = 1 := by
    rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one]
  simp only [starRepresentative, inv_inv, star_smul, star_trivial, ← IsometricAction.PreservesStar.map_star,
    star_star, action_real_smul, ← α.mul_apply, mul_inv_cancel, α.one_apply, smul_smul, hd, one_smul]

private def starLinear : A →L[ℝ] A where
  toFun := star
  map_add' := star_add
  map_smul' r a := by simp
  cont := continuous_star

theorem starRepresentative_twistedConvolution {f k : G → A}
    (hf : Integrable f μ) (hk : Integrable k μ) :
    starRepresentative α (twistedConvolution α μ f k) =ᵐ[μ]
      twistedConvolution α μ (starRepresentative α k) (starRepresentative α f) := by
  have h := (quasiMeasurePreserving_inv_haar μ).ae
    (integrable_convolutionKernel α μ hf hk).prod_left_ae
  filter_upwards [h] with g hg
  let L : A →L[ℝ] A :=
    (modularCharacter g : ℝ) • ((α.toContinuousLinearMap g).restrictScalars ℝ).comp starLinear
  change L (∫ t, convolutionKernel α f k (t,g⁻¹) ∂μ) = _
  rw [← L.integral_comp_comm hg]
  change (∫ t, L (convolutionKernel α f k (t,g⁻¹)) ∂μ) =
    ∫ t, convolutionKernel α (starRepresentative α k) (starRepresentative α f) (t,g) ∂μ
  rw [← integral_mul_left_eq_self
    (fun t => convolutionKernel α (starRepresentative α k) (starRepresentative α f) (t,g)) g]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change (modularCharacter g : ℝ) • α g (star (f t * α t (k (t⁻¹ * g⁻¹)))) =
    starRepresentative α k (g * t) * α (g * t) (starRepresentative α f ((g * t)⁻¹ * g))
  have ht : (g * t)⁻¹ * g = t⁻¹ := by simp [mul_inv_rev, mul_assoc]
  have hd : (modularCharacter (g * t) : ℝ) * (modularCharacter t⁻¹ : ℝ) = modularCharacter g := by
    rw [← NNReal.coe_mul, ← map_mul, mul_inv_cancel_right]
  rw [ht, starRepresentative, starRepresentative, mul_inv_rev, inv_inv,
    action_real_smul, ← α.mul_apply, mul_inv_cancel_right,
    smul_mul_assoc, mul_smul_comm, smul_smul, hd, star_mul, map_mul,
    ← IsometricAction.PreservesStar.map_star, ← α.mul_apply]

namespace HaarCrossedProduct

instance : Star (HaarCrossedProduct α μ) where
  star a := ofIntegrable (starRepresentative α a) (integrable_starRepresentative α μ a.integrable)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    [StarModule ℝ A] [α.PreservesStar] in
theorem coe_star (a : HaarCrossedProduct α μ) :
    (star a : HaarCrossedProduct α μ) =ᵐ[μ] starRepresentative α a :=
  coe_ofIntegrable _ _

omit [StarModule ℝ A] [α.PreservesStar] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem norm_star (a : HaarCrossedProduct α μ) : ‖star a‖ = ‖a‖ := by
  rw [norm_eq, norm_eq a]
  have he : (fun g => ‖(star a : HaarCrossedProduct α μ) g‖) =ᵐ[μ]
      fun g => ‖starRepresentative α a g‖ :=
    (coe_star α μ a).mono fun _ h => congrArg norm h
  rw [integral_congr_ae he, integral_norm_eq_lintegral_enorm
    (aestronglyMeasurable_starRepresentative α μ a.integrable.1),
    lintegral_enorm_starRepresentative α μ a.integrable.1, integral_norm_eq_lintegral_enorm a.integrable.1]

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem star_star (a : HaarCrossedProduct α μ) : star (star a) = a := by
  apply ext
  exact (coe_star α μ _).trans ((starRepresentative_congr α μ (coe_star α μ a)).trans
    (ae_of_all _ (starRepresentative_involutive α a)))

omit [StarModule ℝ A] [α.PreservesStar] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem star_add (a b : HaarCrossedProduct α μ) : star (a + b) = star a + star b := by
  apply ext
  calc
    (star (a + b) : HaarCrossedProduct α μ) =ᵐ[μ] starRepresentative α ((a : G → A) + b) :=
      (coe_star α μ _).trans (starRepresentative_congr α μ (coe_add a b))
    _ =ᵐ[μ] starRepresentative α a + starRepresentative α b :=
      ae_of_all _ fun g => by simp [starRepresentative, map_add, smul_add]
    _ =ᵐ[μ] (star a + star b : HaarCrossedProduct α μ) :=
      ((coe_add (star a) (star b)).trans ((coe_star α μ a).add (coe_star α μ b))).symm

theorem star_mul (a b : HaarCrossedProduct α μ) : star (a * b) = star b * star a := by
  apply ext
  calc
    (star (a * b) : HaarCrossedProduct α μ) =ᵐ[μ]
        starRepresentative α (twistedConvolution α μ a b) :=
      (coe_star α μ _).trans (starRepresentative_congr α μ (coe_mul a b))
    _ =ᵐ[μ] twistedConvolution α μ (starRepresentative α b) (starRepresentative α a) :=
      starRepresentative_twistedConvolution α μ a.integrable b.integrable
    _ =ᵐ[μ] (star b * star a : HaarCrossedProduct α μ) :=
      ((coe_mul (star b) (star a)).trans
        (twistedConvolution_congr α μ (coe_star α μ b) (coe_star α μ a))).symm

instance : StarRing (HaarCrossedProduct α μ) where
  star := star
  star_involutive := star_star α μ
  star_add := star_add α μ
  star_mul := star_mul α μ

instance : NormedStarGroup (HaarCrossedProduct α μ) where
  norm_star_le a := (norm_star α μ a).le

end HaarCrossedProduct

end Bost.LocallyCompact
