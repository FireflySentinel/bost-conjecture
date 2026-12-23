module

public import Bost.LocallyCompact.HaarPathVectorTest

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Bost.Analytic WithLp

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

variable (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

omit [CompleteSpace V] [P.StronglyContinuous] in
private theorem taggedVectorTest_star (hP : P.representation (1 : A₁) = 1) (p : B) (x : V) :
    taggedVectorTest α P (fun _ => x) HaarLabel.star (taggedCoefficient α p HaarLabel.star) =
      scalarQuotient 𝕜 p • x := by
  rw [taggedVectorTest_apply,taggedCoefficient_star,HaarLabel.groupValue_star]
  rw [CovariantRepresentation.homogeneous,mul_apply_eq_comp]
  rw [show scalarSection 𝕜 (I := A) (scalarQuotient 𝕜 p) =
      (scalarQuotient 𝕜 p) • (1 : A₁) from Algebra.algebraMap_eq_smul_one _]
  change P.representation ((scalarQuotient 𝕜 p) • (1 : A₁)) (P.group 1 x) = _
  rw [map_smul,hP,map_one]
  rfl

omit [CompleteSpace V] [P.StronglyContinuous] in
private theorem taggedVectorTest_group (p : B) (x : V) (g : G) :
    taggedVectorTest α P (fun _ => x) (HaarLabel.ofGroup g) (taggedCoefficient α p (HaarLabel.ofGroup g)) =
      (restrictUnitizedCovariant α P).homogeneous g ((ofLp p).snd g) x := by
  rw [taggedVectorTest_apply,taggedCoefficient_ofGroup,HaarLabel.groupValue_ofGroup]
  rfl

omit [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
private theorem integrable_taggedVectorTest_constant (p : B) (x : V) :
    StronglyMeasurable (fun g => P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) x) ∧
      Integrable (fun g => P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) x)
        (HaarLabel.measure μ) := by
  let f : HaarLabel G → V := fun g => P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) x
  have hc : Continuous (fun z : HaarLabel G × A₁ => P.homogeneous (HaarLabel.groupValue z.1) z.2 x) :=
    (P.continuous_homogeneous_apply x).comp
      (((HaarLabel.continuous_groupValue (G := G)).comp continuous_fst).prodMk continuous_snd)
  have hf : StronglyMeasurable f := hc.comp_stronglyMeasurable
    (HaarLabel.stronglyMeasurable_id.prodMk (stronglyMeasurable_taggedCoefficient α p))
  refine ⟨hf,((integrable_taggedCoefficient α p).norm.mul_const ‖x‖).mono' hf.aestronglyMeasurable ?_⟩
  exact ae_of_all _ fun g => ((P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (P.homogeneous_bound _ _) (norm_nonneg _))

theorem integratedTagged_apply_integral (hP : P.representation (1 : A₁) = 1) (p : B) (x : V) :
    integratedTagged α P p x =
      ∫ g, taggedVectorTest α P (fun _ => x) g (taggedCoefficient α p g) ∂HaarLabel.measure μ := by
  let f : HaarLabel G → V := fun g => P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) x
  obtain ⟨hf,hi⟩ := integrable_taggedVectorTest_constant α P p x
  have hstar : f HaarLabel.star = (scalarQuotient 𝕜 p) • x := taggedVectorTest_star α P hP p x
  have hgroup (g : G) : f (HaarLabel.ofGroup g) =
      (restrictUnitizedCovariant α P).homogeneous g ((ofLp p).snd g) x := taggedVectorTest_group α P p x g
  change integratedTagged α P p x = ∫ g, f g ∂HaarLabel.measure μ
  calc
    integratedTagged α P p x = (scalarQuotient 𝕜 p) • x +
        (restrictUnitizedCovariant α P).integratedHaar μ (ofLp p).snd x := by
      rw [integratedTagged_eq,_root_.add_apply,_root_.smul_apply]
      rfl
    _ = (scalarQuotient 𝕜 p) • x +
        (∫ g, (restrictUnitizedCovariant α P).homogeneous g ((ofLp p).snd g) x ∂μ) :=
      congrArg (fun v : V => (scalarQuotient 𝕜 p) • x + v)
        (CovariantRepresentation.integratedHaar_apply (restrictUnitizedCovariant α P) μ (ofLp p).snd x)
    _ = f HaarLabel.star + ∫ g, f (HaarLabel.ofGroup g) ∂μ :=
      congrArg₂ (· + ·) hstar.symm (integral_congr_ae (ae_of_all _ fun g => (hgroup g).symm))
    _ = _ := (HaarLabel.integral_split hi hf).symm

end Bost.LocallyCompact.HaarWords
