module

public import Bost.Analytic.CrossedUnitization
public import Bost.LocallyCompact.HaarTimeSimplex
public import Bost.LocallyCompact.HaarUnitizedWords

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped ENNReal Classical

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
  {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

scoped instance unitizationRealNormedSpace : NormedSpace ℝ (BanachUnitization 𝕜 A) where
  norm_smul_le r a := by
    simp only [unitization_norm_def,ofLp_smul,Unitization.fst_smul,Unitization.snd_smul,norm_smul]
    rw [mul_add]

scoped instance unitizationRealScalarTower : IsScalarTower ℝ 𝕜 (BanachUnitization 𝕜 A) where
  smul_assoc r c a := by
    apply ofLp_injective 1
    exact Unitization.ext (smul_assoc r c (ofLp a).fst) (smul_assoc r c (ofLp a).snd)

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] in
theorem isometry_includeIdeal : Isometry (includeIdeal 𝕜 (I := A)) :=
  AddMonoidHomClass.isometry_of_norm (includeIdeal 𝕜) (includeIdeal_norm 𝕜)

instance unitizationAction_stronglyContinuous :
    (unitizationAction α).StronglyContinuous where
  continuous_orbit p := by
    have hf (g : G) : unitizationAction α g p =
        scalarSection 𝕜 (scalarQuotient 𝕜 p)+includeIdeal 𝕜 (α g ((ofLp p).snd)) := by
      apply ofLp_injective 1
      refine Unitization.ext ?_ ?_
      · change (ofLp p).fst = (ofLp p).fst+0
        rw [add_zero]
      · change α g (ofLp p).snd = 0+α g (ofLp p).snd
        rw [zero_add]
    simp_rw [hf]
    exact continuous_const.add (isometry_includeIdeal.continuous.comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := α) _))

def taggedCoefficient (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :
    HaarLabel G → BanachUnitization 𝕜 A :=
  Sum.elim (fun _ => scalarSection 𝕜 (scalarQuotient 𝕜 p)) (fun g => includeIdeal 𝕜 ((ofLp p).snd g))

@[simp] theorem taggedCoefficient_star (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :
    taggedCoefficient α p HaarLabel.star = scalarSection 𝕜 (scalarQuotient 𝕜 p) := rfl

@[simp] theorem taggedCoefficient_ofGroup (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) (g : G) :
    taggedCoefficient α p (HaarLabel.ofGroup g) = includeIdeal 𝕜 ((ofLp p).snd g) := rfl

theorem stronglyMeasurable_taggedCoefficient (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) :
    StronglyMeasurable (taggedCoefficient α p) := by
  let s : BanachUnitization 𝕜 A := scalarSection 𝕜 (scalarQuotient 𝕜 p)
  let f := fun g : G => includeIdeal 𝕜 ((ofLp p).snd g)
  have hf : StronglyMeasurable f :=
    isometry_includeIdeal.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable ((ofLp p).snd))
  let : MeasurableSpace (BanachUnitization 𝕜 A) := borel _
  let : BorelSpace (BanachUnitization 𝕜 A) := ⟨rfl⟩
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨measurable_const.sumElim hf.measurable,?_⟩
  have hsub : range (taggedCoefficient α p) ⊆ {s} ∪ range f := by
    rintro _ ⟨g,rfl⟩
    cases g with
    | inl c => exact Or.inl rfl
    | inr g => exact Or.inr ⟨g,rfl⟩
  exact ((finite_singleton s).isSeparable.union hf.isSeparable_range).mono hsub

theorem taggedCoefficient_moment (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ))
    {ell : G → ℝ} (hell : Measurable ell) (hell₀ : ell 1 = 0) (a : ℝ)
    (hp : Integrable (fun g => Real.exp (a*ell g)*‖(ofLp p).snd g‖) μ) :
    let f := fun g => Real.exp (a*ell (HaarLabel.groupValue g))*‖taggedCoefficient α p g‖
    Integrable f (HaarLabel.measure μ) ∧
      (∫ g, f g ∂HaarLabel.measure μ) =
        ‖scalarQuotient 𝕜 p‖+(∫ g, Real.exp (a*ell g)*‖(ofLp p).snd g‖ ∂μ) := by
  dsimp only
  let f := fun g => Real.exp (a*ell (HaarLabel.groupValue g))*‖taggedCoefficient α p g‖
  have hf : StronglyMeasurable f :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul (hell.comp HaarLabel.measurable_groupValue))).stronglyMeasurable).mul
      (stronglyMeasurable_taggedCoefficient α p).norm
  have hi : Integrable f (HaarLabel.measure μ) := by
    apply integrable_add_measure.mpr
    refine ⟨integrable_dirac' hf (enorm_lt_top),?_⟩
    exact HaarLabel.measurableEmbedding_ofGroup.integrable_map_iff.mpr (by
      simpa only [f,Function.comp_def,taggedCoefficient_ofGroup,HaarLabel.groupValue_ofGroup,includeIdeal_norm] using hp)
  refine ⟨hi,(HaarLabel.integral_split hi hf).trans ?_⟩
  simp only [f,HaarLabel.groupValue_star,hell₀,mul_zero,Real.exp_zero,one_mul,taggedCoefficient_star,
    scalarSection_norm,HaarLabel.groupValue_ofGroup,taggedCoefficient_ofGroup,includeIdeal_norm]

theorem taggedWord_scalar (p : BanachUnitization 𝕜 (HaarCrossedProduct α μ)) (u : List (HaarLabel G)) :
    scalarQuotient 𝕜 (coefficient (unitizationAction α) (taggedCoefficient α p) u) =
      (u.map (fun g => if g = HaarLabel.star then scalarQuotient 𝕜 p else 0)).prod := by
  classical
  induction u with
  | nil => simp [coefficient]
  | cons h u ih =>
    rw [coefficient,map_mul,unitizationAction_quotient,ih,List.map_cons,List.prod_cons]
    cases h with
    | inl h =>
      cases h
      change scalarQuotient 𝕜 (taggedCoefficient α p HaarLabel.star)*_ =
        (if (HaarLabel.star : HaarLabel G) = HaarLabel.star then scalarQuotient 𝕜 p else 0)*_
      rw [taggedCoefficient_star, ite_eq_left rfl]
      rfl
    | inr g =>
      change scalarQuotient 𝕜 (taggedCoefficient α p (HaarLabel.ofGroup g))*_ =
        (if HaarLabel.ofGroup g = HaarLabel.star then scalarQuotient 𝕜 p else 0)*_
      rw [taggedCoefficient_ofGroup,scalarQuotient_includeIdeal,ite_eq_right (by simp [HaarLabel.ofGroup,HaarLabel.star])]

end Bost.LocallyCompact.HaarWords
