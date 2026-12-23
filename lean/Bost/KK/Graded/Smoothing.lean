module

public import Bost.Analytic.GradedHomotopy
public import Bost.KK.Graded.LocalPerturbation
public import Bost.KK.Existence.Smoothing

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open scoped unitInterval

open Filter ContinuousLinearMap MeasureTheory MeasureTheory.Measure Bost.KK.Uniqueness
  Bost.Statement TopologicalSpace

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    {κA : CoefficientGrading α} {κB : CoefficientGrading β} (c : GradedKasparovCycle κA κB)

local notation "M" => c.E.hilbert
local notation "V" => HilbertModule.V (M)
local notation "K" => HilbertModule.compactOperators (M)
local notation "D" => HilbertModule.adjointable (M)
local notation "Γ" => c.moduleGrading.gradeConjHom

local instance gradedSmoothingModuleReal : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ _
local instance gradedSmoothingModuleTower : IsScalarTower ℝ ℂ V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance gradedSmoothingCoefReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ _
local instance gradedSmoothingCoefTower : IsScalarTower ℝ ℂ B :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

section Orbit

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [c.E.StronglyContinuous] (μ : Measure G)

theorem gradedAverage_right_compact [TopologicalSpace.SeparableSpace V] (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) (a : A) :
    (c.E.averageOperatorL1 μ c.operator.val w - c.operator.val) * c.representation a ∈ K := by
  let : NormedSpace ℂ ↥(K) :=
    { toModule := (K).module
      norm_smul_le := fun r x => by
        change ‖r • x.val‖ ≤ ‖r‖ * ‖x.val‖
        exact norm_smul_le r (x.val : V →L[ℂ] V) }
  let : NormedSpace ℝ ↥(K) := NormedSpace.restrictScalars ℝ ℂ _
  let F := c.operator.val
  let P := c.representation a
  let J (g : G) : K := ⟨(c.E.translateMap g F - F) * P, c.compact_equivariance g a⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : TopologicalSpace.SeparableSpace K := c.E.hilbert.compactMaps_separable
  let : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  have hJ : Measurable J := c.E.hilbert.measurable_compactOrbit J fun x =>
    (((c.E.continuous_translate_apply F (P x))).sub continuous_const).measurable
  have hb (g : G) : ‖J g‖ ≤ 2 * ‖F‖ * ‖P‖ := by
    change ‖(c.E.translateMap g F - F) * P‖ ≤ _
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _))
    rw [c.E.norm_translateMap_apply g F, two_mul]
  let W (g : G) := ((w g : ℂ)) • J g
  have hW : Integrable W μ := by
    have hm : AEStronglyMeasurable (fun g => ((w g : ℂ))) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
    refine ((L1.integrable_coeFn w).norm.mul_const (2 * ‖F‖ * ‖P‖)).mono'
      (hm.smul hJ.aestronglyMeasurable) (ae_of_all _ fun g => ?_)
    change ‖((w g : ℂ)) • (J g).val‖ ≤ ‖w g‖ * (2 * ‖F‖ * ‖P‖)
    rw [norm_smul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hb g) (norm_nonneg _)
  let : CompleteSpace K := c.E.hilbert.isClosed_compactOperators.completeSpace_coe
  let Q := ∫ g, W g ∂μ
  suffices he : (c.E.averageOperatorL1 μ F w - F) * P = Q.val by
    rw [he]
    exact Q.property
  apply ContinuousLinearMap.ext
  intro x
  let L : K →L[ℂ] V := (ContinuousLinearMap.apply ℂ V x).comp (K).subtypeL
  change c.E.averageOperatorL1 μ F w (P x) - F (P x) = L Q
  have hL : (∫ g, L (W g) ∂μ) = L Q :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (μ := μ) (φ := W) L hW
  rw [← hL]
  have hconst : (∫ g, w g • F (P x) ∂μ) = F (P x) := by rw [integral_smul_const, hw, one_smul]
  rw [← hconst, EquivariantHilbertModule.averageOperatorL1, EquivariantHilbertModule.averageOperator_apply,
    ← integral_sub (c.E.integrable_weighted_orbit μ F (L1.integrable_coeFn w) (P x))
      ((L1.integrable_coeFn w).smul_const (F (P x)))]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change w g • c.E.translateMap g F (P x) - w g • F (P x) =
      ((w g : ℂ)) • (c.E.translateMap g F (P x) - F (P x))
    rw [← smul_sub]
    exact RCLike.real_smul_eq_coe_smul _ _


theorem gradedAverage_odd (w : Lp ℝ 1 μ) (x : (M).V) :
    c.grading ((c.E.averageAdjointableL1 μ c.operator w).val x) =
      -(c.E.averageAdjointableL1 μ c.operator w).val (c.grading x) := by
  let F := c.operator.val
  let T := c.grading.toContinuousLinearMap
  have h (g : G) : T*(c.E.translateMap g F) = -(c.E.translateMap g F*T) := by
    apply ContinuousLinearMap.ext
    intro y
    change c.grading (c.E.act g (F (c.E.act g⁻¹ y))) = -(c.E.act g (F (c.E.act g⁻¹ (c.grading y))))
    rw [c.grading_equivariant,c.operator_odd,map_neg,c.grading_equivariant]
  let S := T.restrictScalars ℝ
  change S (∫ g, w g • c.E.translateMap g F x ∂μ) =
    -(∫ g, w g • c.E.translateMap g F (T x) ∂μ)
  rw [← S.integral_comp_comm (c.E.integrable_weighted_orbit μ F (L1.integrable_coeFn w) x), ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change S (w g • c.E.translateMap g F x) = -(w g • c.E.translateMap g F (T x))
    rw [S.map_smul, ← smul_neg]
    exact congrArg ((w g) • ·) (DFunLike.congr_fun (h g) x)


theorem gradedAverage_selfadjoint (hc : star c.operator = c.operator) (w : Lp ℝ 1 μ) :
    star (c.E.averageAdjointableL1 μ c.operator w) = c.E.averageAdjointableL1 μ c.operator w := by
  let H := c.E.averageAdjointableL1 μ c.operator w
  apply Subtype.ext
  have h := c.E.averageOperatorL1_isAdjoint μ c.operator w
  rw [hc] at h
  exact (c.E.hilbert.isAdjoint_star H).unique
    (show c.E.hilbert.IsAdjoint H.val H.val from h)

end Orbit


def gradedSymmetricOperator : D := (1/2:ℂ) • (c.operator+star c.operator)

theorem gradedSymmetricOperator_star : star c.gradedSymmetricOperator=c.gradedSymmetricOperator := by
  unfold gradedSymmetricOperator
  rw [star_smul,star_add,star_star,add_comm]
  norm_num

theorem gradedSymmetricOperator_eq (hc : star c.operator=c.operator) :
    c.gradedSymmetricOperator=c.operator := by
  unfold gradedSymmetricOperator
  rw [hc,←two_smul ℂ,smul_smul]
  norm_num

private theorem gradedSymmetricDifference_local (a : A) :
    ((c.gradedSymmetricOperator-c.operator)*c.correspondence.repAdj a).val∈K := by
  let F := c.operator
  have h : c.gradedSymmetricOperator-F=(-1/2:ℂ) • (F-star F) := by
    unfold F gradedSymmetricOperator
    module
  rw [h,smul_mul_assoc]
  exact (K).smul_mem _ (c.compact_adjoint a)

private theorem gradedSymmetricDifference_odd :
    (Γ) (c.gradedSymmetricOperator-c.operator)= -(c.gradedSymmetricOperator-c.operator) := by
  have hOp : (Γ) c.operator= -c.operator := c.gradeConj_operator
  have hStar : (Γ) (star c.operator)=-star c.operator := by
    rw [map_star,hOp,star_neg]
  unfold gradedSymmetricOperator
  rw [map_sub,map_smul,map_add,hOp,hStar,← neg_add,smul_neg,neg_sub,sub_neg_eq_add]
  abel

variable [IsTopologicalGroup G]

theorem gradedSymmetric_admissible :
    c.GradedAdmissibleOperator c.gradedSymmetricOperator ∧
      ∀ a, Continuous fun g : G =>
        (c.E.translateMap g c.gradedSymmetricOperator.val-c.gradedSymmetricOperator.val)*c.representation a := by
  let F := c.gradedSymmetricOperator
  let Δ := F-c.operator
  have hR := c.gradedSymmetricDifference_local
  have hStar : star Δ= -Δ := by
    change star (F-c.operator)= -(F-c.operator)
    rw [star_sub,c.gradedSymmetricOperator_star]
    unfold F gradedSymmetricOperator
    module
  have hL (a : A) : (c.correspondence.repAdj a*Δ).val∈K := by
    have h := c.gradedLocalPerturbation_leftOfStar hR a
    rw [hStar,mul_neg] at h
    change -((c.correspondence.repAdj a*Δ).val)∈K at h
    simpa only [neg_neg] using (K).neg_mem h
  have he : c.operator+Δ=F := by unfold Δ; abel
  have hA := c.gradedAdmissible_add_local Δ c.gradedSymmetricDifference_odd hL hR
  rw [he] at hA
  refine ⟨hA,fun a => ?_⟩
  have hC := c.gradedDefect_add_local Δ hR a
  rw [he] at hC
  exact hC

def gradedSymmetricCycle : GradedKasparovCycle κA κB :=
  c.gradedWithOperator c.gradedSymmetricOperator c.gradedSymmetric_admissible.1 c.gradedSymmetric_admissible.2

theorem gradedSymmetricCycle_isSelfAdjoint :
    star c.gradedSymmetricCycle.operator=c.gradedSymmetricCycle.operator :=
  c.gradedSymmetricOperator_star

theorem gradedSymmetricCycle_eq (hc : star c.operator=c.operator) : c.gradedSymmetricCycle=c :=
  c.gradedWithOperator_eq _ _ _ (c.gradedSymmetricOperator_eq hc)

section Evaluation

variable {P : GradedKasparovCycle κA (κB.sectionGrading (J:=I))}
    {z : GradedKasparovCycle κA κB} {t : I} (ev : GradedFiberEvaluation P t z)

omit [IsTopologicalGroup G] in
theorem gradedFiberEvaluation_star (x : P.E.hilbert.V) :
    ev.map ((star P.operator).val x)=(star z.operator).val (ev.map x) := by
  apply z.E.hilbert.eq_of_inner_eq
  intro w
  refine ev.dense.induction_on w (isClosed_eq (z.E.hilbert.continuous_inner_left _)
    (z.E.hilbert.continuous_inner_left _)) (fun y => ?_)
  rw [ev.inner,← (P.E.hilbert.isAdjoint_star P.operator) y x,← ev.inner,ev.operator,
    (z.E.hilbert.isAdjoint_star z.operator)]

def gradedSymmetricEvaluation : GradedFiberEvaluation P.gradedSymmetricCycle t z.gradedSymmetricCycle where
  map := ev.map
  dense := ev.dense
  right := ev.right
  inner := ev.inner
  action := ev.action
  grading := ev.grading
  representation := ev.representation
  operator x := by
    change P.E.hilbert.V at x
    change ev.map ((1/2:ℂ) • (P.operator.val x+(star P.operator).val x))=
      (1/2:ℂ) • (z.operator.val (ev.map x)+(star z.operator).val (ev.map x))
    rw [map_smul,map_add]
    exact congrArg ((1/2:ℂ) • ·) (congrArg₂ Add.add (ev.operator x) (gradedFiberEvaluation_star ev x))

end Evaluation

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

def gradedRegularOperator (w : Lp ℝ 1 μ) : D :=
  let : c.E.StronglyContinuous := c.continuous_module
  c.E.averageAdjointableL1 μ c.gradedSymmetricOperator w

theorem gradedRegularOperator_local_right [SeparableSpace V] (hc : star c.operator=c.operator)
    (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) (a : A) :
    ((c.gradedRegularOperator μ w-c.operator)*c.correspondence.repAdj a).val∈K := by
  let : c.E.StronglyContinuous := c.continuous_module
  unfold gradedRegularOperator
  rw [c.gradedSymmetricOperator_eq hc]
  exact c.gradedAverage_right_compact μ w hw a

theorem gradedRegularOperator_selfAdjoint (hc : star c.operator=c.operator) (w : Lp ℝ 1 μ) :
    star (c.gradedRegularOperator μ w)=c.gradedRegularOperator μ w := by
  let : c.E.StronglyContinuous := c.continuous_module
  unfold gradedRegularOperator
  rw [c.gradedSymmetricOperator_eq hc]
  exact c.gradedAverage_selfadjoint μ hc w

theorem gradedRegularOperator_local_left [SeparableSpace V] (hc : star c.operator=c.operator)
    (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) (a : A) :
    (c.correspondence.repAdj a*(c.gradedRegularOperator μ w-c.operator)).val∈K := by
  have h := c.gradedLocalPerturbation_leftOfStar (c.gradedRegularOperator_local_right μ hc w hw) a
  rwa [star_sub,c.gradedRegularOperator_selfAdjoint μ hc w,hc] at h

theorem exists_gradedRegularization [SeparableSpace V] (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ) = 1) :
    c.GradedAdmissibleOperator (c.gradedRegularOperator μ w) ∧
      (∀ a, Continuous fun g : G =>
        (c.E.translateMap g (c.gradedRegularOperator μ w).val-(c.gradedRegularOperator μ w).val)*
          c.representation a) ∧
        star (c.gradedRegularOperator μ w)=c.gradedRegularOperator μ w := by
  let z := c.gradedSymmetricCycle
  let : z.E.StronglyContinuous := z.continuous_module
  let : SeparableSpace z.E.hilbert.V := ‹SeparableSpace V›
  let T : z.E.hilbert.adjointable := c.gradedRegularOperator μ w
  let Δ := T-z.operator
  have hzS : star z.operator=z.operator := c.gradedSymmetricOperator_star
  have hTs : star T=T := z.gradedAverage_selfadjoint μ hzS w
  have hΔS : star Δ=Δ := by change star (T-z.operator)=_; rw [star_sub,hTs,hzS]
  have hR (a : A) : (Δ*z.correspondence.repAdj a).val∈z.E.hilbert.compactOperators :=
    z.gradedAverage_right_compact μ w hw a
  have hL (a : A) : (z.correspondence.repAdj a*Δ).val∈z.E.hilbert.compactOperators := by
    have h := z.gradedLocalPerturbation_leftOfStar hR a
    rwa [hΔS] at h
  have hOddT : z.moduleGrading.gradeConjHom T=-T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change z.grading (T.val (z.grading x))= -T.val x
    have h := z.gradedAverage_odd μ w (z.grading x)
    change z.grading (T.val (z.grading x))= -T.val (z.grading (z.grading x)) at h
    rwa [z.grading_square] at h
  have hOdd : z.moduleGrading.gradeConjHom Δ= -Δ := by
    change z.moduleGrading.gradeConjHom (T-z.operator)=_
    have hZ : z.moduleGrading.gradeConjHom z.operator= -z.operator := z.gradeConj_operator
    rw [map_sub,hOddT,hZ,neg_sub_neg,neg_sub]
  have he : z.operator+Δ=T := by unfold Δ; abel
  have hT := z.gradedAdmissible_add_local Δ hOdd hL hR
  rw [he] at hT
  refine ⟨hT,fun a => ?_,hTs⟩
  have hC := z.gradedDefect_add_local Δ hR a
  rw [he] at hC
  exact hC

variable [LocallyCompactSpace G] [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop]

theorem gradedRegularOperator_orbit (w : Lp ℝ 1 μ) :
    Continuous fun g : G => c.E.translate g (c.gradedRegularOperator μ w) := by
  let : c.E.StronglyContinuous := c.continuous_module
  exact c.E.continuous_translate_averageAdjointableL1 μ c.gradedSymmetricOperator w

end Bost.Analytic.GradedKasparovCycle
