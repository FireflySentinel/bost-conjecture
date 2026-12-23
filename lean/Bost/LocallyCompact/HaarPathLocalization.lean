module

public import Bost.LocallyCompact.HaarContinuousPaths
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open scoped unitInterval
open Filter MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "SectionAction" => sectionAction (J := I) α
local notation "Path" => HaarCrossedProduct (SectionAction) μ
local notation "Fiber" => HaarCrossedProduct α μ

def cutoffCoefficient (φ : C(I, 𝕜)) : C(I, A) →L[𝕜] C(I, A) :=
  let l : C(I, A) →ₗ[𝕜] C(I, A) :=
    { toFun := (φ • ·)
      map_add' := fun a b => ContinuousMap.ext fun t => smul_add (φ t) (a t) (b t)
      map_smul' := fun r a => ContinuousMap.ext fun t => smul_comm (φ t) r (a t) }
  l.mkContinuous ‖φ‖ (fun a =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg a))).mpr (fun t => by
      change ‖φ t • a t‖ ≤ ‖φ‖*‖a‖
      rw [norm_smul]
      exact mul_le_mul (φ.norm_coe_le_norm t) (a.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _)))

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] in
@[simp] theorem cutoffCoefficient_apply (φ : C(I, 𝕜)) (a : C(I, A)) (t : I) :
    cutoffCoefficient φ a t=φ t • a t := rfl

def cutoffHaarPath (φ : C(I, 𝕜)) : Path →L[𝕜] Path :=
  (cutoffCoefficient φ).compLpL 1 μ

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem cutoffHaarPath_ae (φ : C(I, 𝕜)) (a : Path) :
    (cutoffHaarPath α μ φ a : G → C(I, A))=ᵐ[μ] fun g => cutoffCoefficient φ (a g) :=
  (cutoffCoefficient (A := A) φ).coeFn_compLpL (p := 1) (μ := μ) (show Lp (C(I, A)) 1 μ from a)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
@[simp] theorem evaluatePath_cutoff (φ : C(I, 𝕜)) (a : Path) (t : I) :
    evaluatePath α μ (cutoffHaarPath α μ φ a) t=φ t • evaluatePath α μ a t := by
  apply HaarCrossedProduct.ext
  filter_upwards [evaluatePathAt_ae α μ (cutoffHaarPath α μ φ a) t,
    cutoffHaarPath_ae α μ φ a, coe_smul (φ t) (evaluatePathAt α μ t a),
    evaluatePathAt_ae α μ a t] with g hEval hCutoff hSmul hA
  change evaluatePathAt α μ t (cutoffHaarPath α μ φ a) g=
    (φ t • evaluatePathAt α μ t a : Fiber) g
  rw [hEval, hCutoff, hSmul, Pi.smul_apply, hA]
  rfl

private theorem exists_pathCutoff (t : I) {r : ℝ} (hr : 0 < r) :
    ∃ φ : C(I, 𝕜), (∀ x ∈ Metric.closedBall t (r/2), φ x=1) ∧
      (∀ x, ‖φ x‖ ≤ 1) ∧ (∀ x ∉ Metric.ball t r, φ x=0) := by
  obtain ⟨f, hf, _, hsupport, hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (K := Metric.closedBall t (r/2)) (V := Metric.ball t r)
    Metric.isClosed_closedBall.isCompact Metric.isOpen_ball
    (Metric.closedBall_subset_ball (half_lt_self hr))
  let φ : C(I, 𝕜) := ⟨fun x => (f x : 𝕜), RCLike.continuous_ofReal.comp f.continuous⟩
  refine ⟨φ, fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · change (f x : 𝕜)=1
    rw [show f x=(1 : ℝ) from hf hx,RCLike.ofReal_one]
  · change ‖(f x : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal,abs_of_nonneg (hb x).1]
    exact (hb x).2
  · change (f x : 𝕜)=0
    have hz : f x=0 := by
      by_contra! hne
      exact hx (hsupport (subset_closure hne))
    rw [hz,RCLike.ofReal_zero]

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] in
private theorem cutoffCoefficient_norm_le (φ : C(I, 𝕜))
    (hφ : ∀ t, ‖φ t‖ ≤ 1) (a : C(I, A)) : ‖cutoffCoefficient φ a‖ ≤ ‖a‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg a)).mpr
  intro t
  rw [cutoffCoefficient_apply,norm_smul]
  exact (mul_le_mul_of_nonneg_right (hφ t) (norm_nonneg _)).trans
    ((one_mul _).trans_le (a.norm_coe_le_norm t))

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] in
private theorem tendsTo_cutoffCoefficient_zero (t : I) (a : C(I, A)) (ha : a t=0)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (φ : ℕ → C(I, 𝕜))
    (hφ : ∀ n s, ‖φ n s‖ ≤ 1) (hφ₀ : ∀ n s, s ∉ Metric.ball t (r n) → φ n s=0) :
    Tendsto (fun n => ‖cutoffCoefficient (φ n) a‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ,hδ,hnorm⟩ := Metric.continuousAt_iff.mp a.continuous.continuousAt (η/2) (half_pos hη)
  have hrδ : ∀ᶠ n in atTop, r n < δ := hr.eventually_lt tendsto_const_nhds hδ
  filter_upwards [hrδ] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hη).le).mpr fun s => ?_)
    (half_lt_self hη)
  rw [cutoffCoefficient_apply,norm_smul]
  by_cases hs : s ∈ Metric.ball t (r n)
  · have hsmall := hnorm ((Metric.mem_ball.mp hs).trans hn)
    rw [ha,dist_zero_right] at hsmall
    exact (mul_le_mul_of_nonneg_right (hφ n s) (norm_nonneg _)).trans
      ((one_mul _).trans_le hsmall.le)
  · rw [hφ₀ n s hs,norm_zero,zero_mul]
    exact (half_pos hη).le

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem exists_cutoffHaarPaths_norm_lt {J : Type*} [Finite J]
    (a : J → Path) (t : I) (ht : ∀ j, evaluatePath α μ (a j) t=0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (U : Set I) (φ : C(I, 𝕜)), IsOpen U ∧ t ∈ U ∧ (∀ s ∈ U, φ s=1) ∧
      ∀ j, ‖cutoffHaarPath α μ φ (a j)‖ < η := by
  let r (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  choose φ hφ₁ hφ hφ₀ using fun n => exists_pathCutoff (𝕜 := 𝕜) t (hr n)
  have hSmall (j : J) : ∀ᶠ n in atTop, ‖cutoffHaarPath α μ (φ n) (a j)‖ < η := by
    let b := a j
    have hae : ∀ᵐ g ∂μ, b g t=0 := by
      have h := evaluatePathAt_ae α μ b t
      have he : evaluatePathAt α μ t b=0 := ht j
      rw [he] at h
      exact h.symm.trans coe_zero
    let F (n : ℕ) (g : G) : ℝ := ‖cutoffCoefficient (φ n) (b g)‖
    have hF : Tendsto (fun n => ∫ g, F n g ∂μ) atTop (𝓝 (0 : ℝ)) := by
      have hl := tendsto_integral_of_dominated_convergence
        (μ := μ) (F := F) (f := fun _ => (0 : ℝ)) (fun g => ‖b g‖)
        (fun n => ((cutoffCoefficient (φ n)).continuous.comp_aestronglyMeasurable b.integrable.1).norm)
        b.integrable.norm
        (fun n => ae_of_all _ fun g => by
          change ‖‖cutoffCoefficient (φ n) (b g)‖‖ ≤ ‖b g‖
          rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
          exact cutoffCoefficient_norm_le (φ n) (hφ n) (b g))
        (hae.mono fun g hg =>
          tendsTo_cutoffCoefficient_zero t (b g) hg r tendsto_one_div_add_atTop_nhds_zero_nat φ hφ hφ₀)
      simpa only [integral_zero] using hl
    filter_upwards [hF.eventually_lt tendsto_const_nhds hη] with n hn
    change ‖cutoffHaarPath α μ (φ n) b‖ < η
    rw [norm_eq]
    exact (integral_congr_ae ((cutoffHaarPath_ae α μ (φ n) b).fun_comp norm)).trans_lt hn
  have hn := eventually_all.mpr hSmall
  obtain ⟨n, hn⟩ := hn.exists
  refine ⟨Metric.ball t (r n/2),φ n,Metric.isOpen_ball,Metric.mem_ball_self (half_pos (hr n)),
    fun s hs => hφ₁ n s (Metric.ball_subset_closedBall hs),hn⟩

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem exists_cutoffHaarPath_norm_lt (a : Path) (t : I) (ht : evaluatePath α μ a t=0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (U : Set I) (φ : C(I, 𝕜)), IsOpen U ∧ t ∈ U ∧ (∀ s ∈ U, φ s=1) ∧
      ‖cutoffHaarPath α μ φ a‖ < η := by
  obtain ⟨U,φ,hU,htU,hφ,h⟩ :=
    exists_cutoffHaarPaths_norm_lt α μ (fun _ : Unit => a) t (fun _ => ht) hη
  exact ⟨U,φ,hU,htU,hφ,h ()⟩

end Bost.LocallyCompact.HaarCrossedProduct
