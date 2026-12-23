module

public import Bost.Almost.InducedAverageOperator
public import Bost.Almost.InducedKernelIntegral
public import Bost.Almost.InducedRepresentation
public import Bost.Almost.InducedCompact
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (K : Subgroup G) [MeasurableSpace K] [BorelSpace K]
    {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ K A} {β : IsometricAction ℂ K B} [α.PreservesStar] [β.PreservesStar]
    (c : ContinuousKasparovCycle α β)
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G))

set_option backward.isDefEq.respectTransparency false

local instance : CompleteSpace c.E.hilbert.compactOperators := c.E.hilbert.isClosed_compactOperators.completeSpace_coe

def localizedFibreDefect (k : K) (a : A) : c.E.hilbert.compactOperators :=
  ⟨(c.E.translateMap k c.operator.val-c.operator.val)*c.representation a,c.compact_equivariance k a⟩

omit [α.PreservesStar] in
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace ↥K] [BorelSpace ↥K] [β.PreservesStar] in
theorem localizedFibreDefect_bound (k : K) (a : A) :
    ‖localizedFibreDefect K c k a‖ ≤ 2*‖c.operator.val‖*‖a‖ := by
  let : c.E.StronglyContinuous := c.continuous_module
  have ht : ‖c.E.translateMap k c.operator.val‖ ≤ ‖c.operator.val‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (inducedConjugate_norm K c.E c.operator.val k)
  change ‖(c.E.translateMap k c.operator.val-c.operator.val)*c.representation a‖ ≤ _
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (by linarith))
    (c.representation_bound a) (norm_nonneg _) (by positivity))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace ↥K] [BorelSpace ↥K] [α.PreservesStar] [β.PreservesStar] in
theorem localizedFibreDefect_linear (k : K) (a b : A) :
    localizedFibreDefect K c k a-localizedFibreDefect K c k b = localizedFibreDefect K c k (a-b) := by
  apply Subtype.ext
  change (c.E.translateMap k c.operator.val-c.operator.val)*c.representation a-
    (c.E.translateMap k c.operator.val-c.operator.val)*c.representation b =
    (c.E.translateMap k c.operator.val-c.operator.val)*c.representation (a-b)
  rw [map_sub,mul_sub]

omit [α.PreservesStar] in
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace ↥K] [BorelSpace ↥K] [β.PreservesStar] in
theorem localizedFibreDefect_continuous :
    Continuous fun z : K × A => localizedFibreDefect K c z.1 z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff']
  intro ε hε
  let M := 2*‖c.operator.val‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h₁ : ∀ᶠ w : K × A in 𝓝 z, dist w.2 z.2 < ε/(2*(M+1)) :=
    Metric.continuousAt_iff'.mp continuous_snd.continuousAt _ (by positivity)
  have hcont : Continuous fun k : K => localizedFibreDefect K c k z.2 :=
    (c.continuous_equivariance_defect z.2).subtype_mk _
  have h₂ : ∀ᶠ w : K × A in 𝓝 z, dist (localizedFibreDefect K c w.1 z.2) (localizedFibreDefect K c z.1 z.2) < ε/2 :=
    Metric.continuousAt_iff'.mp (hcont.comp continuous_fst).continuousAt _ (half_pos hε)
  filter_upwards [h₁,h₂] with w hw hw'
  refine (dist_triangle _ (localizedFibreDefect K c w.1 z.2) _).trans_lt ?_
  rw [dist_eq_norm,localizedFibreDefect_linear]
  rw [dist_eq_norm] at hw
  have h := localizedFibreDefect_bound K c w.1 (w.2-z.2)
  have hlt : M*‖w.2-z.2‖ < ε/2 := by
    calc
      _ ≤ (M+1)*‖w.2-z.2‖ := by gcongr; linarith
      _ < (M+1)*(ε/(2*(M+1))) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = ε/2 := by field_simp
  exact (add_lt_add (h.trans_lt hlt) hw').trans_eq (by ring)

variable (P : InducedCutoffPartition K μ hK)

def averagedFibreDefect (g : G) (a : A) : c.E.hilbert.compactOperators :=
  inducedKernelIntegral K μ hK (localizedFibreDefect K c) P g a

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibreDefect_continuous :
    Continuous fun z : G × A => averagedFibreDefect K c μ hK P z.1 z.2 :=
  inducedKernelIntegral_continuous K μ hK (localizedFibreDefect K c) (localizedFibreDefect_continuous K c)
    (2*‖c.operator.val‖) (by positivity) (localizedFibreDefect_bound K c) P

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibreDefect_bound (g : G) (a : A) :
    ‖averagedFibreDefect K c μ hK P g a‖ ≤ 2*‖c.operator.val‖*‖a‖ :=
  inducedKernelIntegral_bound K μ hK (localizedFibreDefect K c) (localizedFibreDefect_continuous K c)
    (2*‖c.operator.val‖) (localizedFibreDefect_bound K c) P g a

omit [α.PreservesStar] [β.PreservesStar] in
theorem averagedFibreDefect_eq [c.E.StronglyContinuous] (g : G) (a : A) :
    (averagedFibreDefect K c μ hK P g a).val =
      (inducedAverageCLM K c.E μ hK P c.operator.val g-c.operator.val)*c.representation a := by
  apply ContinuousLinearMap.ext
  intro x
  let J : c.E.hilbert.compactOperators →L[ℝ] c.E.hilbert.V := LinearMap.mkContinuous
    { toFun := fun z => z.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ‖x‖ (fun z => (z.val.le_opNorm x).trans_eq (mul_comm _ _))
  let f : K → c.E.hilbert.compactOperators := fun k => P.kernel g k • localizedFibreDefect K c k a
  have hf : Integrable f μ := inducedKernelIntegral_integrable K μ hK
    (localizedFibreDefect K c) (localizedFibreDefect_continuous K c) P g a
  have hI : (∫ k : K, J (f k) ∂μ) = J (∫ k : K, f k ∂μ) :=
    @ContinuousLinearMap.integral_comp_comm K c.E.hilbert.compactOperators c.E.hilbert.V _ μ ℝ _ _ _ _ _ _ _ _ _ J f hf
  change (averagedFibreDefect K c μ hK P g a).val x =
    inducedAverageValue K c.E μ hK P c.operator.val g (c.representation a x)-c.operator.val (c.representation a x)
  have hEq : (averagedFibreDefect K c μ hK P g a).val x =
      ∫ k : K, P.kernel g k • (c.E.translateMap k c.operator.val (c.representation a x)-c.operator.val (c.representation a x)) ∂μ := by
    refine hI.symm.trans ?_
    apply integral_congr_ae
    exact ae_of_all μ fun k => rfl
  rw [hEq]
  simp_rw [smul_sub]
  rw [integral_sub (inducedAverage_integrable K c.E μ hK P c.operator.val g (c.representation a x))
    ((P.integrable_kernel g).smul_const _),integral_smul_const,P.integral_kernel,one_smul]
  rfl

end Bost.Lafforgue.Dirac
