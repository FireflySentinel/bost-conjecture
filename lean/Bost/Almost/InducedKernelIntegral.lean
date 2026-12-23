module

public import Bost.Almost.InducedCutoff

@[expose] public section

noncomputable section
open scoped Pointwise
open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G)
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G))
  {A X : Type*} [NormedAddCommGroup A] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (T : K → A → X) (hT : Continuous fun z : K × A => T z.1 z.2) (C : ℝ) (hC : 0 ≤ C)
  (hB : ∀ k a, ‖T k a‖ ≤ C*‖a‖)


omit [CompleteSpace X] in
include hK hT in
omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem inducedKernelLocal_integrable (ψ : C(G,ℝ)) (hψ : HasCompactSupport ψ) (g : G) (a : A) :
    Integrable (fun k : K => ψ (g*k) • T k a) μ := by
  have h₁ : Continuous fun k : K => ψ (g*k) := ψ.continuous.comp (continuous_const.mul continuous_subtype_val)
  have h₂ : Continuous fun k : K => T k a := hT.comp (continuous_id.prodMk continuous_const)
  exact (h₁.smul h₂).integrable_of_hasCompactSupport (inducedCutoff_support K hK ψ hψ g).smul_right

def inducedKernelLocal (ψ : C(G,ℝ)) (g : G) (a : A) : X := ∫ k : K, ψ (g*k) • T k a ∂μ

include hK hT hC hB in
omit [CompleteSpace X] in
theorem inducedKernelLocal_continuous (ψ : C(G,ℝ)) (hψ : HasCompactSupport ψ) :
    Continuous fun z : G × A => inducedKernelLocal K μ T ψ z.1 z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨D,hD,hzD⟩ := exists_compact_mem_nhds z.1
  let S : Set K := Subtype.val ⁻¹' (D⁻¹ * tsupport ψ)
  have hS : IsCompact S := (IsClosedEmbedding.subtypeVal (p := fun g : G => g ∈ K) hK).isCompact_preimage (hD.inv.mul hψ)
  obtain ⟨B,hBh⟩ := hψ.exists_bound_of_continuous ψ.continuous
  let M := max 0 B*C*(‖z.2‖+1)
  apply continuousAt_of_dominated (bound := S.indicator fun _ => M)
  · exact Eventually.of_forall fun w => (inducedKernelLocal_integrable K μ hK T hT ψ hψ w.1 w.2).1
  · have h₁ := continuous_fst.continuousAt.preimage_mem_nhds hzD
    have h₂ : ∀ᶠ w : G × A in 𝓝 z, ‖w.2‖ < ‖z.2‖+1 :=
      continuous_snd.norm.continuousAt (Iio_mem_nhds (lt_add_one _))
    filter_upwards [h₁,h₂] with w hw hv
    apply ae_of_all
    intro k
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk,norm_smul]
      exact (mul_le_mul ((hBh _).trans (le_max_right _ _))
        ((hB k w.2).trans (mul_le_mul_of_nonneg_left hv.le hC)) (norm_nonneg _) (le_max_left _ _)).trans_eq (by dsimp [M]; ring)
    · rw [indicator_of_notMem hk]
      have hnot : w.1*(k:G) ∉ tsupport ψ := fun h => hk
        ⟨w.1⁻¹,Set.mem_inv.mpr (by simpa only [inv_inv] using (show w.1 ∈ D from hw)),w.1*k,h,inv_mul_cancel_left _ _⟩
      rw [image_eq_zero_of_notMem_tsupport hnot,zero_smul,norm_zero]
  · exact (integrableOn_const (C := M) (hS.measure_lt_top (μ := μ)).ne).integrable_indicator hS.isClosed.measurableSet
  · exact ae_of_all μ fun k =>
      ((ψ.continuous.comp (continuous_fst.mul continuous_const)).smul
        (hT.comp (continuous_const.prodMk continuous_snd))).continuousAt

variable (P : InducedCutoffPartition K μ hK)

def inducedKernelIntegral (g : G) (a : A) : X := ∫ k : K, P.kernel g k • T k a ∂μ

include hT in
omit [CompleteSpace X] in
theorem inducedKernelIntegral_integrable (g : G) (a : A) :
    Integrable (fun k : K => P.kernel g k • T k a) μ := by
  simp_rw [P.kernel_finite_sum,Finset.sum_smul,mul_smul,div_eq_mul_inv]
  apply integrable_finsetSum
  intro i hi
  have hi' := (inducedKernelLocal_integrable K μ hK T hT (P.bump i) (P.compact i) g a).smul (P.mass i (QuotientGroup.mk g))⁻¹ |>.smul (P.partition i (QuotientGroup.mk g))
  apply hi'.congr
  exact ae_of_all μ fun k => by
    change P.partition i (QuotientGroup.mk g) • ((P.mass i (QuotientGroup.mk g))⁻¹ • P.bump i (g*k) • T k a) =
      P.partition i (QuotientGroup.mk g) • ((P.bump i (g*k)) * (P.mass i (QuotientGroup.mk g))⁻¹) • T k a
    rw [mul_comm (P.bump i (g*k)),mul_smul]

include hT hB in
omit [CompleteSpace X] in
theorem inducedKernelIntegral_bound (g : G) (a : A) : ‖inducedKernelIntegral K μ hK T P g a‖ ≤ C*‖a‖ := by
  unfold inducedKernelIntegral
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ k : K, P.kernel g k * (C*‖a‖) ∂μ := integral_mono_ae
      (inducedKernelIntegral_integrable K μ hK T hT P g a).norm ((P.integrable_kernel g).mul_const _) (ae_of_all μ fun k => by
        change ‖P.kernel g k • T k a‖ ≤ P.kernel g k * (C*‖a‖)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (P.kernel_nonneg g k)]
        exact mul_le_mul_of_nonneg_left (hB k a) (P.kernel_nonneg g k))
    _ = _ := by rw [integral_mul_const,P.integral_kernel,one_mul]

include hT in
omit [CompleteSpace X] in
theorem inducedKernelIntegral_local_sum (g : G) (a : A) :
    inducedKernelIntegral K μ hK T P g a = ∑ᶠ i : G ⧸ K, P.partition i (QuotientGroup.mk g) •
      ((P.mass i (QuotientGroup.mk g))⁻¹ • inducedKernelLocal K μ T (P.bump i) g a) := by
  unfold inducedKernelIntegral
  simp_rw [P.kernel_finite_sum,Finset.sum_smul,mul_smul,div_eq_mul_inv]
  rw [integral_finsetSum]
  · rw [← P.partition.sum_finsupport_smul_eq_finsum (φ := fun i q => (P.mass i q)⁻¹ • inducedKernelLocal K μ T (P.bump i) g a)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul]
    congr 1
    unfold inducedKernelLocal
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all μ fun k => by
      change ((P.bump i (g*k)) * (P.mass i (QuotientGroup.mk g))⁻¹) • T k a =
        (P.mass i (QuotientGroup.mk g))⁻¹ • P.bump i (g*k) • T k a
      rw [mul_comm,mul_smul]
  · intro i hi
    have hi' := (inducedKernelLocal_integrable K μ hK T hT (P.bump i) (P.compact i) g a).smul (P.mass i (QuotientGroup.mk g))⁻¹ |>.smul (P.partition i (QuotientGroup.mk g))
    apply hi'.congr
    exact ae_of_all μ fun k => by
      change P.partition i (QuotientGroup.mk g) • ((P.mass i (QuotientGroup.mk g))⁻¹ • P.bump i (g*k) • T k a) =
        P.partition i (QuotientGroup.mk g) • ((P.bump i (g*k)) * (P.mass i (QuotientGroup.mk g))⁻¹) • T k a
      rw [mul_comm (P.bump i (g*k)),mul_smul]

include hT hC hB in
omit [CompleteSpace X] in
theorem inducedKernelIntegral_continuous : Continuous fun z : G × A => inducedKernelIntegral K μ hK T P z.1 z.2 := by
  let ρ : PartitionOfUnity (G ⧸ K) (G × A) univ :=
    { toFun := fun i => (P.partition i).comp ⟨fun z => QuotientGroup.mk z.1,QuotientGroup.continuous_mk.comp continuous_fst⟩
      locallyFinite' := P.partition.locallyFinite.preimage_continuous (QuotientGroup.continuous_mk.comp continuous_fst)
      nonneg' := fun i z => P.partition.nonneg i (QuotientGroup.mk z.1)
      sum_eq_one' := fun z _ => P.partition.sum_eq_one (mem_univ (QuotientGroup.mk z.1))
      sum_le_one' := fun z => P.partition.sum_le_one (QuotientGroup.mk z.1) }
  have h := ρ.continuous_finsum_smul (g := fun i z =>
    (P.mass i (QuotientGroup.mk z.1))⁻¹ • inducedKernelLocal K μ T (P.bump i) z.1 z.2) ?_
  · exact h.congr fun z => (inducedKernelIntegral_local_sum K μ hK T hT P z.1 z.2).symm
  · intro i z hz
    have hq : QuotientGroup.mk z.1 ∈ tsupport (P.partition i) := by
      have hc : tsupport (ρ i) ⊆ (fun z : G × A => QuotientGroup.mk z.1) ⁻¹' tsupport (P.partition i) := by
        apply closure_minimal _ (isClosed_closure.preimage (QuotientGroup.continuous_mk.comp continuous_fst))
        intro w hw
        exact subset_tsupport (P.partition i) hw
      exact hc hz
    have hm : 0 < P.mass i (QuotientGroup.mk z.1) := P.subordinate i hq
    have hmc : Continuous fun z : G × A => P.mass i (QuotientGroup.mk z.1) :=
      (inducedQuotientMass K μ hK (P.bump i) (P.compact i)).continuous.comp (QuotientGroup.continuous_mk.comp continuous_fst)
    exact (hmc.continuousAt.inv₀ hm.ne').smul
      (inducedKernelLocal_continuous K μ hK T hT C hC hB (P.bump i) (P.compact i)).continuousAt

end Bost.Lafforgue.Dirac
