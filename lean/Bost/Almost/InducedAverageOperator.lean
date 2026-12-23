module

public import Bost.Almost.InducedCutoff

@[expose] public section

noncomputable section
open scoped Pointwise BoundedContinuousFunction
open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open Bost.Analytic

namespace Bost.Lafforgue.Dirac


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] (K : Subgroup G) [MeasurableSpace K] [BorelSpace K]
  {B : Type*} [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B} [β.PreservesStar]
  (E : EquivariantHilbertModule β) [E.StronglyContinuous] (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G))

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace ↥K]
    [BorelSpace ↥K] [β.PreservesStar] in
theorem inducedConjugate_continuous (T : E.hilbert.V →L[ℂ] E.hilbert.V) :
    Continuous fun z : K × E.hilbert.V => E.translateMap z.1 T z.2 :=
  E.continuous_act.comp (continuous_fst.prodMk (T.continuous.comp
    (E.continuous_act.comp (continuous_fst.inv.prodMk continuous_snd))))

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace ↥K] [BorelSpace ↥K] [β.PreservesStar]
    [E.StronglyContinuous] in
theorem inducedConjugate_norm (T : E.hilbert.V →L[ℂ] E.hilbert.V) (k : K) (x : E.hilbert.V) :
    ‖E.translateMap k T x‖ ≤ ‖T‖ * ‖x‖ := by
  rw [E.translateMap_apply,LinearIsometryEquiv.norm_map]
  exact (T.le_opNorm _).trans_eq (congrArg (‖T‖*·) ((E.act k⁻¹).norm_map x))

omit [β.PreservesStar] in
include hK in
omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem inducedAverageLocal_integrable (ψ : C(G,ℝ)) (hψ : HasCompactSupport ψ)
    (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) (x : E.hilbert.V) :
    Integrable (fun k : K => ψ (g*k) • E.translateMap k T x) μ := by
  have h₁ : Continuous fun k : K => ψ (g*k) := ψ.continuous.comp (continuous_const.mul continuous_subtype_val)
  have h₂ : Continuous fun k : K => E.translateMap k T x := E.continuous_translate_apply T x
  have hsf : Continuous fun k : K => ψ (g*k) • E.translateMap k T x := h₁.smul h₂
  apply hsf.integrable_of_hasCompactSupport
  exact (inducedCutoff_support K hK ψ hψ g).smul_right

def inducedAverageLocal (ψ : C(G,ℝ)) (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) (x : E.hilbert.V) :
    E.hilbert.V := ∫ k : K, ψ (g*k) • E.translateMap k T x ∂μ

include hK in
omit [β.PreservesStar] in
theorem inducedAverageLocal_continuous (ψ : C(G,ℝ)) (hψ : HasCompactSupport ψ)
    (T : E.hilbert.V →L[ℂ] E.hilbert.V) :
    Continuous fun z : G × E.hilbert.V => inducedAverageLocal K E μ ψ T z.1 z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨D,hD,hzD⟩ := exists_compact_mem_nhds z.1
  let S : Set K := Subtype.val ⁻¹' (D⁻¹ * tsupport ψ)
  have hS : IsCompact S := (IsClosedEmbedding.subtypeVal (p := fun g : G => g ∈ K) hK).isCompact_preimage (hD.inv.mul hψ)
  obtain ⟨C,hC⟩ := hψ.exists_bound_of_continuous ψ.continuous
  let A := max 0 C * ‖T‖ * (‖z.2‖+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply continuousAt_of_dominated (bound := S.indicator fun _ => A)
  · exact Eventually.of_forall fun w => (inducedAverageLocal_integrable K E μ hK ψ hψ T w.1 w.2).1
  · have h₁ := continuous_fst.continuousAt.preimage_mem_nhds hzD
    have h₂ : ∀ᶠ w : G × E.hilbert.V in 𝓝 z, ‖w.2‖ < ‖z.2‖+1 :=
      continuous_snd.norm.continuousAt (Iio_mem_nhds (lt_add_one _))
    filter_upwards [h₁,h₂] with w hw hwt
    apply ae_of_all
    intro k
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk,norm_smul]
      exact (mul_le_mul (le_trans (hC _) (le_max_right _ _))
        ((inducedConjugate_norm K E T k w.2).trans (mul_le_mul_of_nonneg_left hwt.le (norm_nonneg _)))
        (norm_nonneg _) (le_max_left _ _)).trans_eq (by dsimp [A]; ring)
    · rw [indicator_of_notMem hk]
      have hnot : w.1*(k:G) ∉ tsupport ψ := fun h => hk
        ⟨w.1⁻¹,Set.mem_inv.mpr (by simpa only [inv_inv] using (show w.1 ∈ D from hw)),w.1*k,h,inv_mul_cancel_left _ _⟩
      rw [image_eq_zero_of_notMem_tsupport hnot,zero_smul,norm_zero]
  · exact (integrableOn_const (C := A) (hS.measure_lt_top (μ := μ)).ne).integrable_indicator hS.isClosed.measurableSet
  · exact ae_of_all μ fun k =>
      (((ψ.continuous.comp (continuous_fst.mul continuous_const)).smul
        ((inducedConjugate_continuous K E T).comp (continuous_const.prodMk continuous_snd)))).continuousAt

variable (P : InducedCutoffPartition K μ hK)

theorem inducedKernel_continuous_fibre (g : G) : Continuous (P.kernel g) := by
  rw [show P.kernel g = (fun k : K => ∑ i ∈ P.partition.finsupport (QuotientGroup.mk g), P.partition i (QuotientGroup.mk g) * (P.bump i (g*k)/P.mass i (QuotientGroup.mk g))) from funext (P.kernel_finite_sum g)]
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul (((P.bump i).continuous.comp (continuous_const.mul continuous_subtype_val)).div_const _)

omit [β.PreservesStar] in
theorem inducedAverage_integrable (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) (x : E.hilbert.V) :
    Integrable (fun k : K => P.kernel g k • E.translateMap k T x) μ := by
  simp_rw [P.kernel_finite_sum,Finset.sum_smul,mul_smul,div_eq_mul_inv]
  apply integrable_finsetSum
  intro i hi
  have hi' := (inducedAverageLocal_integrable K E μ hK (P.bump i) (P.compact i) T g x).smul (P.mass i (QuotientGroup.mk g))⁻¹ |>.smul (P.partition i (QuotientGroup.mk g))
  apply hi'.congr
  exact ae_of_all μ fun k => by
    change P.partition i (QuotientGroup.mk g) • ((P.mass i (QuotientGroup.mk g))⁻¹ • P.bump i (g*k) • E.translateMap k T x) =
      P.partition i (QuotientGroup.mk g) • ((P.bump i (g*k)) * (P.mass i (QuotientGroup.mk g))⁻¹) • E.translateMap k T x
    rw [mul_comm (P.bump i (g*k)),mul_smul]

def inducedAverageValue (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) (x : E.hilbert.V) : E.hilbert.V :=
  ∫ k : K, P.kernel g k • E.translateMap k T x ∂μ

omit [β.PreservesStar] in
theorem inducedAverageValue_norm (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) (x : E.hilbert.V) :
    ‖inducedAverageValue K E μ hK P T g x‖ ≤ ‖T‖*‖x‖ := by
  unfold inducedAverageValue
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ k : K, P.kernel g k * (‖T‖*‖x‖) ∂μ := integral_mono_ae
      (inducedAverage_integrable K E μ hK P T g x).norm ((P.integrable_kernel g).mul_const _) (ae_of_all μ fun k => by
        change ‖P.kernel g k • E.translateMap k T x‖ ≤ P.kernel g k * (‖T‖*‖x‖)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (P.kernel_nonneg g k)]
        exact mul_le_mul_of_nonneg_left (inducedConjugate_norm K E T k x) (P.kernel_nonneg g k))
    _ = _ := by rw [integral_mul_const,P.integral_kernel,one_mul]

def inducedAverageCLM (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) : E.hilbert.V →L[ℂ] E.hilbert.V :=
  LinearMap.mkContinuous
    { toFun := inducedAverageValue K E μ hK P T g
      map_add' x y := by
        unfold inducedAverageValue
        simp_rw [map_add,smul_add]
        exact integral_add (inducedAverage_integrable K E μ hK P T g x) (inducedAverage_integrable K E μ hK P T g y)
      map_smul' c x := by
        unfold inducedAverageValue
        simp_rw [map_smul,smul_comm (P.kernel g _) c]
        exact integral_smul c _ }
    ‖T‖ (inducedAverageValue_norm K E μ hK P T g)

omit [β.PreservesStar] in
@[simp] theorem inducedAverageCLM_apply (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) (x : E.hilbert.V) :
    inducedAverageCLM K E μ hK P T g x = inducedAverageValue K E μ hK P T g x := rfl

omit [β.PreservesStar] in
theorem inducedAverageCLM_zero (g : G) (x : E.hilbert.V) :
    inducedAverageCLM K E μ hK P 0 g x = 0 := by
  rw [inducedAverageCLM_apply]
  apply norm_le_zero_iff.mp
  simpa only [norm_zero,zero_mul] using inducedAverageValue_norm K E μ hK P 0 g x

omit [β.PreservesStar] in
theorem inducedAverageCLM_covariant (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) (k : K) (x : E.hilbert.V) :
    inducedAverageCLM K E μ hK P T (g*k) (E.act k⁻¹ x) = E.act k⁻¹ (inducedAverageCLM K E μ hK P T g x) := by
  simp only [inducedAverageCLM_apply,inducedAverageValue]
  let A := ((E.act k⁻¹).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  calc
    _ = ∫ l : K, P.kernel (g*k) (k⁻¹*l) • E.translateMap (k⁻¹*l) T (E.act k⁻¹ x) ∂μ :=
      (integral_mul_left_eq_self (fun l : K => P.kernel (g*k) l • E.translateMap l T (E.act k⁻¹ x)) k⁻¹).symm
    _ = ∫ l : K, A (P.kernel g l • E.translateMap l T x) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro l
      change P.kernel (g*k) (k⁻¹*l) • E.translateMap (k⁻¹*l) T (E.act k⁻¹ x) = A (P.kernel g l • E.translateMap l T x)
      rw [P.kernel_covariance,mul_inv_cancel_left]
      simp only [E.translateMap_apply,mul_inv_rev,inv_inv, E.act_mul]
      rw [E.act_inv]
      exact (A.map_smul _ _).symm
    _ = _ := A.integral_comp_comm (inducedAverage_integrable K E μ hK P T g x)


omit [β.PreservesStar] in
theorem inducedAverageValue_local_sum (T : E.hilbert.V →L[ℂ] E.hilbert.V) (g : G) (x : E.hilbert.V) :
    inducedAverageValue K E μ hK P T g x = ∑ᶠ i : G ⧸ K, P.partition i (QuotientGroup.mk g) •
      ((P.mass i (QuotientGroup.mk g))⁻¹ • inducedAverageLocal K E μ (P.bump i) T g x) := by
  unfold inducedAverageValue
  simp_rw [P.kernel_finite_sum,Finset.sum_smul,mul_smul,div_eq_mul_inv]
  rw [integral_finsetSum]
  · rw [← P.partition.sum_finsupport_smul_eq_finsum (φ := fun i q => (P.mass i q)⁻¹ • inducedAverageLocal K E μ (P.bump i) T g x)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul]
    congr 1
    unfold inducedAverageLocal
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all μ fun k => by
      change ((P.bump i (g*k)) * (P.mass i (QuotientGroup.mk g))⁻¹) • E.translateMap k T x =
        (P.mass i (QuotientGroup.mk g))⁻¹ • P.bump i (g*k) • E.translateMap k T x
      rw [mul_comm,mul_smul]
  · intro i hi
    have hi' := (inducedAverageLocal_integrable K E μ hK (P.bump i) (P.compact i) T g x).smul (P.mass i (QuotientGroup.mk g))⁻¹ |>.smul (P.partition i (QuotientGroup.mk g))
    apply hi'.congr
    exact ae_of_all μ fun k => by
      change P.partition i (QuotientGroup.mk g) • ((P.mass i (QuotientGroup.mk g))⁻¹ • P.bump i (g*k) • E.translateMap k T x) =
        P.partition i (QuotientGroup.mk g) • ((P.bump i (g*k)) * (P.mass i (QuotientGroup.mk g))⁻¹) • E.translateMap k T x
      rw [mul_comm (P.bump i (g*k)),mul_smul]

def inducedAveragePartition : PartitionOfUnity (G ⧸ K) (G × E.hilbert.V) univ where
  toFun i := (P.partition i).comp ⟨fun z => QuotientGroup.mk z.1,QuotientGroup.continuous_mk.comp continuous_fst⟩
  locallyFinite' := P.partition.locallyFinite.preimage_continuous (QuotientGroup.continuous_mk.comp continuous_fst)
  nonneg' i _ := P.partition.nonneg i _
  sum_eq_one' _ _ := P.partition.sum_eq_one (mem_univ _)
  sum_le_one' _ := P.partition.sum_le_one _

omit [β.PreservesStar] in
theorem inducedAverageCLM_continuous (T : E.hilbert.V →L[ℂ] E.hilbert.V) :
    Continuous fun z : G × E.hilbert.V => inducedAverageCLM K E μ hK P T z.1 z.2 := by
  let ρ := inducedAveragePartition K E μ hK P
  have h := ρ.continuous_finsum_smul (g := fun i z =>
    (P.mass i (QuotientGroup.mk z.1))⁻¹ • inducedAverageLocal K E μ (P.bump i) T z.1 z.2) ?_
  · exact h.congr fun z => (inducedAverageValue_local_sum K E μ hK P T z.1 z.2).symm
  · intro i z hz
    have hq : QuotientGroup.mk z.1 ∈ tsupport (P.partition i) := by
      have hc : tsupport (ρ i) ⊆ (fun z : G × E.hilbert.V => QuotientGroup.mk z.1) ⁻¹' tsupport (P.partition i) := by
        apply closure_minimal _ (isClosed_closure.preimage (QuotientGroup.continuous_mk.comp continuous_fst))
        intro w hw
        exact subset_tsupport (P.partition i) hw
      exact hc hz
    have hm : 0 < P.mass i (QuotientGroup.mk z.1) := P.subordinate i hq
    have hmc : Continuous fun z : G × E.hilbert.V => P.mass i (QuotientGroup.mk z.1) :=
      (inducedQuotientMass K μ hK (P.bump i) (P.compact i)).continuous.comp (QuotientGroup.continuous_mk.comp continuous_fst)
    exact (hmc.continuousAt.inv₀ hm.ne').smul (inducedAverageLocal_continuous K E μ hK (P.bump i) (P.compact i) T).continuousAt

def inducedAverageField (T : E.hilbert.V →L[ℂ] E.hilbert.V) : InducedOperatorField K E where
  operator := inducedAverageCLM K E μ hK P T
  continuous_apply := inducedAverageCLM_continuous K E μ hK P T
  normBound := ‖T‖
  normBound_nonneg := norm_nonneg _
  norm_le g := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (inducedAverageValue_norm K E μ hK P T g)
  covariance := inducedAverageCLM_covariant K E μ hK P T

omit [β.PreservesStar] in
theorem inducedAverage_isAdjoint (T S : E.hilbert.V →L[ℂ] E.hilbert.V) (h : E.hilbert.IsAdjoint T S) (g : G) :
    E.hilbert.IsAdjoint ((inducedAverageField K E μ hK P T).operator g) ((inducedAverageField K E μ hK P S).operator g) := by
  intro x y
  let A : E.hilbert.V →L[ℝ] B := ((starL' ℝ : B ≃L[ℝ] B).toContinuousLinearMap).comp ((E.hilbert.innerCLM y).restrictScalars ℝ)
  let C : E.hilbert.V →L[ℝ] B := (E.hilbert.innerCLM x).restrictScalars ℝ
  have hA (z : E.hilbert.V) : A z = E.hilbert.inner z y := E.hilbert.inner_star y z
  have hC (z : E.hilbert.V) : C z = E.hilbert.inner x z := rfl
  change E.hilbert.inner (inducedAverageValue K E μ hK P T g x) y = E.hilbert.inner x (inducedAverageValue K E μ hK P S g y)
  rw [← hA,← hC,inducedAverageValue,inducedAverageValue,← A.integral_comp_comm (inducedAverage_integrable K E μ hK P T g x),
    ← C.integral_comp_comm (inducedAverage_integrable K E μ hK P S g y)]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  change A (P.kernel g k • E.translateMap k T x) = C (P.kernel g k • E.translateMap k S y)
  rw [map_smul,map_smul,hA,hC,E.translate_isAdjoint k h]

def inducedAverageAdjointable (T : E.hilbert.adjointable) : (inducedHilbertModule K E).adjointable :=
  (inducedAverageField K E μ hK P T.val).toAdjointable (inducedAverageField K E μ hK P (star T).val)
    (inducedAverage_isAdjoint K E μ hK P T.val (star T).val (E.hilbert.isAdjoint_star T))

end Bost.Lafforgue.Dirac
