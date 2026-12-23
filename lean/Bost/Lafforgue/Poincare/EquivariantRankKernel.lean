module

public import Bost.Lafforgue.Poincare.EquivariantRankSum
public import Bost.Lafforgue.Poincare.EquivariantKernelOperator

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Z E F : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

noncomputable def multBCF {A : Set V} [CompactSpace A] (b : V → ℝ) (hb : Continuous b) :
    F →L[ℂ] (A →ᵇ F) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => BoundedContinuousFunction.mkOfCompact ⟨fun x : A => b x • v,(hb.comp continuous_subtype_val).smul continuous_const⟩
      map_add' := fun v w => BoundedContinuousFunction.ext fun x => smul_add (b x) v w
      map_smul' := fun c v => BoundedContinuousFunction.ext fun x => smul_comm (b x) c v }

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace F] in
theorem multBCF_apply {A : Set V} [CompactSpace A] (b : V → ℝ) (hb : Continuous b) (v : F) (x : A) :
    multBCF b hb v x = b x • v := rfl

omit [CompleteSpace F] in
theorem kernelOp_rankSum_approx (A : Set V) [CompactSpace A] (hA : IsCompact A)
    (L : Z × V → E →L[ℂ] F) (hL : Continuous L) (μ : Measure Z) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : (Z →₁[μ] E) →L[ℂ] (A →ᵇ F), IsRankSum R ∧
      ‖kernelOp (fun q : A × Z => L (q.2,q.1)) (hL.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))) μ-R‖ < ε := by
  let K := fun q : A × Z => L (q.2,q.1)
  have hK : Continuous K := hL.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  obtain ⟨n,c,b,hb,hErr⟩ := smooth_partition_kernel_approx (Set.univ : Set Z) isCompact_univ A hA L hL.continuousOn (ε/2) (half_pos hε)
  let ci (i : Fin n) : A := ⟨c i,(hb i i.isLt).1⟩
  let Lᵢ (i : Fin n) := fun q : A × Z => b i q.1 • K (ci i,q.2)
  have hLi (i : Fin n) : Continuous (Lᵢ i) :=
    ((hb i i.isLt).2.1.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul (hK.comp (continuous_const.prodMk continuous_snd))
  let K' := fun q : A × Z => ∑ i : Fin n,Lᵢ i q
  have hK' : Continuous K' := continuous_finsetSum _ fun i _ => hLi i
  let P := kernelOp K hK μ
  let P' := kernelOp K' hK' μ
  let J (i : Fin n) : (Z →₁[μ] E) →L[ℂ] F := (BoundedContinuousFunction.evalCLM ℂ (ci i)).comp P
  let B (i : Fin n) : F →L[ℂ] (A →ᵇ F) := multBCF (b i) (hb i i.isLt).2.1.continuous
  have hP' : P' = ∑ i : Fin n,(B i).comp (J i) := by
    apply ContinuousLinearMap.ext
    intro f
    apply BoundedContinuousFunction.ext
    intro x
    rw [sum_apply,BoundedContinuousFunction.sum_apply]
    rw [show P' = kernelOp K' hK' μ from rfl,kernelOp_apply]
    have h : (fun z => K' (x,z) (f z)) = fun z => ∑ i : Fin n, Lᵢ i (x,z) (f z) := funext fun z => by simp [K',sum_apply]
    rw [h]
    refine (integral_finsetSum (μ := μ) Finset.univ (fun i _ => kernel_integrable (Lᵢ i) (hLi i) μ f x)).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    simp only [Lᵢ,comp_apply,B,multBCF_apply,J]
    have hEval : BoundedContinuousFunction.evalCLM ℂ (ci i) (P f) = P f (ci i) := rfl
    rw [hEval,show P = kernelOp K hK μ from rfl,kernelOp_apply]
    change (∫ z, b i x • K (ci i,z) (f z) ∂μ) = b i x • ∫ z, K (ci i,z) (f z) ∂μ
    exact integral_smul _ _
  refine ⟨P',?_ ,?_⟩
  · rw [hP']
    refine IsRankSum.sum _ _ fun i _ => ?_
    simpa only [comp_id] using (IsRankSum.of_finiteDimensional (J i)).comp (B i) (ContinuousLinearMap.id ℂ _)
  · have hD : Continuous (K-K') := hK.sub hK'
    have hDnorm (x : A) (z : Z) : ‖(K-K') (x,z)‖ ≤ ε/2 := by
      have h := hErr z (mem_univ _) x x.2
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => b i (x:V) • L (z,c i))] at h
      exact h
    have hEq : P-P' = kernelOp (K-K') hD μ := by
      apply ContinuousLinearMap.ext
      intro f
      apply BoundedContinuousFunction.ext
      intro x
      simp only [sub_apply,BoundedContinuousFunction.sub_apply,P,P',kernelOp_apply]
      refine (integral_sub (kernel_integrable K hK μ f x) (kernel_integrable K' hK' μ f x)).symm.trans ?_
      apply integral_congr_ae
      exact .of_forall fun z => rfl
    change ‖P-P'‖ < ε
    rw [hEq]
    refine (opNorm_le_bound _ (half_pos hε).le fun f => (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_).trans_lt (half_lt_self hε)
    exact kernel_norm_integral (K-K') hD μ (ε/2) hDnorm f x

end Bost.Lafforgue
