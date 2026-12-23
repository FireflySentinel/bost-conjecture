module

public import Bost.Lafforgue.Poincare.EquivariantKCompact
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def orderedBumpWeight (c : ℕ → V) (δ : ℝ) (hδ : 0 < δ) (i : ℕ) (x : V) : ℝ :=
  let φ := fun j : ℕ => (⟨δ/2,δ,by positivity,by linarith⟩ : ContDiffBump (c j)) x
  φ i * ∏ j ∈ Finset.range i, (1-φ j)

theorem sum_orderedBumpWeight_eq (c : ℕ → V) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (x : V) :
    ∑ i ∈ Finset.range n, orderedBumpWeight c δ hδ i x = 1-∏ j ∈ Finset.range n, (1-(⟨δ/2,δ,by positivity,by linarith⟩ : ContDiffBump (c j)) x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.prod_range_succ,ih]; dsimp [orderedBumpWeight]; ring

theorem orderedBumpWeight_nonneg (c : ℕ → V) (δ : ℝ) (hδ : 0 < δ) (i : ℕ) (x : V) : 0 ≤ orderedBumpWeight c δ hδ i x := by
  unfold orderedBumpWeight
  exact mul_nonneg (ContDiffBump.nonneg _) (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (ContDiffBump.le_one _))

theorem orderedBumpWeight_smooth (c : ℕ → V) (δ : ℝ) (hδ : 0 < δ) (i : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (orderedBumpWeight c δ hδ i) := by
  unfold orderedBumpWeight
  exact (ContDiffBump.contDiff _).mul (contDiff_prod fun j _ => contDiff_const.sub (ContDiffBump.contDiff _))

theorem orderedBumpWeight_support (c : ℕ → V) (δ : ℝ) (hδ : 0 < δ) (i : ℕ) :
    Function.support (orderedBumpWeight c δ hδ i) ⊆ Metric.ball (c i) δ := by
  intro x hx
  by_contra h
  have he : (⟨δ/2,δ,by positivity,by linarith⟩ : ContDiffBump (c i)) x = 0 := by
    by_contra hne
    apply h
    rw [← ContDiffBump.support_eq (⟨δ/2,δ,by positivity,by linarith⟩ : ContDiffBump (c i))]
    exact hne
  apply hx
  dsimp [orderedBumpWeight]
  rw [he,zero_mul]

theorem orderedBumpWeight_compactSupport (c : ℕ → V) (δ : ℝ) (hδ : 0 < δ) (i : ℕ) :
    HasCompactSupport (orderedBumpWeight c δ hδ i) :=
  HasCompactSupport.intro (isCompact_closedBall _ _) (fun x hx => by
    by_contra h
    exact hx (Metric.ball_subset_closedBall (orderedBumpWeight_support c δ hδ i h)))

theorem exists_smooth_partition_finite (K : Set V) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ c : ℕ → V, ∃ b : ℕ → V → ℝ,
      (∀ i < n, c i ∈ K ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b i) ∧ HasCompactSupport (b i) ∧
        (∀ x, 0 ≤ b i x) ∧ Function.support (b i) ⊆ Metric.ball (c i) δ) ∧
      ∀ x ∈ K, ∑ i ∈ Finset.range n, b i x = 1 := by
  classical
  obtain ⟨t,ht,hfin,hcov⟩ := hK.finite_cover_balls (half_pos hδ)
  let : Fintype t := hfin.fintype
  let n := Fintype.card t
  let e := Fintype.equivFin t
  let c : ℕ → V := fun i => if hi : i<n then (e.symm ⟨i,hi⟩ : t) else 0
  let b := orderedBumpWeight c δ hδ
  refine ⟨n,c,b,fun i hi => ⟨?_,orderedBumpWeight_smooth c δ hδ i,orderedBumpWeight_compactSupport c δ hδ i,
    orderedBumpWeight_nonneg c δ hδ i,orderedBumpWeight_support c δ hδ i⟩,fun x hx => ?_⟩
  · dsimp [c]; rw [dite_eq_left hi]; exact ht (e.symm ⟨i,hi⟩).2
  · obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.1 (hcov hx)
    let i : Fin n := e ⟨v,hv⟩
    have hci : c i = v := by
      simp only [c,dite_eq_left i.isLt]
      change (e.symm i : V) = v
      simp [i]
    have hB : (⟨δ/2,δ,by positivity,by linarith⟩ : ContDiffBump (c i)) x = 1 :=
      (⟨δ/2,δ,by positivity,by linarith⟩ : ContDiffBump (c i)).one_of_mem_closedBall (by
        change x ∈ Metric.closedBall (c i) (δ/2)
        rw [hci]; exact Metric.ball_subset_closedBall hxv)
    have he : ∏ j ∈ Finset.range n, (1-(⟨δ/2,δ,by positivity,by linarith⟩ : ContDiffBump (c j)) x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 i.isLt) (by rw [hB,sub_self])
    rw [sum_orderedBumpWeight_eq c δ hδ n x,he,sub_zero]

section Kernel

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_partition_kernel_approx (A : Set X) (hA : IsCompact A) (K : Set V) (hK : IsCompact K)
    (L : X × V → E) (hL : ContinuousOn L (A ×ˢ K)) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ c : ℕ → V, ∃ b : ℕ → V → ℝ,
      (∀ i < n, c i ∈ K ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b i) ∧ HasCompactSupport (b i)) ∧
      ∀ x ∈ A, ∀ z ∈ K, ‖L (x,z) - ∑ i ∈ Finset.range n, b i z • L (x,c i)‖ ≤ ε := by
  have hu := (hA.prod hK).uniformContinuousOn_of_continuous hL
  obtain ⟨δ,hδ,hδb⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  obtain ⟨n,c,b,hb,hb1⟩ := exists_smooth_partition_finite K hK δ hδ
  refine ⟨n,c,b,fun i hi => ⟨(hb i hi).1,(hb i hi).2.1,(hb i hi).2.2.1⟩,fun x hx z hz => ?_⟩
  have he : L (x,z) - ∑ i ∈ Finset.range n, b i z • L (x,c i) =
      ∑ i ∈ Finset.range n, b i z • (L (x,z) - L (x,c i)) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hb1 z hz,one_smul]
  rw [he]
  calc _ ≤ ∑ i ∈ Finset.range n, ‖b i z • (L (x,z) - L (x,c i))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, b i z*ε := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hbi := hb i hi'
      by_cases hzero : b i z = 0
      · rw [hzero,zero_smul,norm_zero,zero_mul]
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hbi.2.2.2.1 z)]
        refine mul_le_mul_of_nonneg_left ?_ (hbi.2.2.2.1 z)
        have hdist : Dist.dist (x,z) (x,c i) < δ := by
          rw [Prod.dist_eq,dist_self,max_lt_iff]
          exact ⟨hδ,hbi.2.2.2.2 hzero⟩
        rw [← dist_eq_norm]
        exact (hδb (x,z) ⟨hx,hz⟩ (x,c i) ⟨hx,hbi.1⟩ hdist).le
    _ = ε := by rw [← Finset.sum_mul,hb1 z hz,one_mul]

end Kernel

section KernelDerivative

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ V] in
theorem continuous_kernel_partial_fderiv {L : X × V → E} (hL : ContDiff ℝ 1 L) :
    Continuous (fun z : X × V => fderiv ℝ (fun x => L (x,z.2)) z.1) := by
  have he (z : X × V) : fderiv ℝ (fun x => L (x,z.2)) z.1 =
      (fderiv ℝ L z).comp (ContinuousLinearMap.inl ℝ X V) := by
    have h1 : HasFDerivAt (fun x : X => (x,z.2)) (ContinuousLinearMap.inl ℝ X V) z.1 := by
      convert (hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1) using 1
      · rfl
      · ext x <;> rfl
    exact (((hL.differentiable (by simp)) z).hasFDerivAt.comp z.1 h1).fderiv
  simp only [he]
  exact (ContinuousLinearMap.compL ℝ X (X × V) E).flip (ContinuousLinearMap.inl ℝ X V) |>.continuous.comp
    (hL.continuous_fderiv one_ne_zero)

theorem smooth_partition_kernel_fderiv_approx (A : Set X) (hA : IsCompact A) (K : Set V) (hK : IsCompact K)
    (L : X × V → E) (hL : ContDiff ℝ 1 L) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ c : ℕ → V, ∃ b : ℕ → V → ℝ,
      (∀ i < n, c i ∈ K ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b i) ∧ HasCompactSupport (b i)) ∧
      ∀ x ∈ A, ∀ z ∈ K,
        ‖L (x,z) - ∑ i ∈ Finset.range n, b i z • L (x,c i)‖ ≤ ε ∧
        ‖fderiv ℝ (fun u => L (u,z)) x - ∑ i ∈ Finset.range n, b i z • fderiv ℝ (fun u => L (u,c i)) x‖ ≤ ε := by
  let F : X × V → E × (X →L[ℝ] E) := fun z => (L z,fderiv ℝ (fun u => L (u,z.2)) z.1)
  have hc : Continuous F := hL.continuous.prodMk (continuous_kernel_partial_fderiv hL)
  obtain ⟨n,c,b,hb,ha⟩ := smooth_partition_kernel_approx A hA K hK F hc.continuousOn ε hε
  refine ⟨n,c,b,hb,fun x hx z hz => ?_⟩
  have h := ha x hx z hz
  rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_sum,Prod.snd_sum] at h
  exact h

end KernelDerivative

end Bost.Lafforgue
