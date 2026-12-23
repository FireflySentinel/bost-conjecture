module

public import Bost.KK.BottTensorMixedBase
public import Bost.KK.BottTensorCompact
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public noncomputable section

open TensorProduct ContinuousLinearMap TopologicalSpace Set
open scoped InnerProductSpace

namespace Bost.KK.BottTensor

open Analytic Statement RealCStar Criterion.Universal

universe u v w
variable {𝕜 : Type} [RCLike 𝕜]
  (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (K : Type v) [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  (N : Type w) [NonUnitalNormedRing N] [StarRing N] [CStarRing N]
  [NormedSpace 𝕜 N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] (M : HilbertModule 𝕜 N)

local notation "L" => HilbertTensor.hilb M H
local notation "L'" => HilbertTensor.hilb M K

set_option backward.isDefEq.respectTransparency false

theorem mixedScalarRankOne_amp (v : K) (w : H) (x y : M.V) :
    (mixedAmp H K N M (InnerProductSpace.rankOne 𝕜 v w)).comp
      (coeffAmp H N M (M.adjointableRankOne x y)).val =
      (L).mixedRankOne (L') (HilbertTensor.tmul M K v x) (HilbertTensor.tmul M H w y) := by
  apply mixedAmp_ext H K N M
  intro z n
  rw [comp_apply,coeffAmp_tmul,mixedAmp_tmul]
  change HilbertTensor.tmul M K (InnerProductSpace.rankOne 𝕜 v w z) (M.rankOne x y n) = _
  rw [HilbertModule.rankOne_apply,HilbertModule.mixedRankOne_apply,HilbertTensor.inner_tmul,HilbertTensor.right_tmul_eq,
    InnerProductSpace.rankOne_apply]
  change HilbertTensor.tmul M K (inner 𝕜 w z • v) (M.right (M.inner y n) x) = _
  simp only [map_smul,smul_apply]

theorem mixedCoeffAmpCompact_rankOne (v : K) (w : H) (T : M.adjointable)
    (hT : T.val∈M.compactOperators) :
    (mixedAmp H K N M (InnerProductSpace.rankOne 𝕜 v w)).comp
      (coeffAmp H N M T).val ∈ (L).mixedCompactOperators (L') := by
  let F := (ContinuousLinearMap.compL 𝕜 (L).V (L).V (L').V
    (mixedAmp H K N M (InnerProductSpace.rankOne 𝕜 v w))).comp (coeffAmpCLM H N M)
  let S := Submodule.span 𝕜 (range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2)
  have hs : S.map M.adjointable.toSubmodule.subtype =
      Submodule.span 𝕜 (range fun p : M.V × M.V => M.rankOne p.1 p.2) := by
    rw [Submodule.map_span]
    congr 1
    ext t
    constructor
    · rintro ⟨z,⟨p,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨M.adjointableRankOne p.1 p.2,⟨p,rfl⟩,rfl⟩
  have ht : T ∈ S.topologicalClosure := by
    change T ∈ closure (S : Set M.adjointable)
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change T.val ∈ closure (Subtype.val '' (S : Set M.adjointable))
    have he : Subtype.val '' (S : Set M.adjointable) =
        (S.map M.adjointable.toSubmodule.subtype : Set _) := rfl
    rw [he,hs]
    exact hT
  change F T ∈ (L).mixedCompactOperators (L')
  refine closure_minimal (fun t ht => ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) ht
  change F t ∈ (L).mixedCompactOperators (L')
  induction ht using Submodule.span_induction with
  | mem t ht =>
    rcases ht with ⟨⟨x,y⟩,rfl⟩
    change (mixedAmp H K N M (InnerProductSpace.rankOne 𝕜 v w)).comp
      (coeffAmp H N M (M.adjointableRankOne x y)).val ∈ _
    rw [mixedScalarRankOne_amp]
    exact (L).mixedRankOne_mem_compact (L') _ _
  | zero => simpa only [map_zero] using ((L).mixedCompactOperators (L')).zero_mem
  | add a b _ _ ha hb => simpa only [map_add] using ((L).mixedCompactOperators (L')).add_mem ha hb
  | smul a b _ hb => simpa only [map_smul] using ((L).mixedCompactOperators (L')).smul_mem a hb

theorem compactOperator_mem_mixed_scalar (T : H →L[𝕜] K) (hT : IsCompactOperator T) :
    T ∈ (Submodule.span 𝕜 (range fun p : K × H => InnerProductSpace.rankOne 𝕜 p.1 p.2)).topologicalClosure := by
  change T ∈ closure (Submodule.span 𝕜 (range fun p : K × H => InnerProductSpace.rankOne 𝕜 p.1 p.2) : Set _)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨C,hC,hTC⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨s,hs,hsC⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded (ε/2) (by positivity)
  let V := Submodule.span 𝕜 s
  let _ : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 hs
  let Q := V.starProjection
  let A := Q.comp T
  have ha : A ∈ Submodule.span 𝕜 (range fun p : K × H => InnerProductSpace.rankOne 𝕜 p.1 p.2) := by
    change V.starProjection.comp T ∈ _
    rw [(stdOrthonormalBasis 𝕜 V).starProjection_eq_sum_rankOne,ContinuousLinearMap.finsetSum_comp]
    apply Submodule.sum_mem
    intro i _
    rw [InnerProductSpace.rankOne_comp]
    exact Submodule.subset_span ⟨(_, _),rfl⟩
  refine ⟨A,ha,?_⟩
  rw [dist_eq_norm]
  have hn : ‖T-A‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hTx : T x ∈ C := hTC ⟨x,by simp [Metric.mem_closedBall,dist_eq_norm,hx],rfl⟩
    have hsx := hsC hTx
    simp only [Set.mem_iUnion] at hsx
    obtain ⟨y,hy,hyx⟩ := hsx
    have hv : y ∈ V := Submodule.subset_span hy
    change ‖T x-Q (T x)‖ ≤ ε/2
    rw [← dist_eq_norm,V.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem hv).trans (Metric.mem_ball.mp hyx).le
  exact hn.trans_lt (by linarith)

theorem mixedAmpCoeffAmpCompact (T : H →L[𝕜] K) (hT : IsCompactOperator T)
    (S : M.adjointable) (hS : S.val∈M.compactOperators) :
    (mixedAmp H K N M T).comp (coeffAmp H N M S).val ∈ (L).mixedCompactOperators (L') := by
  let F := ((ContinuousLinearMap.compL 𝕜 (L).V (L).V (L').V).flip
    (coeffAmp H N M S).val).comp (mixedAmpCLM H K N M)
  have hs : Submodule.span 𝕜 (range fun p : K × H => InnerProductSpace.rankOne 𝕜 p.1 p.2) ≤
      ((L).mixedCompactOperators (L')).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,w⟩,rfl⟩
    exact mixedCoeffAmpCompact_rankOne H K N M v w S hS
  exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
    (compactOperator_mem_mixed_scalar H K T hT)

end Bost.KK.BottTensor
