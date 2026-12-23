module

public import Bost.KK.BottTensorAmp
public import Bost.KK.BottTensorDirect
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section

noncomputable section

open TensorProduct ContinuousLinearMap Set
open scoped InnerProductSpace

namespace Bost.KK.BottTensor

open Analytic Statement RealCStar Criterion.Universal

variable {𝕜 : Type} [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (N : Type*) [NonUnitalNormedRing N] [StarRing N] [CStarRing N]
  [NormedSpace 𝕜 N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)] (M : HilbertModule 𝕜 N)

local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local notation "U" => scalarModule (𝕜 := 𝕜) H

def scalarAmpRaw : (H →L[𝕜] H) →L[𝕜] ((L).V →L[𝕜] (L).V) :=
  ({toFun T := (scalarAmpCLM' H N M T).val
    map_add' T S := by rw [map_add]; rfl
    map_smul' c T := by rw [map_smul]; rfl} : (H →L[𝕜] H) →ₗ[𝕜] _).mkContinuous 1
      (fun T => by rw [one_mul]; exact scalarAmpCLM'_norm_le H N M T)

theorem scalarRankOne_amp (v w : H) (x y : M.V) :
    (scalarAmpCLM' H N M ((U).rankOne v w)).val *
      (coeffAmp H N M (M.adjointableRankOne x y)).val =
      (L).rankOne (HilbertTensor.tmul M H v x) (HilbertTensor.tmul M H w y) := by
  apply HilbertTensor.ext_tmul M H
  intro z n
  change (scalarAmpCLM' H N M ((U).rankOne v w)).val
      ((coeffAmp H N M (M.adjointableRankOne x y)).val (HilbertTensor.tmul M H z n)) = _
  rw [coeffAmp_tmul,scalarAmpCLM'_tmul,HilbertModule.rankOne_apply,HilbertModule.rankOne_apply,
    HilbertTensor.inner_tmul,HilbertTensor.right_tmul_eq]
  change HilbertTensor.tmul M H (inner 𝕜 w z • v) (M.right (M.inner y n) x) = _
  simp only [map_smul,smul_apply]

theorem coeffAmpCompact_rankOne (v w : H) (T : M.adjointable) (hT : T.val ∈ M.compactOperators) :
    (scalarAmpCLM' H N M ((U).rankOne v w)).val *
      (coeffAmp H N M T).val ∈ (L).compactOperators := by
  let F := (ContinuousLinearMap.mul 𝕜 ((L).V →L[𝕜] (L).V)
    (scalarAmpCLM' H N M ((U).rankOne v w)).val).comp (coeffAmpCLM H N M)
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
  change F T ∈ (L).compactOperators
  refine closure_minimal (fun t ht => ?_) ((L).isClosed_compactOperators.preimage F.continuous) ht
  change F t ∈ (L).compactOperators
  induction ht using Submodule.span_induction with
  | mem t ht =>
    rcases ht with ⟨⟨x,y⟩,rfl⟩
    change (scalarAmpCLM' H N M ((U).rankOne v w)).val *
      (coeffAmp H N M (M.adjointableRankOne x y)).val ∈ _
    rw [scalarRankOne_amp]
    exact (L).rankOne_mem_compact _ _
  | zero => simpa only [map_zero] using (L).compactOperators.zero_mem
  | add a b _ _ ha hb => simpa only [map_add] using (L).compactOperators.add_mem ha hb
  | smul a b _ hb => simpa only [map_smul] using (L).compactOperators.smul_mem a hb

theorem scalarCoeffAmpCompact (S : H →L[𝕜] H) (hS : S ∈ (U).compactOperators)
    (T : M.adjointable) (hT : T.val ∈ M.compactOperators) :
    (scalarAmpCLM' H N M S).val * (coeffAmp H N M T).val ∈ (L).compactOperators := by
  let F := ((ContinuousLinearMap.mul 𝕜 ((L).V →L[𝕜] (L).V)).flip
    (coeffAmp H N M T).val).comp (scalarAmpRaw H N M)
  exact (U).mapsTo_compact L F (fun v w => coeffAmpCompact_rankOne H N M v w T hT) hS

theorem rankOne_scalar_eq (v w : H) : (U).rankOne v w = InnerProductSpace.rankOne 𝕜 v w := by
  ext x
  rfl

theorem compactOperator_mem_scalar (T : H →L[𝕜] H) (hT : IsCompactOperator T) :
    T ∈ (U).compactOperators := by
  change T ∈ closure (Submodule.span 𝕜 (range fun p : H × H => (U).rankOne p.1 p.2) : Set _)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K,hK,hTK⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨s,hs,hsK⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (by positivity)
  let V := Submodule.span 𝕜 s
  let _ : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 hs
  let Q := V.starProjection
  let A := Q * T
  have ha : A ∈ Submodule.span 𝕜 (range fun p : H × H => (U).rankOne p.1 p.2) := by
    change V.starProjection * T ∈ _
    rw [(stdOrthonormalBasis 𝕜 V).starProjection_eq_sum_rankOne,Finset.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [ContinuousLinearMap.mul_def,InnerProductSpace.rankOne_comp,← rankOne_scalar_eq]
    exact Submodule.subset_span ⟨(_, _),rfl⟩
  refine ⟨A,ha,?_⟩
  rw [dist_eq_norm]
  have hn : ‖T-A‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hTx : T x ∈ K := hTK ⟨x,by simp [Metric.mem_closedBall,dist_eq_norm,hx],rfl⟩
    have hsx := hsK hTx
    simp only [Set.mem_iUnion] at hsx
    obtain ⟨y,hy,hyx⟩ := hsx
    have hv : y ∈ V := Submodule.subset_span hy
    change ‖T x - Q (T x)‖ ≤ ε/2
    rw [← dist_eq_norm,V.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem hv).trans (Metric.mem_ball.mp hyx).le
  exact hn.trans_lt (by linarith)

end Bost.KK.BottTensor
