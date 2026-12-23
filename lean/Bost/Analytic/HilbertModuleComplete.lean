module

public import Definitions.Analytic.HilbertModuleComplete

public import Bost.Analytic.HilbertModuleCompact
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

noncomputable section
open scoped Topology
open Filter ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M : HilbertModule 𝕜 B)

omit [StarModule 𝕜 B] in
@[simp] theorem innerCLM_apply (x y : M.V) : M.innerCLM x y = M.inner x y := rfl

def pairingCLM : M.V →SL[starRingEnd 𝕜] (M.V →L[𝕜] B) :=
  ({ toFun := M.innerCLM
     map_add' x y := ContinuousLinearMap.ext fun z => M.inner_add_left x y z
     map_smul' r x := ContinuousLinearMap.ext fun y => M.inner_smul_left r x y } :
       M.V →ₛₗ[starRingEnd 𝕜] (M.V →L[𝕜] B)).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) (M.inner_bound x))

theorem continuous_pairing : Continuous fun z : M.V × M.V => M.inner z.1 z.2 :=
  (M.pairingCLM.continuous.comp continuous_fst).clm_apply continuous_snd

omit [StarModule 𝕜 B] in
theorem continuous_inner_left (y : M.V) : Continuous fun x => M.inner x y :=
  (continuous_star.comp (M.innerCLM y).continuous).congr fun x => M.inner_star y x

theorem isAdjoint_smul {T S : M.V →L[𝕜] M.V} (h : M.IsAdjoint T S) (r : 𝕜) :
    M.IsAdjoint (r • T) (star r • S) := by
  intro x y
  change M.inner (r • T x) y = M.inner x (star r • S y)
  rw [M.inner_smul_left, M.inner_smul, h]

instance : StarModule 𝕜 M.adjointable where
  star_smul r T := Subtype.ext ((M.isAdjoint_star _).unique (M.isAdjoint_smul (M.isAdjoint_star T) r))

theorem isClosed_adjointable : IsClosed (M.adjointable : Set (M.V →L[𝕜] M.V)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro T L hT hL
  let z (n : ℕ) : M.adjointable := ⟨T n, hT n⟩
  let S (n : ℕ) : M.V →L[𝕜] M.V := (star (z n)).val
  have hdist (i j : ℕ) : dist (S i) (S j) = dist (T i) (T j) := by
    change dist (star (z i)) (star (z j)) = dist (z i) (z j)
    rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_star]
  obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete (u := S) (by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hL.cauchySeq) ε hε
    exact ⟨N, fun i hi j hj => (hdist i j).trans_lt (hN i hi j hj)⟩)
  refine ⟨R, fun x y => ?_⟩
  have h₁ : Tendsto (fun n => M.inner (T n x) y) atTop (𝓝 (M.inner (L x) y)) :=
    (M.continuous_inner_left y).continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply 𝕜 _ x).continuous.continuousAt.tendsto.comp hL)
  have h₂ : Tendsto (fun n => M.inner x (S n y)) atTop (𝓝 (M.inner x (R y))) :=
    (M.innerCLM x).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply 𝕜 _ y).continuous.continuousAt.tendsto.comp hR)
  have he : (fun n => M.inner (T n x) y) = fun n => M.inner x (S n y) :=
    funext fun n => M.isAdjoint_star (z n) x y
  rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₂

instance : CompleteSpace M.adjointable := M.isClosed_adjointable.completeSpace_coe

def adjointableRankOne (x y : M.V) : M.adjointable :=
  ⟨M.rankOne x y, M.rankOne y x, M.isAdjoint_rankOne x y⟩

theorem compactOperators_le_adjointable : M.compactOperators ≤ M.adjointable.toSubmodule := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact (M.adjointableRankOne x y).property
  · exact M.isClosed_adjointable

def compactAdjointableCLM : M.compactOperators →L[𝕜] M.adjointable :=
  M.compactOperators.subtypeL.codRestrict M.adjointable.toSubmodule
    (fun x => M.compactOperators_le_adjointable x.property)

theorem mem_closure_adjointableRankOne (T : M.adjointable) :
    T ∈ closure ((Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2)) :
      Set M.adjointable) ↔ T.val ∈ M.compactOperators := by
  let S := Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2)
  let L : M.adjointable →ₗ[𝕜] (M.V →L[𝕜] M.V) := M.adjointable.toSubmodule.subtype
  have hL : Subtype.val '' (S : Set M.adjointable) =
      (Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.rankOne p.1 p.2) : Set (M.V →L[𝕜] M.V)) := by
    change ((S.map L : Submodule 𝕜 (M.V →L[𝕜] M.V)) : Set (M.V →L[𝕜] M.V)) = _
    rw [show S = Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2) from rfl,
      Submodule.map_span, ← Set.range_comp]
    rfl
  change T ∈ closure (S : Set M.adjointable) ↔ _
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hL]
  rfl

theorem mapsTo_compact_of_adjointable {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D]
    [NormedSpace 𝕜 D] (N : HilbertModule 𝕜 D) (F : M.adjointable →L[𝕜] (N.V →L[𝕜] N.V))
    (hF : ∀ x y, F (M.adjointableRankOne x y) ∈ N.compactOperators)
    {T : M.adjointable} (hT : T.val ∈ M.compactOperators) : F T ∈ N.compactOperators := by
  have hspan : Submodule.span 𝕜 (Set.range fun p : M.V × M.V => M.adjointableRankOne p.1 p.2) ≤
      N.compactOperators.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact hF x y
  have hclosed : IsClosed (F ⁻¹' (N.compactOperators : Set (N.V →L[𝕜] N.V))) :=
    isClosed_closure.preimage F.continuous
  exact closure_minimal hspan hclosed ((M.mem_closure_adjointableRankOne T).mpr hT)

instance complexAdjointable [NormedSpace ℂ B] [StarModule ℂ B] (M : HilbertModule ℂ B) :
    CStarAlgebra M.adjointable where
  toNormedRing := inferInstance
  toStarRing := inferInstance
  toCompleteSpace := inferInstance
  toCStarRing := inferInstance
  toNormedAlgebra := inferInstance
  toStarModule := inferInstance

end Bost.Analytic.HilbertModule
