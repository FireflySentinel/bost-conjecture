module

public import Bost.Amenable.HigsonKasparovAction
public import Bost.LocallyCompact.KasparovCycle
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.UniformSpace.Dini

@[expose] public noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped Topology InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]

def denseFiniteSpan (n : ℕ) : Submodule ℝ H := Submodule.span ℝ (range fun i : Fin n => denseSeq H i)

instance (n : ℕ) : FiniteDimensional ℝ (denseFiniteSpan H n) :=
  FiniteDimensional.span_of_finite ℝ (finite_range _)

theorem denseFiniteSpan_mono : Monotone (denseFiniteSpan H) := by
  intro m n h
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castLE h,rfl⟩

theorem denseFiniteSpan_zero : denseFiniteSpan H 0 = ⊥ := by
  rw [denseFiniteSpan,range_eq_empty,Submodule.span_empty]

def finiteProjection (n : ℕ) : H →L[ℝ] H := (denseFiniteSpan H n).starProjection

def finiteTail (n : ℕ) : H →L[ℝ] H := 1-finiteProjection H n

theorem finiteTail_apply (n : ℕ) (x : H) : finiteTail H n x = x-finiteProjection H n x := rfl

theorem finiteTail_norm_le_distance (n : ℕ) (x : H) (y : denseFiniteSpan H n) :
    ‖finiteTail H n x‖ ≤ ‖x-(y : H)‖ := by
  rw [finiteTail_apply,finiteProjection,Submodule.starProjection_minimal]
  apply ciInf_le _ y
  use 0
  rintro _ ⟨z,rfl⟩
  exact norm_nonneg _

theorem finiteTail_norm_le (n : ℕ) : ‖finiteTail H n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [Submodule.coe_zero,sub_zero,one_mul] using finiteTail_norm_le_distance H n x 0

theorem finiteTail_norm_anti (x : H) : Antitone fun n => ‖finiteTail H n x‖ := by
  intro m n h
  let y : denseFiniteSpan H n :=
    ⟨finiteProjection H m x,denseFiniteSpan_mono H h ((denseFiniteSpan H m).orthogonalProjectionOnto x).property⟩
  exact (finiteTail_norm_le_distance H n x y).trans_eq (congrArg norm (finiteTail_apply H m x).symm)

theorem tendsto_finiteTail_norm (x : H) : Tendsto (fun n => ‖finiteTail H n x‖) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hz⟩ := (denseRange_denseSeq H).exists_dist_lt x hε
  refine ⟨k+1,fun n hn => ?_⟩
  let y : denseFiniteSpan H n :=
    ⟨denseSeq H k,Submodule.subset_span ⟨⟨k,Nat.lt_of_succ_le hn⟩,rfl⟩⟩
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using
    (finiteTail_norm_le_distance H n x y).trans_lt (by simpa only [dist_comm,dist_eq_norm] using hz)

theorem eventually_finiteTail_on_compact {K : Set H} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖finiteTail H n x‖ < ε := by
  have hU := Antitone.tendstoUniformlyOn_of_forall_tendsto (F:=fun n x => ‖finiteTail H n x‖)
    (f:=fun _ => 0) hK (fun n => (finiteTail H n).continuous.norm.continuousOn)
    (fun x _ => finiteTail_norm_anti H x) continuousOn_const (fun x _ => tendsto_finiteTail_norm H x)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε] with n hn x hx
  simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (norm_nonneg _)] using hn x hx

variable {H} {G : Type*} [Group G] [TopologicalSpace G] (A : AffineData H G)

def affineLinearTail (m n : ℕ) (g : G) : H →L[ℝ] H :=
  (finiteTail H n).comp (((A.linear g).toLinearIsometry.toContinuousLinearMap).comp (finiteProjection H m))

theorem eventually_affineLinearTail_on_compact (hlinear : ∀ x, Continuous fun g => A.linear g x)
    (m : ℕ) {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g ∈ K, ‖affineLinearTail A m n g‖ ≤ ε := by
  let F := denseFiniteSpan H m
  let _ : ProperSpace F := FiniteDimensional.proper ℝ F
  let V : G × F → H := fun gx => A.linear gx.1 (gx.2 : H)
  have hV : Continuous V :=
    (Bost.Analytic.continuous_uncurry_isometric (fun g x => A.linear g x)
      (fun g => (A.linear g).isometry) hlinear).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hC : IsCompact (V '' (K ×ˢ closedBall (0 : F) 1)) :=
    (hK.prod (isCompact_closedBall (0 : F) 1)).image hV
  filter_upwards [eventually_finiteTail_on_compact H hC hε] with n hn g hg
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
  intro x hx
  let y : F := F.orthogonalProjectionOnto x
  have hy : y ∈ closedBall (0 : F) 1 :=
    mem_closedBall_zero_iff.mpr ((F.norm_orthogonalProjectionOnto_apply_le x).trans_eq hx)
  exact (hn (V (g,y)) ⟨(g,y),⟨hg,hy⟩,rfl⟩).le

theorem eventually_affineCocycleTail_on_compact (hcocycle : Continuous A.cocycle)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g ∈ K, ‖finiteTail H n (A.cocycle g)‖ < ε := by
  filter_upwards [eventually_finiteTail_on_compact H (hK.image hcocycle) hε] with n hn g hg
  exact hn (A.cocycle g) ⟨g,hg,rfl⟩

end Bost.Amenable.HigsonKasparov
