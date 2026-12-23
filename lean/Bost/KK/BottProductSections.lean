module

public import Bost.KK.SuspensionSections
public import Bost.Analytic.C0OpenClosed

@[expose] public noncomputable section

open Set Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace Bost.KK.BottCube

open Analytic Suspension

variable {X Y V : Type*} [MetricSpace X] [MetricSpace Y] [NormedAddCommGroup V]

theorem productRowClosedEmbedding (x : X) : IsClosedEmbedding (fun y : Y => (x,y)) := by
  refine ⟨IsEmbedding.of_comp (continuous_const.prodMk continuous_id) continuous_snd IsEmbedding.id, ?_⟩
  have h : range (fun y : Y => (x,y)) = Prod.fst ⁻¹' ({x} : Set X) := by
    ext ⟨z,y⟩
    simp [eq_comm]
  rw [h]
  exact isClosed_singleton.preimage continuous_fst

def productRow (f : C₀(X × Y,V)) (x : X) : C₀(Y,V) :=
  f.comp ⟨⟨fun y => (x,y),(productRowClosedEmbedding x).continuous⟩,
    (productRowClosedEmbedding x).tendsto_cocompact⟩

theorem continuous_productRow (f : C₀(X × Y,V)) : Continuous (productRow f) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous f) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun x' hx' => ?_⟩
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change dist (productRow f x').toBCF (productRow f x).toBCF ≤ ε/2
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
  intro y
  change dist (f (x',y)) (f (x,y)) ≤ ε/2
  apply (hf ?_).le
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  exact hx'

def curryC0 (f : C₀(X × Y,V)) : C₀(X,C₀(Y,V)) where
  toFun := productRow f
  continuous_toFun := continuous_productRow f
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let K : Set X := Prod.fst '' {w : X × Y | ε/2 ≤ ‖f w‖}
    have hK : IsCompact K := (isCompact_c0_superlevel f (half_pos hε)).image continuous_fst
    filter_upwards [hK.compl_mem_cocompact] with x hx
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    change ‖(productRow f x).toBCF‖ ≤ ε/2
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro y
    change ‖f (x,y)‖ ≤ ε/2
    exact le_of_lt (lt_of_not_ge fun h => hx ⟨(x,y),h,rfl⟩)

def uncurryC0 (f : C₀(X,C₀(Y,V))) : C₀(X × Y,V) where
  toFun z := f z.1 z.2
  continuous_toFun := ContinuousEval.continuous_eval.comp
    ((isometry_toBCF.continuous.comp (f.continuous.comp continuous_fst)).prodMk continuous_snd)
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let J : Set X := {x | ε ≤ ‖f x‖}
    have hJ : IsCompact J := isCompact_c0_superlevel f hε
    obtain ⟨S,hS,hcov⟩ := Metric.totallyBounded_iff.mp (totallyBounded_range f) (ε/3) (by positivity)
    let L : Set Y := ⋃ a ∈ S, {y | ε/3 ≤ ‖a y‖}
    have hL : IsCompact L := hS.isCompact_biUnion fun a _ =>
      isCompact_c0_superlevel a (by positivity)
    filter_upwards [(hJ.prod hL).compl_mem_cocompact] with z hz
    rw [dist_zero_right]
    by_contra! hbad
    have hx : z.1 ∈ J := hbad.trans ((f z.1).toBCF.norm_coe_le_norm z.2)
    obtain ⟨a,ha,hdist⟩ := mem_iUnion₂.mp (hcov ⟨z.1,rfl⟩)
    have hdist' : ‖f z.1 z.2 - a z.2‖ < ε/3 := by
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
        (f := (f z.1).toBCF) (g := a.toBCF) z.2) hdist
    have hsmall : ‖a z.2‖ < ε/3 := by
      by_contra! hbig
      exact hz ⟨hx,mem_iUnion₂.mpr ⟨a,ha,hbig⟩⟩
    have htriangle := norm_add_le (f z.1 z.2 - a z.2) (a z.2)
    rw [sub_add_cancel] at htriangle
    linarith

theorem norm_curryC0 (f : C₀(X × Y,V)) : ‖curryC0 f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro x
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro y
    exact f.toBCF.norm_coe_le_norm (x,y)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro z
    exact ((curryC0 f z.1).toBCF.norm_coe_le_norm z.2).trans
      ((curryC0 f).toBCF.norm_coe_le_norm z.1)

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V]

def curryEquiv : C₀(X × Y,V) ≃ₗᵢ[𝕜] C₀(X,C₀(Y,V)) where
  toFun := curryC0
  invFun := uncurryC0
  left_inv _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  right_inv _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
  norm_map' := norm_curryC0

end Bost.KK.BottCube
