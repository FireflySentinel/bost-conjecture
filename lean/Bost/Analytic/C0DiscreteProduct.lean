module

public import Bost.Analytic.C0OpenClosed

@[expose] public section

noncomputable section

open scoped ZeroAtInfty Topology
open Set Filter Topology ZeroAtInftyContinuousMap

namespace Bost.Analytic

variable {I X A : Type*} [TopologicalSpace I] [DiscreteTopology I] [TopologicalSpace X]
  [NormedAddCommGroup A]

theorem isClosedEmbedding_productRow (i : I) : IsClosedEmbedding (fun x : X => (i,x)) := by
  refine ⟨IsEmbedding.of_comp (continuous_const.prodMk continuous_id) continuous_snd IsEmbedding.id, ?_⟩
  have he : range (fun x : X => (i,x)) = Prod.fst ⁻¹' ({i} : Set I) := by
    ext ⟨j,x⟩
    simp [eq_comm]
  rw [he]
  exact isClosed_singleton.preimage continuous_fst

def c0ProductRow (f : C₀(I × X, A)) (i : I) : C₀(X, A) :=
  f.comp ⟨⟨fun x => (i,x), (isClosedEmbedding_productRow i).continuous⟩,
    (isClosedEmbedding_productRow i).tendsto_cocompact⟩

@[simp] private theorem c0ProductRow_apply (f : C₀(I × X, A)) (i : I) (x : X) :
    c0ProductRow f i x = f (i,x) := rfl

def curryC0Discrete (f : C₀(I × X, A)) : C₀(I, C₀(X, A)) where
  toFun := c0ProductRow f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let K : Set I := Prod.fst '' {w : I × X | ε / 2 ≤ ‖f w‖}
    have hK : IsCompact K := (isCompact_c0_superlevel f (half_pos hε)).image continuous_fst
    filter_upwards [hK.compl_mem_cocompact] with i hi
    rw [dist_zero_right]
    have hrow : ‖c0ProductRow f i‖ ≤ ε / 2 := by
      change ‖(c0ProductRow f i).toBCF‖ ≤ ε / 2
      apply (BoundedContinuousFunction.norm_le (half_pos hε).le).2
      intro x
      change ‖f (i,x)‖ ≤ ε / 2
      exact le_of_lt (lt_of_not_ge fun h => hi ⟨(i,x), h, rfl⟩)
    exact hrow.trans_lt (half_lt_self hε)

def uncurryC0Discrete (f : C₀(I, C₀(X, A))) : C₀(I × X, A) where
  toFun w := f w.1 w.2
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun i => (f i).continuous
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let J : Set I := {i | ε ≤ ‖f i‖}
    have hJ : J.Finite := (isCompact_c0_superlevel f hε).finite_of_discrete
    let L (i : I) := {x : X | ε ≤ ‖f i x‖}
    let K := ⋃ i ∈ J, (fun x : X => (i,x)) '' L i
    have hK : IsCompact K := hJ.isCompact_biUnion fun i _ =>
      (isCompact_c0_superlevel (f i) hε).image (continuous_const.prodMk continuous_id)
    filter_upwards [hK.compl_mem_cocompact] with w hw
    rw [dist_zero_right]
    apply lt_of_not_ge
    intro h
    have hj : w.1 ∈ J := h.trans ((f w.1).toBCF.norm_coe_le_norm w.2)
    exact hw (mem_iUnion₂.mpr ⟨w.1,hj,w.2,h,rfl⟩)

@[simp] theorem curryC0Discrete_apply (f : C₀(I × X, A)) (i : I) (x : X) :
    curryC0Discrete f i x = f (i,x) := rfl

@[simp] theorem uncurryC0Discrete_apply (f : C₀(I, C₀(X, A))) (w : I × X) :
    uncurryC0Discrete f w = f w.1 w.2 := rfl

theorem norm_curryC0Discrete_le (f : C₀(I × X, A)) : ‖curryC0Discrete f‖ ≤ ‖f‖ := by
  change ‖(curryC0Discrete f).toBCF‖ ≤ ‖f‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro i
  change ‖(curryC0Discrete f i).toBCF‖ ≤ ‖f‖
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x => f.toBCF.norm_coe_le_norm (i,x)

theorem norm_uncurryC0Discrete_le (f : C₀(I, C₀(X, A))) : ‖uncurryC0Discrete f‖ ≤ ‖f‖ := by
  change ‖(uncurryC0Discrete f).toBCF‖ ≤ ‖f‖
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun w =>
    ((f w.1).toBCF.norm_coe_le_norm w.2).trans (f.toBCF.norm_coe_le_norm w.1)

variable {𝕜 B : Type*} [NormedField 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]

def c0DiscreteProductRingEquiv : C₀(I × X, B) ≃+* C₀(I, C₀(X, B)) where
  toFun := curryC0Discrete
  invFun := uncurryC0Discrete
  left_inv _ := ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  right_inv _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext (fun _ => rfl)

theorem c0DiscreteProductRingEquiv_norm (f : C₀(I × X, B)) :
    ‖c0DiscreteProductRingEquiv f‖ = ‖f‖ := by
  exact le_antisymm (norm_curryC0Discrete_le f) (norm_uncurryC0Discrete_le (curryC0Discrete f))

theorem c0DiscreteProductRingEquiv_smul (a : 𝕜) (f : C₀(I × X, B)) :
    c0DiscreteProductRingEquiv (a • f) = a • c0DiscreteProductRingEquiv f :=
  ZeroAtInftyContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext (fun _ => rfl)

section FiniteSigma

variable {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

def c0SigmaRestrict (f : C₀((Σ i, X i), B)) (i : ι) : C₀(X i, B) :=
  f.comp ⟨⟨Sigma.mk i, continuous_sigmaMk⟩, IsClosedEmbedding.sigmaMk.tendsto_cocompact⟩

def c0SigmaGlue (f : ∀ i, C₀(X i, B)) : C₀((Σ i, X i), B) where
  toFun x := f x.1 x.2
  continuous_toFun := continuous_sigma fun i => (f i).continuous
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let K := ⋃ i : ι, Sigma.mk i '' {x : X i | ε ≤ ‖f i x‖}
    have hK : IsCompact K := isCompact_iUnion fun i =>
      (isCompact_c0_superlevel (f i) hε).image continuous_sigmaMk
    filter_upwards [hK.compl_mem_cocompact] with x hx
    rw [dist_zero_right]
    exact lt_of_not_ge fun he => hx (mem_iUnion.mpr ⟨x.1,x.2,he,rfl⟩)

def c0FiniteSigmaRingEquiv : C₀((Σ i, X i), B) ≃+* (∀ i, C₀(X i, B)) where
  toFun := c0SigmaRestrict
  invFun := c0SigmaGlue
  left_inv _ := ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  right_inv _ := funext fun _ => ZeroAtInftyContinuousMap.ext (fun _ => rfl)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end FiniteSigma

def c0HomeomorphRingEquiv (e : I ≃ₜ X) : C₀(X, B) ≃+* C₀(I, B) where
  toFun f := f.comp e.toCocompactMap
  invFun f := f.comp e.symm.toCocompactMap
  left_inv f := ZeroAtInftyContinuousMap.ext fun x => congrArg f (e.apply_symm_apply x)
  right_inv f := ZeroAtInftyContinuousMap.ext fun x => congrArg f (e.symm_apply_apply x)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Bost.Analytic
