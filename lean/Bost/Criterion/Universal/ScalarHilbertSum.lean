module

public import Bost.Criterion.Universal.RegularHilbert
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Criterion.Universal

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
    (V : GHilbertSpace 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local instance scalarSumSeparable : SeparableSpace 𝕜 := by
  let f : ℝ × ℝ → 𝕜 := fun z => (z.1 : 𝕜)+(z.2 : 𝕜)*RCLike.I
  have hf : Continuous f := (RCLike.continuous_ofReal.comp continuous_fst).add
    ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hs : Function.Surjective f := fun x => ⟨(RCLike.re x,RCLike.im x),RCLike.re_add_im x⟩
  exact hs.denseRange.separableSpace hf


local notation "L" => WithLp 2 (V.H × 𝕜)

def adjoinTrivialMap (g : G) : L →L[𝕜] L :=
  ((WithLp.prodContinuousLinearEquiv 2 𝕜 V.H 𝕜).symm.toContinuousLinearMap).comp
    (((V.U g).prodMap (ContinuousLinearMap.id 𝕜 𝕜)).comp
      (WithLp.prodContinuousLinearEquiv 2 𝕜 V.H 𝕜).toContinuousLinearMap)

theorem adjoinTrivialMap_apply (g : G) (x : L) :
    adjoinTrivialMap V g x=WithLp.toLp 2 (V.U g x.fst,x.snd) := rfl

theorem adjoinTrivialMap_norm (g : G) (x : L) : ‖adjoinTrivialMap V g x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖V.U g x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = _
  rw [ContinuousLinearMap.norm_map_of_mem_unitary (V.isUnitary g)]

theorem adjoinTrivialMap_mul (g h : G) (x : L) :
    adjoinTrivialMap V (g*h) x=adjoinTrivialMap V g (adjoinTrivialMap V h x) := by
  simp only [adjoinTrivialMap_apply,map_mul]
  rfl

theorem adjoinTrivialMap_one (x : L) : adjoinTrivialMap V 1 x=x := by
  rw [adjoinTrivialMap_apply,map_one]
  rfl

def adjoinTrivialIso (g : G) : L ≃ₗᵢ[𝕜] L :=
  LinearIsometryEquiv.ofSurjective
    { (adjoinTrivialMap V g).toLinearMap with norm_map' := adjoinTrivialMap_norm V g }
    (fun x => ⟨adjoinTrivialMap V g⁻¹ x,by
      change adjoinTrivialMap V g (adjoinTrivialMap V g⁻¹ x)=x
      rw [← adjoinTrivialMap_mul,mul_inv_cancel,adjoinTrivialMap_one]⟩)

def adjoinTrivial : GHilbertSpace 𝕜 G where
  H := L
  U :=
    { toFun := adjoinTrivialMap V
      map_one' := ContinuousLinearMap.ext (adjoinTrivialMap_one V)
      map_mul' g h := ContinuousLinearMap.ext (adjoinTrivialMap_mul V g h) }
  isUnitary g := by
    let q := (Unitary.linearIsometryEquiv (𝕜:=𝕜) (H:=L)).symm (adjoinTrivialIso V g)
    have h : q.val=adjoinTrivialMap V g := by ext x; rfl
    change adjoinTrivialMap V g ∈ unitary (L →L[𝕜] L)
    rw [← h]
    exact q.property
  continuous x := by
    change Continuous fun g => WithLp.toLp 2 (V.U g x.fst,x.snd)
    exact (WithLp.prodContinuousLinearEquiv 2 𝕜 V.H 𝕜).symm.continuous.comp
      ((V.continuous x.fst).prodMk continuous_const)
  unit := WithLp.toLp 2 (0,1)
  norm_unit := by simp

def trivialLine : GHilbertSpace 𝕜 G where
  H := 𝕜
  U := 1
  isUnitary _ := by simp
  continuous _ := continuous_const
  unit := 1
  norm_unit := norm_one

def adjoinTrivialInl : V.H →ₗᵢ[𝕜] (adjoinTrivial V).H where
  toLinearMap := (WithLp.linearEquiv 2 𝕜 (V.H × 𝕜)).symm.toLinearMap.comp (LinearMap.inl 𝕜 V.H 𝕜)
  norm_map' x := by
    change ‖WithLp.toLp 2 (x,(0:𝕜))‖=‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp

def adjoinTrivialInr : (trivialLine (𝕜:=𝕜) (G:=G)).H →ₗᵢ[𝕜] (adjoinTrivial V).H where
  toLinearMap := (WithLp.linearEquiv 2 𝕜 (V.H × 𝕜)).symm.toLinearMap.comp (LinearMap.inr 𝕜 V.H 𝕜)
  norm_map' x := by
    change ‖WithLp.toLp 2 ((0:V.H),(x:𝕜))‖=‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp

theorem adjoinTrivialInl_equivariant (g : G) (x : V.H) :
    adjoinTrivialInl V (V.U g x)=(adjoinTrivial V).U g (adjoinTrivialInl V x) := rfl

theorem adjoinTrivialInr_equivariant (g : G) (x : 𝕜) :
    adjoinTrivialInr V ((trivialLine (𝕜:=𝕜) (G:=G)).U g x)=(adjoinTrivial V).U g (adjoinTrivialInr V x) := by
  change WithLp.toLp 2 (0,x) = WithLp.toLp 2 (V.U g 0,x)
  rw [map_zero]

end Bost.Criterion.Universal
