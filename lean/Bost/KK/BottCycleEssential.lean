module
public import Bost.KK.BottCycle
public import Bost.KK.Descent.SourceClass
@[expose] public section
noncomputable section
open Set TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Bost.KK.BottCycle
open Analytic Statement Criterion.Universal Suspension
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)
local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 (Fin 2 × Fin 8)
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

def weightedCLM (g : C₀(openCube 8, 𝕜)) : (L).V →L[𝕜] C₀(openCube 8,(L).V) :=
  ({toFun := fun w => weighted g w
    map_add' a b := ZeroAtInftyContinuousMap.ext fun t => smul_add _ _ _
    map_smul' c a := ZeroAtInftyContinuousMap.ext fun t => by
      simp only [weighted_apply,ZeroAtInftyContinuousMap.smul_apply]
      change (g t) • (c • a) = c • ((g t) • a)
      rw [smul_smul,smul_smul,mul_comm]} : _ →ₗ[𝕜] _).mkContinuous ‖g‖
    (fun w => (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg g) (norm_nonneg w))).mpr
      (fun t => (norm_smul (g t) w).le.trans (mul_le_mul_of_nonneg_right (norm_apply_le g t) (norm_nonneg w))))

theorem essential : Essential (bottCycle X) := by
  let W := C₀(openCube 8,(L).V)
  let V := range fun p : A × W => representation X p.1 p.2
  let S := (Submodule.span 𝕜 V).topologicalClosure
  have hwt (g : C₀(openCube 8,𝕜)) (w : H) (b : A) :
      weighted g (HilbertTensor.tmul M H w b) ∈ S := by
    let F := (weightedCLM X g).comp (HilbertTensor.tmul M H w)
    change F b ∈ S
    have hspan : Submodule.span 𝕜 (range fun p : A × A => p.1 * star p.2) ≤ S.comap F.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,c⟩,rfl⟩
      change weighted g (HilbertTensor.tmul M H w (a*star c)) ∈ S
      have he : weighted g (HilbertTensor.tmul M H w (a*star c)) =
          representation X a (weighted g (HilbertTensor.tmul M H w (star c))) := by
        ext t
        change g t • HilbertTensor.tmul M H w (a*star c) =
          (repBase X a).val (g t • HilbertTensor.tmul M H w (star c))
        rw [map_smul,repBase_tmul]
      rw [he]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(_, _),rfl⟩)
    exact closure_minimal (fun z hz => hspan hz)
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
      (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)
  let K := Submodule.span 𝕜 (range fun p : H × A => HilbertTensor.tmul M H p.1 p.2)
  have hK : Dense (K : Set (L).V) := HilbertTensor.dense_span_tmul M H
  let T := Submodule.span 𝕜 {p : W | ∃ w ∈ (K : Set (L).V), ∃ (g h : C₀(openCube 8,𝕜)), weighted (g * star h) w = p}
  have hd : Dense (T : Set W) := dense_weighted hK
  have hTS : T ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,g,h,rfl⟩
    change weightedCLM X (g*star h) w ∈ S
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨u,b⟩,rfl⟩ := hw
      exact hwt _ u b
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact S.smul_mem c hx
  have hS : Dense (S : Set W) := hd.mono hTS
  change Dense (Submodule.span 𝕜 V : Set W)
  exact dense_closure.mp hS
end Bost.KK.BottCycle
