module
public import Bost.KK.BottCycleEssential
@[expose] public section
noncomputable section
open Set TopologicalSpace
open scoped ZeroAtInfty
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
set_option backward.isDefEq.respectTransparency false

theorem dense_weighted_tmul :
    Dense (Submodule.span 𝕜 (Set.range fun p : C₀(openCube 8,𝕜) × H × A =>
      weighted p.1 (HilbertTensor.tmul M H p.2.1 p.2.2)) : Set C₀(openCube 8,(L).V)) := by
  let W := C₀(openCube 8,(L).V)
  let K := Submodule.span 𝕜 (range fun p : H × A => HilbertTensor.tmul M H p.1 p.2)
  let U := Submodule.span 𝕜 (range fun p : C₀(openCube 8,𝕜) × H × A =>
      weighted p.1 (HilbertTensor.tmul M H p.2.1 p.2.2))
  let T := Submodule.span 𝕜 {p : W | ∃ w ∈ (K : Set (L).V), ∃ (g h : C₀(openCube 8,𝕜)), weighted (g * star h) w = p}
  have hd : Dense (T : Set W) := dense_weighted (HilbertTensor.dense_span_tmul M H)
  have hTU : T ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,g,h,rfl⟩
    change weightedCLM X (g*star h) w ∈ U
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨v,b⟩,rfl⟩ := hw
      exact Submodule.subset_span ⟨(g*star h,v,b),rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact U.smul_mem c hx
  exact hd.mono hTU

end Bost.KK.BottCycle

namespace Bost.KK.BottCycle
open Analytic Statement Criterion.Universal Suspension BottClifford
open scoped Matrix.Norms.L2Operator
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)
local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 Spin
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩
set_option backward.isDefEq.respectTransparency false

def spinMatrixCLM (𝕜 : Type) [RCLike 𝕜] : BottClifford.Mat 𝕜 →L[𝕜] (EuclideanSpace 𝕜 Spin →L[𝕜] EuclideanSpace 𝕜 Spin) :=
  ((Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)).toStarAlgHom.toAlgHom.toLinearMap).mkContinuous 1 (fun T => by rw [one_mul]; rfl)

def radialSection (g : C₀(openCube 8,𝕜)) (v : H) (b : Spin) : C₀(openCube 8,𝕜) :=
  ofBound (fun t => g t * ((Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)).toStarAlgHom (BottRadial.cubeBounded 𝕜 t) v) b)
    (g.continuous.mul ((PiLp.proj (𝕜:=𝕜) 2 (fun _ : Spin => 𝕜) b).continuous.comp
      (((spinMatrixCLM 𝕜).continuous.comp (BottRadial.cubeBounded_continuous 𝕜)).clm_apply (continuous_const : Continuous fun _ : openCube 8 => v))))
    g ‖v‖ (fun t => by
      rw [norm_mul]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (PiLp.norm_apply_le _ b).trans ?_
      have h := ((Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)).toStarAlgHom (BottRadial.cubeBounded 𝕜 t)).le_opNorm v
      exact h.trans ((mul_le_mul_of_nonneg_right (BottRadial.cubeBounded_norm_le 𝕜 t) (norm_nonneg v)).trans_eq (one_mul _)))

theorem radialSection_apply (g : C₀(openCube 8,𝕜)) (v : H) (b : Spin) (t : openCube 8) :
    radialSection g v b t = g t * ((Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)).toStarAlgHom (BottRadial.cubeBounded 𝕜 t) v) b := rfl

theorem spin_eq_sum_single (w : H) : w = ∑ b : Spin, w b • EuclideanSpace.single b (1 : 𝕜) := by
  ext i
  simp [Pi.single_apply]

theorem operator_weighted_expansion (f : C₀(openCube 8,𝕜)) (v : H) (a : A) :
    (operator X).val (weighted f (HilbertTensor.tmul M H v a)) =
      ∑ b : Spin, weighted (radialSection f v b) (HilbertTensor.tmul M H (EuclideanSpace.single b 1) a) := by
  ext t
  change (opPoint X t).val (f t • HilbertTensor.tmul M H v a) =
    (∑ b : Spin, weighted (radialSection f v b) (HilbertTensor.tmul M H (EuclideanSpace.single b 1) a)) t
  rw [map_smul,opPoint,matrixAmp_tmul]
  let w : H := (Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)).toStarAlgHom (BottRadial.cubeBounded 𝕜 t) v
  change f t • HilbertTensor.tmul M H w a = _
  let F : H →L[𝕜] (L).V := (HilbertTensor.tmul M H).flip a
  have hw : F w = ∑ b : Spin,w b • F (EuclideanSpace.single b 1) := by
    calc
      _ = F (∑ b : Spin,w b • EuclideanSpace.single b 1) := congrArg F (spin_eq_sum_single w)
      _ = _ := by rw [map_sum]; simp_rw [map_smul]
  change f t • F w = _
  rw [hw,Finset.smul_sum]
  let E : C₀(openCube 8,(L).V) →ₗ[𝕜] (L).V :=
    {toFun := fun e => e t
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl}
  change _ = E (∑ b : Spin, weighted (radialSection f v b) (F (EuclideanSpace.single b 1)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  change f t • (w b • F (EuclideanSpace.single b 1)) = radialSection f v b t • F (EuclideanSpace.single b 1)
  rw [radialSection_apply,smul_smul]

theorem grading_weighted_expansion (f : C₀(openCube 8,𝕜)) (v : H) (a : A) :
    (grading X).val (weighted f (HilbertTensor.tmul M H v a)) =
      weighted f (HilbertTensor.tmul M H ((Matrix.toEuclideanCLM (𝕜:=𝕜) (n:=Spin)).toStarAlgHom (BottMatrix.parity 𝕜) v) a) := by
  ext t
  change (matrixAmp X (BottMatrix.parity 𝕜)).val (f t • HilbertTensor.tmul M H v a) =
    f t • HilbertTensor.tmul M H _ a
  rw [map_smul,matrixAmp_tmul]

end Bost.KK.BottCycle
