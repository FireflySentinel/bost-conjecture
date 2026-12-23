module

public import Bost.KK.CliffordTower.Cycle
public import Bost.Criterion.Universal.HilbertTensorCorner
public import Bost.Analytic.HilbertModuleMixedCompact
public import Bost.KK.SuspensionSections

@[expose] public section

noncomputable section
open TopologicalSpace Filter Topology Set ContinuousLinearMap CategoryTheory
open scoped ZeroAtInfty BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace
  Kronecker

namespace Bost.KK.CliffordTower

open Analytic Statement Factorization.Kernel BottScalarCycle BottTensor Criterion.Universal
  Suspension

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G]

section Decay

variable {X : Obj.{u} ℝ G} (T : Tower X)

def Decays (φ : T.E × ℝ →ᵇ ℝ) : Prop :=
  ∀ K : Set T.E, IsCompact K →
    TendstoUniformlyOn (fun s x => φ (x, s)) (fun _ => 0) (cocompact ℝ) K

theorem decays_tendsto (φ : T.E × ℝ →ᵇ ℝ) (hφ : Decays T φ) (z : T.Z.alg.carrier) :
    Tendsto (fun t : openCube 1 => (T.mult (slice φ (line t))).val z) (cocompact (openCube 1))
      (𝓝 0) := by
  have h := T.mult_strict (cocompact ℝ) (fun s => slice φ s) 0 ‖φ‖ (fun s => norm_slice_le φ s)
    (fun K hK => hφ K hK) z
  have h0 : (T.mult 0).val z = 0 := by
    rw [map_zero]
    rfl
  rw [h0] at h
  exact h.comp line.toCocompactMap.cocompact_tendsto'

def decayElement (φ : T.E × ℝ →ᵇ ℝ) (hφ : Decays T φ) (z : T.Z.alg.carrier) :
    T.Z.susp.alg.carrier :=
  (⟨⟨fun t => (T.mult (slice φ (line t))).val z,
      T.continuous_mult line line.continuous φ (fun _ => z) continuous_const⟩,
    decays_tendsto T φ hφ z⟩ : C₀(openCube 1, T.Z.alg.carrier))

local notation "B" => T.Z.alg.carrier
local notation "S" => T.Z.susp.alg.carrier

abbrev values (f : S) : C₀(openCube 1, B) := f

def inc : B →L[ℝ] S →L[ℝ] S :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (z : B) (f : S) => (show S from (base T.Z).repFun z (values T f)))
      (fun z z' f => ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t =>
        add_mul z z' (values T f t))
      (fun r z f => ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t =>
        smul_mul_assoc r z (values T f t))
      (fun z f f' => ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t =>
        mul_add z (values T f t) (values T f' t))
      (fun r z f => ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t =>
        mul_smul_comm r z (values T f t)))
    1 fun z f => by
      rw [one_mul]
      exact (base T.Z).norm_repFun_le z (values T f)

@[simp] theorem inc_apply (z : B) (f : S) (t : openCube 1) :
    values T (inc T z f) t = z * values T f t := rfl

theorem dense_inc : Dense (Submodule.span ℝ (range fun p : B × S => inc T p.1 p.2) : Set S) := by
  let W := Submodule.span ℝ (range fun p : B × S => inc T p.1 p.2)
  let K := Submodule.span ℝ (range fun p : B × B => p.1 * star p.2)
  have hK : Dense (K : Set B) := fun b =>
    RealCStar.mem_closure_span_mul_star_rclike T.Z.admissible.2.1 b
  have hd : Dense (Submodule.span ℝ {p : C₀(openCube 1, B) | ∃ v ∈ (K : Set B),
      ∃ g h : C₀(openCube 1, ℝ), weighted (g * star h) v = p} : Set C₀(openCube 1, B)) :=
    dense_weighted (𝕜 := ℝ) (Y := openCube 1) hK
  have hle : Submodule.span ℝ {p : C₀(openCube 1, B) | ∃ v ∈ (K : Set B),
      ∃ g h : C₀(openCube 1, ℝ), weighted (g * star h) v = p} ≤
      (show Submodule ℝ C₀(openCube 1, B) from W) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, g, h, rfl⟩
    change (show S from weighted (g * star h) b) ∈ W
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨a, c⟩, rfl⟩ := hb
      have he : (show S from weighted (g * star h) (a * star c)) =
          inc T a (show S from weighted (g * star h) (star c)) :=
        ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t => by
          change (g * star h) t • (a * star c) = a * ((g * star h) t • star c)
          rw [mul_smul_comm]
      rw [he]
      exact Submodule.subset_span ⟨(a, _), rfl⟩
    | zero =>
      have he : (show S from weighted (g * star h) (0 : B)) = 0 :=
        ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t => smul_zero _
      rw [he]
      exact W.zero_mem
    | add a c _ _ ha hc =>
      have he : (show S from weighted (g * star h) (a + c)) =
          (show S from weighted (g * star h) a) + (show S from weighted (g * star h) c) :=
        ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t => smul_add _ _ _
      rw [he]
      exact W.add_mem ha hc
    | smul r a _ ha =>
      have he : (show S from weighted (g * star h) (r • a)) =
          r • (show S from weighted (g * star h) a) :=
        ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t => smul_comm _ _ _
      rw [he]
      exact W.smul_mem r ha
  exact hd.mono hle

theorem step_mult_inc (φ : T.E × ℝ →ᵇ ℝ) (hφ : Decays T φ) (z : B) (f : S) :
    (show S from T.stepFun φ (values T (inc T z f))) = decayElement T φ hφ z * f :=
  ZeroAtInftyContinuousMap.ext (α := openCube 1) (β := B) fun t => by
    change (T.mult (slice φ (line t))).val (z * values T f t) =
      (T.mult (slice φ (line t))).val z * values T f t
    exact (T.mult_isAdjoint (slice φ (line t))).rightLinear z (values T f t)

def stepAct (φ : T.E × ℝ →ᵇ ℝ) (f : S) : S := T.stepFun φ (values T f)

def outerAct (w : PUnit.{1} × ℝ →ᵇ ℝ) (f : S) : S := (base T.Z).stepFun w (values T f)

theorem stepAct_inc (φ : T.E × ℝ →ᵇ ℝ) (hφ : Decays T φ) (z : B) (f : S) :
    stepAct T φ (inc T z f) = decayElement T φ hφ z * f :=
  step_mult_inc T φ hφ z f

end Decay

section Ann

variable (Y : Obj.{u} ℝ G) {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]

local instance : Fact (IsCStar ℝ Y.alg.carrier) := ⟨Y.admissible.2.1⟩

def ann (i : κ) : (thilb Y κ).V →L[ℝ] Y.alg.carrier :=
  HilbertTensor.annihilate (selfEquivariantModule Y.alg.action)
    (BottScalarCycle.spinorSpace (G := G) (Coord κ) (point κ) (norm_point κ))
    (EuclideanSpace.single i 1) (by
      change ‖(EuclideanSpace.single i 1 : Coord κ)‖ = 1
      simp)

variable {Y}

theorem ann_tm (i : κ) (w : Coord κ) (z : Y.alg.carrier) : ann Y i (tm Y κ w z) = w i • z := by
  have h := HilbertTensor.annihilate_tmul (selfEquivariantModule Y.alg.action)
    (BottScalarCycle.spinorSpace (G := G) (Coord κ) (point κ) (norm_point κ))
    (EuclideanSpace.single i 1) (by
      change ‖(EuclideanSpace.single i 1 : Coord κ)‖ = 1
      simp) w z
  refine h.trans ?_
  change ⟪(EuclideanSpace.single i 1 : Coord κ), w⟫_ℝ • (show Y.alg.carrier from z) = w i • z
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

theorem inner_tm_ann (i : κ) (l : Y.alg.carrier) (y : (thilb Y κ).V) :
    (thilb Y κ).inner (tm Y κ (EuclideanSpace.single i 1) l) y = star l * ann Y i y :=
  HilbertTensor.create_adjoint (selfEquivariantModule Y.alg.action)
    (BottScalarCycle.spinorSpace (G := G) (Coord κ) (point κ) (norm_point κ))
    (EuclideanSpace.single i 1) (by
      change ‖(EuclideanSpace.single i 1 : Coord κ)‖ = 1
      simp) l y

omit [DecidableEq κ] [Nonempty κ] in
theorem dense_tm : Dense (Submodule.span ℝ (range fun p : Coord κ × Y.alg.carrier =>
    tm Y κ p.1 p.2) : Set (thilb Y κ).V) :=
  HilbertTensor.dense_span_tmul (Self Y) (Coord κ)

omit [DecidableEq κ] [Nonempty κ] in
theorem ext_dense {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : (thilb Y κ).V →L[ℝ] W} (h : ∀ w z, f (tm Y κ w z) = g (tm Y κ w z)) : f = g :=
  ContinuousLinearMap.ext_on dense_tm (by
    rintro _ ⟨⟨w, z⟩, rfl⟩
    exact h w z)

end Ann


end Bost.KK.CliffordTower
