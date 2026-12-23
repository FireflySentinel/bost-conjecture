module

public import Bost.KK.Bott11.BottGenerators

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace Complex
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Bott11

universe u v

variable (G : Type v) [Group G] [TopologicalSpace G]

local instance planeMultiplierFact : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

def planeProduct (f : Square →ᵇ ℂ) (b : PlaneB.{u} G) : PlaneB.{u} G :=
  ofSquare G
    ⟨⟨fun p => f p * squareValue G b p, f.continuous.mul (squareValue_continuous G b)⟩, by
      refine squeeze_zero_norm (fun p => ?_)
        (show Tendsto (fun p => ‖f‖ * ‖squareValue G b p‖) (cocompact Square) (𝓝 0) by
          have h := (tendsto_zero_iff_norm_tendsto_zero.mp (squareValue_tendsto G b)).const_mul ‖f‖
          rwa [mul_zero] at h)
      change ‖f p * squareValue G b p‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm p) (norm_nonneg _)⟩

theorem squareValue_planeProduct (f : Square →ᵇ ℂ) (b : PlaneB.{u} G) (p : Square) :
    squareValue G (planeProduct G f b) p = f p * squareValue G b p := rfl

def planeCLM (f : Square →ᵇ ℂ) : PlaneB.{u} G →L[ℂ] PlaneB.{u} G :=
  LinearMap.mkContinuous
    { toFun := planeProduct G f
      map_add' := fun b c => squareValue_ext G fun p => by
        rw [squareValue_add, squareValue_planeProduct, squareValue_planeProduct,
          squareValue_planeProduct, squareValue_add, mul_add]
      map_smul' := fun r b => squareValue_ext G fun p => by
        rw [RingHom.id_apply, squareValue_smul, squareValue_planeProduct,
          squareValue_planeProduct, squareValue_smul, mul_left_comm] } ‖f‖
    fun b => norm_le_of_squareValue G (mul_nonneg (norm_nonneg f) (norm_nonneg b)) fun p => by
      change ‖f p * squareValue G b p‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm p) (norm_squareValue_le G b p) (norm_nonneg _)
        (norm_nonneg _)

theorem planeCLM_isAdjoint (f : Square →ᵇ ℂ) :
    (unitModule.{u} G).module.hilbert.IsAdjoint (planeCLM G f) (planeCLM G (star f)) := by
  intro b c
  refine squareValue_ext G fun p => ?_
  change star (f p * squareValue G b p) * squareValue G c p =
    star (squareValue G b p) * (star (f p) * squareValue G c p)
  rw [star_mul', mul_comm (star (f p)), mul_assoc]

def planeOp (f : Square →ᵇ ℂ) : (unitModule.{u} G).module.hilbert.adjointable :=
  ⟨planeCLM G f, planeCLM G (star f), planeCLM_isAdjoint G f⟩

theorem planeOp_apply (f : Square →ᵇ ℂ) (b : PlaneB.{u} G) (p : Square) :
    squareValue G ((planeOp G f).val b) p = f p * squareValue G b p := rfl

theorem planeOp_star (f : Square →ᵇ ℂ) : star (planeOp.{u} G f) = planeOp G (star f) := by
  refine Subtype.ext (((unitModule.{u} G).module.hilbert.isAdjoint_star (planeOp G f)).unique
    (planeCLM_isAdjoint G f))

def planeHom : (Square →ᵇ ℂ) →⋆ₐ[ℂ] (unitModule.{u} G).module.hilbert.adjointable where
  toFun := planeOp G
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun b => squareValue_ext G fun p =>
    one_mul (squareValue G b p))
  map_mul' f g := Subtype.ext (ContinuousLinearMap.ext fun b => squareValue_ext G fun p =>
    mul_assoc (f p) (g p) (squareValue G b p))
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun b => squareValue_ext G fun p =>
    zero_mul (squareValue G b p))
  map_add' f g := Subtype.ext (ContinuousLinearMap.ext fun b => squareValue_ext G fun p =>
    add_mul (f p) (g p) (squareValue G b p))
  commutes' _ := Subtype.ext (ContinuousLinearMap.ext fun _ => squareValue_ext G fun _ => rfl)
  map_star' f := (planeOp_star G f).symm

theorem planeOp_mem (f : Square →ᵇ ℂ) (hf : Tendsto f (cocompact Square) (𝓝 0)) :
    (planeOp.{u} G f).val ∈ (unitModule.{u} G).module.hilbert.compactOperators := by
  let d : C₀(Square, ℂ) := ⟨f.toContinuousMap, hf⟩
  have e : (planeOp G f).val = selfLeft (𝕜 := ℂ) (ofSquare.{u} G d) := by
    refine ContinuousLinearMap.ext fun b => ?_
    exact squareValue_ext G fun _ => rfl
  rw [e]
  exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike
    (plane2.{u} G).admissible.2.1 (ofSquare G d))

theorem translate_planeOp (g : G) (f : Square →ᵇ ℂ) :
    (unitModule.{u} G).module.translate g (planeOp G f) = planeOp G f := by
  refine Subtype.ext (ContinuousLinearMap.ext fun b => ?_)
  exact (plane2_action G g _).trans (congrArg (planeOp G f).val (plane2_action G g⁻¹ b))

end Bost.Asymptotic
