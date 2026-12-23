module

public import Bost.KK.Bott11.ComplexBott
public import Bost.KK.Descent.Factorization.PushProduct
public import Bost.KK.BottProductSections
public import Bost.Amenable.Asymptotic.ScalarCycle
public import Bost.Amenable.Asymptotic.EvenKK

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex ContinuousLinearMap
open scoped ZeroAtInfty Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex Criterion.Universal
open Bost.Asymptotic Factorization.Kernel

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (G : Type v) [Group G] [TopologicalSpace G]

abbrev cplxUnit : Obj.{u} ℂ G := KK.Obj.unit

abbrev plane2 : Obj.{u} ℂ G := (cplxUnit.{u} G).susp.susp

abbrev Square := openCube 1 × openCube 1

abbrev PlaneB : Type u := (plane2.{u} G).alg.carrier

local instance plane2Fact : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

def upValue (z : ℂ) : (cplxUnit.{u} G).alg.carrier := ULift.up z

def downValue (z : (cplxUnit.{u} G).alg.carrier) : ℂ := ULift.down z

theorem isometry_upValue : Isometry (upValue.{u} G) := Isometry.of_dist_eq fun _ _ => rfl

theorem isometry_downValue : Isometry (downValue.{u} G) := Isometry.of_dist_eq fun _ _ => rfl

def ofSquare (f : C₀(Square, ℂ)) : PlaneB.{u} G :=
  BottCube.curryC0
    { toFun := fun p => upValue G (f p)
      continuous_toFun := (isometry_upValue G).continuous.comp f.continuous
      zero_at_infty' :=
        ((isometry_upValue G).continuous.tendsto (0 : ℂ)).comp
          (show Tendsto f (cocompact Square) (𝓝 0) from f.zero_at_infty') }

def squareValue (b : PlaneB.{u} G) (p : Square) : ℂ :=
  downValue G ((show C₀(openCube 1, C₀(openCube 1, (cplxUnit.{u} G).alg.carrier)) from b) p.1 p.2)

theorem squareValue_ofSquare (f : C₀(Square, ℂ)) (p : Square) :
    squareValue G (ofSquare G f) p = f p := rfl

theorem squareValue_ext {b c : PlaneB.{u} G} (h : ∀ p, squareValue G b p = squareValue G c p) : b = c :=
  ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y =>
    ULift.down_injective (h (x, y))

theorem squareValue_continuous (b : PlaneB.{u} G) : Continuous (squareValue G b) :=
  (isometry_downValue G).continuous.comp (BottCube.uncurryC0
    (show C₀(openCube 1, C₀(openCube 1, (cplxUnit.{u} G).alg.carrier)) from b)).continuous

theorem squareValue_tendsto (b : PlaneB.{u} G) :
    Tendsto (squareValue G b) (cocompact Square) (𝓝 0) := by
  exact ((isometry_downValue.{u} G).continuous.tendsto 0).comp
    (show Tendsto (BottCube.uncurryC0
        (show C₀(openCube 1, C₀(openCube 1, (cplxUnit.{u} G).alg.carrier)) from b))
      (cocompact Square) (𝓝 0) from (BottCube.uncurryC0
        (show C₀(openCube 1, C₀(openCube 1, (cplxUnit.{u} G).alg.carrier)) from b)).zero_at_infty')

def squareC0 (b : PlaneB.{u} G) : C₀(Square, ℂ) :=
  ⟨⟨squareValue G b, squareValue_continuous G b⟩, squareValue_tendsto G b⟩

theorem norm_le_of_squareValue {b : PlaneB.{u} G} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p, ‖squareValue G b p‖ ≤ C) : ‖b‖ ≤ C := by
  refine (BoundedContinuousFunction.norm_le hC).mpr fun x => ?_
  refine (BoundedContinuousFunction.norm_le hC).mpr fun y => ?_
  exact h (x, y)

theorem norm_squareValue_le (b : PlaneB.{u} G) (p : Square) : ‖squareValue G b p‖ ≤ ‖b‖ := by
  have h1 := (show C₀(openCube 1, C₀(openCube 1, (cplxUnit.{u} G).alg.carrier)) from
    b).toBCF.norm_coe_le_norm p.1
  have h2 := ((show C₀(openCube 1, C₀(openCube 1, (cplxUnit.{u} G).alg.carrier)) from
    b) p.1).toBCF.norm_coe_le_norm p.2
  exact h2.trans h1

structure Symbol where
  toFun : Square → ℂ
  continuous : Continuous toFun
  norm_le (p : Square) : ‖toFun p‖ ≤ 1

def Symbol.conjugate (g : Symbol) : Symbol where
  toFun p := star (g.toFun p)
  continuous := g.continuous.star
  norm_le p := (norm_star _).trans_le (g.norm_le p)

def symbolMul (g : Symbol) (b : PlaneB.{u} G) : PlaneB.{u} G :=
  ofSquare G
    ⟨⟨fun p => g.toFun p * squareValue G b p, g.continuous.mul (squareValue_continuous G b)⟩, by
      refine squeeze_zero_norm (fun p => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp
        (squareValue_tendsto G b))
      change ‖g.toFun p * squareValue G b p‖ ≤ ‖squareValue G b p‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (g.norm_le p)⟩

theorem squareValue_symbolMul (g : Symbol) (b : PlaneB.{u} G) (p : Square) :
    squareValue G (symbolMul G g b) p = g.toFun p * squareValue G b p := rfl

theorem squareValue_add (b c : PlaneB.{u} G) (p : Square) :
    squareValue G (b + c) p = squareValue G b p + squareValue G c p := rfl

theorem squareValue_smul (r : ℂ) (b : PlaneB.{u} G) (p : Square) :
    squareValue G (r • b) p = r * squareValue G b p := rfl

theorem squareValue_mul (b c : PlaneB.{u} G) (p : Square) :
    squareValue G (b * c) p = squareValue G b p * squareValue G c p := rfl

theorem squareValue_star (b : PlaneB.{u} G) (p : Square) :
    squareValue G (star b) p = star (squareValue G b p) := rfl

def symbolCLM (g : Symbol) : PlaneB.{u} G →L[ℂ] PlaneB.{u} G :=
  LinearMap.mkContinuous
    { toFun := symbolMul G g
      map_add' := fun b c => squareValue_ext G fun p => by
        rw [squareValue_add, squareValue_symbolMul, squareValue_symbolMul, squareValue_symbolMul,
          squareValue_add, mul_add]
      map_smul' := fun r b => squareValue_ext G fun p => by
        rw [RingHom.id_apply, squareValue_smul, squareValue_symbolMul, squareValue_symbolMul,
          squareValue_smul, mul_left_comm] } 1
    (fun b => by
      rw [one_mul]
      refine norm_le_of_squareValue G (norm_nonneg _) fun p => ?_
      change ‖g.toFun p * squareValue G b p‖ ≤ ‖b‖
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (g.norm_le p)).trans
        (norm_squareValue_le G b p))

def unitModule : HilbertObj (plane2.{u} G) where
  module := selfEquivariantModule (plane2.{u} G).alg.action
  continuous := ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit
    (self := (plane2.{u} G).continuous) x⟩
  separable := (plane2.{u} G).admissible.2.2

theorem symbolCLM_isAdjoint (g : Symbol) :
    (unitModule.{u} G).module.hilbert.IsAdjoint (symbolCLM G g) (symbolCLM G g.conjugate) := by
  intro b c
  change star (symbolMul G g b) * (show PlaneB.{u} G from c) =
    star (show PlaneB.{u} G from b) * symbolMul G g.conjugate c
  refine squareValue_ext G fun p => ?_
  rw [squareValue_mul, squareValue_mul, squareValue_star, squareValue_star, squareValue_symbolMul,
    squareValue_symbolMul, star_mul]
  change star (squareValue G b p) * star (g.toFun p) * squareValue G c p =
    star (squareValue G b p) * (star (g.toFun p) * squareValue G c p)
  rw [mul_assoc]

def symbolOp (g : Symbol) : (unitModule.{u} G).module.hilbert.adjointable :=
  ⟨symbolCLM G g, symbolCLM G g.conjugate, symbolCLM_isAdjoint G g⟩

theorem symbolOp_star (g : Symbol) : star (symbolOp.{u} G g) = symbolOp G g.conjugate := by
  have : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) := plane2Fact G
  refine Subtype.ext (((unitModule.{u} G).module.hilbert.isAdjoint_star (symbolOp G g)).unique
    (symbolCLM_isAdjoint G g))

theorem plane2_action (g : G) (b : PlaneB.{u} G) : (plane2.{u} G).alg.action g b = b :=
  squareValue_ext G fun _ => rfl

def Unimodular (g : Symbol) : Prop :=
  Tendsto (fun p => 1 - ‖g.toFun p‖ ^ 2) (cocompact Square) (𝓝 0)

theorem symbol_defect_compact (g : Symbol) (h : Unimodular g)
    (T : (unitModule.{u} G).module.hilbert.adjointable)
    (hT : ∀ (b : PlaneB.{u} G) (p : Square), squareValue G (T.val b) p =
      ((‖g.toFun p‖ ^ 2 - 1 : ℝ) : ℂ) * squareValue G b p) :
    T.val ∈ (unitModule.{u} G).module.hilbert.compactOperators := by
  have hd : Tendsto (fun p => ((‖g.toFun p‖ ^ 2 - 1 : ℝ) : ℂ)) (cocompact Square) (𝓝 0) := by
    have h' := (Complex.continuous_ofReal.tendsto _).comp h.neg
    rw [neg_zero, ofReal_zero] at h'
    refine h'.congr fun p => ?_
    change ((-(1 - ‖g.toFun p‖ ^ 2) : ℝ) : ℂ) = _
    rw [neg_sub]
  let d : C₀(Square, ℂ) := ⟨⟨fun p => ((‖g.toFun p‖ ^ 2 - 1 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (((g.continuous.norm).pow 2).sub continuous_const)⟩, hd⟩
  have e : T.val = selfLeft (𝕜 := ℂ) (ofSquare.{u} G d) := by
    refine ContinuousLinearMap.ext fun b => ?_
    change T.val b = ofSquare G d * (show PlaneB.{u} G from b)
    refine squareValue_ext G fun p => ?_
    rw [hT, squareValue_mul, squareValue_ofSquare]
    rfl
  rw [e]
  exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike
    (plane2.{u} G).admissible.2.1 (ofSquare G d))

theorem symbolFredholm (g : Symbol) (h : Unimodular g) :
    ScalarFredholm (unitModule.{u} G) (symbolOp G g) := by
  have htr (k : G) : (unitModule.{u} G).module.translate k (symbolOp G g) = symbolOp G g := by
    refine Subtype.ext (ContinuousLinearMap.ext fun b => ?_)
    change (plane2.{u} G).alg.action k (symbolMul G g ((plane2.{u} G).alg.action k⁻¹ b)) =
      symbolMul G g b
    rw [plane2_action, plane2_action]
  refine ⟨?_, ?_, fun k => ?_, ?_⟩
  · refine symbol_defect_compact G g h _ fun b p => ?_
    rw [symbolOp_star]
    change squareValue G (symbolMul G g.conjugate (symbolMul G g b) - b) p = _
    have e : squareValue G (symbolMul G g.conjugate (symbolMul G g b) - b) p =
        star (g.toFun p) * (g.toFun p * squareValue G b p) - squareValue G b p := rfl
    rw [e, ← mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ (g.toFun p)), mul_conj',
      ofReal_sub, ofReal_one, ofReal_pow]
    ring
  · refine symbol_defect_compact G g h _ fun b p => ?_
    rw [symbolOp_star]
    change squareValue G (symbolMul G g (symbolMul G g.conjugate b) - b) p = _
    have e : squareValue G (symbolMul G g (symbolMul G g.conjugate b) - b) p =
        g.toFun p * (star (g.toFun p) * squareValue G b p) - squareValue G b p := rfl
    rw [e, ← mul_assoc, Complex.star_def, mul_conj', ofReal_sub, ofReal_one, ofReal_pow]
    ring
  · rw [htr, sub_self]
    exact Submodule.zero_mem _
  · have e : (fun k : G => multiplierAction (unitModule.{u} G).module k (symbolOp G g)) =
        fun _ => symbolOp G g := funext fun k => htr k
    rw [e]
    exact continuous_const

def wSymbol (Φ : Square ≃ₜ ℝ × ℝ) : Symbol where
  toFun p := star (bottFunction.toFun (Φ p))
  continuous := (bottFunction.continuous.comp Φ.continuous).star
  norm_le p := (norm_star _).trans_le (bottFunction.norm_le (Φ p))

theorem wSymbol_unimodular (Φ : Square ≃ₜ ℝ × ℝ) : Unimodular (wSymbol Φ) := by
  have hr : Tendsto radial (cocompact (ℝ × ℝ)) (𝓝 0) := by
    have hn : Tendsto (fun t : ℝ × ℝ => 1 + ‖t‖ ^ 2) (cocompact (ℝ × ℝ)) atTop :=
      tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
    refine squeeze_zero radial_nonneg (fun t => ?_) (tendsto_inv_atTop_zero.comp hn)
    refine inv_anti₀ (by positivity) ?_
    have hle : ‖t‖ ^ 2 ≤ t.1 ^ 2 + t.2 ^ 2 := by
      rw [Prod.norm_def]
      rcases max_cases ‖t.1‖ ‖t.2‖ with ⟨he, -⟩ | ⟨he, -⟩ <;>
        rw [he, Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg t.1, sq_nonneg t.2]
    linarith
  have h := hr.comp Φ.isClosedEmbedding.tendsto_cocompact
  refine h.congr fun p => ?_
  change radial (Φ p) = 1 - ‖star (bottFunction.toFun (Φ p))‖ ^ 2
  have e := bottFunction_conj_mul (Φ p)
  rw [mul_comm, mul_conj'] at e
  have e' : ‖bottFunction.toFun (Φ p)‖ ^ 2 = 1 - radial (Φ p) := by exact_mod_cast e
  rw [norm_star, e']
  ring

end Bost.KK.Bott11
