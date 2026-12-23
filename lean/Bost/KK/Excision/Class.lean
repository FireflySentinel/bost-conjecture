module

public import Bost.KK.Excision.Module
public import Bost.KK.Excision.Arc
public import Bost.KK.Excision.Family

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory Filter Topology
open scoped CStarAlgebra Matrix.Norms.L2Operator unitInterval

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford MeyerNest.KKCone
  Family

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local instance classOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance classStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance classCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance classStarRing : StarRing (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

def level (x : openCube 8) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (2 - first x)

theorem continuous_level : Continuous level :=
  continuous_projIcc.comp (continuous_const.sub continuous_first)

def pairHom (x : openCube 8) :
    (obj p).alg.carrier →⋆ₙₐ[ℂ] A.alg.carrier × Q.alg.carrier :=
  NonUnitalStarAlgHom.prod (MeyerNest.KKCone.proj p).toHom
    (MeyerNest.KKCone.eval p (level x)).toHom

def rep : Rep (B := J) (C := obj p) E.dilation where
  φ x := E.core.rep.comp (pairHom (p := p) x)
  continuous c := by
    have h : Continuous E.core.rep :=
      AddMonoidHomClass.continuous_of_bound E.core.rep 1 fun d => by
        rw [one_mul]
        exact E.core.norm_rep_le d
    exact h.comp (continuous_const.prodMk ((MeyerNest.KKCone.eval_continuous p c).comp
      continuous_level))
  norm_le x c := (E.core.norm_rep_le _).trans
    (max_le ((MeyerNest.KKCone.proj p).norm_le c) ((MeyerNest.KKCone.eval p _).norm_le c))
  equivariant x g c n := by
    change E.core.actCLM E.actions g ((E.core.rep (pairHom x c)).val n) =
      (E.core.rep (pairHom x ((obj p).alg.action g c))).val (E.core.actCLM E.actions g n)
    have h1 : pairHom x c = ((MeyerNest.KKCone.proj p).toHom c,
        (MeyerNest.KKCone.eval p (level x)).toHom c) := rfl
    rw [h1, E.core.rep_actCLM]
    refine congrArg (fun d => (E.core.rep d).val (E.core.actCLM E.actions g n)) ?_
    exact Prod.ext ((MeyerNest.KKCone.proj p).equivariant g c).symm
      ((MeyerNest.KKCone.eval p _).equivariant g c).symm

def clifford (x : openCube 8) : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  matrixAmp E.dilation (cliffLinear ℂ (tail x))

def unit₀ : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  matrixAmp E.dilation (C ℂ 0)

theorem unit_sq : E.unit₀ * E.unit₀ = 1 := by rw [unit₀, ← map_mul, C_square, map_one]

theorem clifford_sq (x : openCube 8) :
    E.clifford x * E.clifford x = (radiusSq (tail x) : ℂ) • 1 := by
  rw [clifford, ← map_mul, cliffLinear_square, map_smul, map_one]
  rfl

theorem anticomm (x : openCube 8) : E.unit₀ * E.clifford x + E.clifford x * E.unit₀ = 0 := by
  rw [unit₀, clifford, ← map_mul, ← map_mul, ← map_add,
    cliffLinear_tail_anticomm _ (tail_zero x), map_zero]

theorem symm_actCLM (t : ℝ) (g : G) (v : E.dilation.hilbert.V) :
    E.core.actCLM E.actions g (E.core.symm t v) =
      E.core.symm t (E.core.actCLM E.actions g v) := by
  have hW (j : J.alg.carrier) : E.core.actCLM E.actions g (E.core.isoW t j) =
      E.core.isoW t (J.alg.action g j) := by
    simp only [Core.isoW, _root_.add_apply, _root_.smul_apply, map_add, map_smul,
      Core.actCLM_incJ, Core.actCLM_incH]
    rfl
  have ha : E.core.adjW t (E.core.actCLM E.actions g v) = J.alg.action g (E.core.adjW t v) := by
    simp only [Core.adjW, _root_.add_apply, _root_.smul_apply, Core.adjJ_actCLM,
      Core.adjH_actCLM]
    change (Core.coef (-t) : ℂ) • J.alg.action g (E.core.adjJ v) +
      (Core.coef t : ℂ) • J.alg.action g (E.core.adjH v) =
      J.alg.action g ((Core.coef (-t) : ℂ) • E.core.adjJ v + (Core.coef t : ℂ) • E.core.adjH v)
    have hs (r : ℂ) (j : J.alg.carrier) : J.alg.action g (r • j) = r • J.alg.action g j :=
      J.alg.action.smul_toMonoidHom g r j
    rw [map_add, hs, hs]
  change E.core.actCLM E.actions g (v - (2 : ℂ) • E.core.isoW t (E.core.adjW t v)) =
    E.core.actCLM E.actions g v -
      (2 : ℂ) • E.core.isoW t (E.core.adjW t (E.core.actCLM E.actions g v))
  rw [map_sub, map_smul, hW, ha]

def sign (x : openCube 8) : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  coeff E.dilation (E.core.symmAdj (clampFirst x))

theorem sign_sq (x : openCube 8) : E.sign x * E.sign x = 1 := by
  have h : E.core.symmAdj (clampFirst x) * E.core.symmAdj (clampFirst x) = 1 :=
    Subtype.ext (ContinuousLinearMap.ext fun v =>
      E.core.symm_symm (clampFirst_mem x).1 (clampFirst_mem x).2 v)
  rw [sign, ← map_mul, h, map_one]

theorem sign_star (x : openCube 8) : star (E.sign x) = E.sign x := by
  have h : star (E.core.symmAdj (clampFirst x)) = E.core.symmAdj (clampFirst x) :=
    Subtype.ext ((E.core.module.isAdjoint_star (E.core.symmAdj (clampFirst x))).unique
      (E.core.inner_symm (clampFirst x)))
  rw [sign, ← map_star, h]

theorem sign_unit (x : openCube 8) : E.unit₀ * E.sign x = E.sign x * E.unit₀ :=
  matrix_coeff E.dilation _ _

theorem sign_clifford (x y : openCube 8) : E.clifford y * E.sign x = E.sign x * E.clifford y :=
  matrix_coeff E.dilation _ _

def total (x : openCube 8) : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  (scale x : ℂ) • (E.sign x * E.unit₀ + E.clifford x)

theorem total_sq (x : openCube 8) : E.total x * E.total x = 1 := by
  have h1 : (E.sign x * E.unit₀) * (E.sign x * E.unit₀) = 1 := by
    rw [mul_assoc, ← mul_assoc E.unit₀, E.sign_unit, mul_assoc (E.sign x), E.unit_sq, mul_one,
      E.sign_sq]
  have h2 : (E.sign x * E.unit₀) * E.clifford x + E.clifford x * (E.sign x * E.unit₀) = 0 := by
    rw [← mul_assoc (E.clifford x), E.sign_clifford, mul_assoc, mul_assoc, ← mul_add,
      E.anticomm, mul_zero]
  have h3 : (E.sign x * E.unit₀ + E.clifford x) * (E.sign x * E.unit₀ + E.clifford x) =
      ((1 + radiusSq (tail x) : ℝ) : ℂ) • 1 := by
    have h4 : (E.sign x * E.unit₀ + E.clifford x) * (E.sign x * E.unit₀ + E.clifford x) =
        (E.sign x * E.unit₀) * (E.sign x * E.unit₀) + ((E.sign x * E.unit₀) * E.clifford x +
          E.clifford x * (E.sign x * E.unit₀)) + E.clifford x * E.clifford x := by
      rw [add_mul, mul_add, mul_add]
      abel
    rw [h4, h1, h2, E.clifford_sq, add_zero, Complex.ofReal_add, Complex.ofReal_one, add_smul,
      one_smul]
  rw [total, smul_mul_smul_comm, h3, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    scale_sq, Complex.ofReal_one, one_smul]

theorem total_star (x : openCube 8) : star (E.total x) = E.total x := by
  have h1 : star E.unit₀ = E.unit₀ := by rw [unit₀, ← map_star, C_star]
  have h2 : star (E.clifford x) = E.clifford x := by rw [clifford, ← map_star, cliffLinear_star]
  rw [total, star_smul, star_add, star_mul, h1, h2, E.sign_star, E.sign_unit, Complex.star_def,
    Complex.conj_ofReal]

theorem continuous_total : Continuous E.total := by
  have hs : Continuous fun x => E.core.symmAdj (clampFirst x) :=
    (E.core.continuous_symm.comp continuous_clampFirst).subtype_mk _
  have hc : Continuous (coeff E.dilation) :=
    AddMonoidHomClass.continuous_of_bound (coeff E.dilation) 1 fun T => by
      rw [one_mul]
      exact coeff_norm_le _ T
  have hm : Continuous fun x => E.clifford x :=
    (matrixAmp_continuous E.dilation).comp (continuous_cliffLinear.comp continuous_tail)
  exact (Complex.continuous_ofReal.comp continuous_scale).smul
    (((hc.comp hs).mul continuous_const).add hm)

def operatorFamily : Op (B := J) E.dilation where
  F := E.total
  continuous := E.continuous_total
  norm_le x := by
    let _ : CStarRing (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
        (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
      BottTensor.adjointableCStarRing _
    have h : ‖E.total x‖ * ‖E.total x‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, E.total_star, E.total_sq]
      exact ContinuousLinearMap.norm_id_le
    exact le_of_sq_le_sq (by rw [pow_two, one_pow]; exact h) zero_le_one
  selfAdjoint := E.total_star
  odd x := by
    have h1 : matrixAmp E.dilation (parity ℂ) * E.unit₀ =
        -(E.unit₀ * matrixAmp E.dilation (parity ℂ)) := by
      rw [unit₀, ← map_mul, ← map_mul, ← map_neg, parity_C]
    have h2 : matrixAmp E.dilation (parity ℂ) * E.clifford x =
        -(E.clifford x * matrixAmp E.dilation (parity ℂ)) := by
      rw [clifford, ← map_mul, ← map_mul, ← map_neg, parity_cliffLinear]
    have h3 : matrixAmp E.dilation (parity ℂ) * E.sign x =
        E.sign x * matrixAmp E.dilation (parity ℂ) := matrix_coeff E.dilation _ _
    rw [total, mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_add, add_mul, ← mul_assoc, h3,
      mul_assoc, h1, h2, mul_neg, mul_assoc, neg_add]
  equivariant x g w := by
    have h1 (v) : (tensorN E.dilation).act g ((E.sign x).val v) =
        (E.sign x).val ((tensorN E.dilation).act g v) :=
      act_coeff E.dilation g (E.core.symmAdj (clampFirst x)) (E.core.symmAdj (clampFirst x))
        (E.symm_actCLM (clampFirst x) g) v
    change (tensorN E.dilation).act g ((scale x : ℂ) •
      ((E.sign x).val (E.unit₀.val w) + (E.clifford x).val w)) =
      (scale x : ℂ) • ((E.sign x).val (E.unit₀.val ((tensorN E.dilation).act g w)) +
        (E.clifford x).val ((tensorN E.dilation).act g w))
    rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_add, h1, unit₀, clifford,
      act_matrix, act_matrix]

end Bost.KK.Excision.SemiSplit
