module

public import Bost.KK.Excision.Rho

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory Filter Topology
open scoped CStarAlgebra Matrix.Norms.L2Operator unitInterval

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford Family

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local instance diagonalOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance diagonalStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance diagonalCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance diagonalStarRing : StarRing (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

def blockSymm (t : ℝ) : E.dilation.hilbert.adjointable :=
  (((1 + t) / 2 : ℝ) : ℂ) • E.core.symmAdj 1 + (((1 - t) / 2 : ℝ) : ℂ) • E.core.symmAdj (-1)

theorem blockSymm_val (t : ℝ) : (E.blockSymm t).val =
    (((1 + t) / 2 : ℝ) : ℂ) • E.core.symm 1 + (((1 - t) / 2 : ℝ) : ℂ) • E.core.symm (-1) := rfl

theorem blockSymm_one : E.blockSymm 1 = E.core.symmAdj 1 := by
  rw [blockSymm, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, show ((1 : ℝ) - 1) / 2 = 0 by norm_num,
    Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]

theorem blockSymm_neg_one : E.blockSymm (-1) = E.core.symmAdj (-1) := by
  rw [blockSymm, show ((1 : ℝ) + -1) / 2 = 0 by norm_num,
    show ((1 : ℝ) - -1) / 2 = 1 by norm_num, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
    zero_smul, zero_add]

theorem symmAdj_star (t : ℝ) : star (E.core.symmAdj t) = E.core.symmAdj t :=
  Subtype.ext ((E.core.module.isAdjoint_star (E.core.symmAdj t)).unique (E.core.inner_symm t))

theorem blockSymm_star (t : ℝ) : star (E.blockSymm t) = E.blockSymm t := by
  rw [blockSymm, star_add, star_smul, star_smul, symmAdj_star, symmAdj_star, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]

theorem norm_blockSymm_le {t : ℝ} (h₁ : -1 ≤ t) (h₂ : t ≤ 1) : ‖E.blockSymm t‖ ≤ 1 := by
  have hp : ‖E.core.symmAdj 1‖ ≤ 1 := E.core.norm_symm_le (by norm_num) le_rfl
  have hm : ‖E.core.symmAdj (-1)‖ ≤ 1 := E.core.norm_symm_le le_rfl (by norm_num)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  calc _ ≤ (1 + t) / 2 * 1 + (1 - t) / 2 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp (by linarith))
          (mul_le_mul_of_nonneg_left hm (by linarith))
    _ = 1 := by ring

theorem continuous_blockSymm : Continuous E.blockSymm := by
  have h1 : Continuous fun t : ℝ => (((1 + t) / 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have h2 : Continuous fun t : ℝ => (((1 - t) / 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  exact (h1.smul continuous_const).add (h2.smul continuous_const)

theorem blockSymm_actCLM (t : ℝ) (g : G) (v : E.dilation.hilbert.V) :
    E.core.actCLM E.actions g ((E.blockSymm t).val v) =
      (E.blockSymm t).val (E.core.actCLM E.actions g v) := by
  change E.core.actCLM E.actions g ((((1 + t) / 2 : ℝ) : ℂ) • E.core.symm 1 v +
      (((1 - t) / 2 : ℝ) : ℂ) • E.core.symm (-1) v) =
    (((1 + t) / 2 : ℝ) : ℂ) • E.core.symm 1 (E.core.actCLM E.actions g v) +
      (((1 - t) / 2 : ℝ) : ℂ) • E.core.symm (-1) (E.core.actCLM E.actions g v)
  rw [map_add, map_smul, map_smul, E.symm_actCLM, E.symm_actCLM]

theorem blockSymm_incJ (t : ℝ) (n : J.alg.carrier) :
    (E.blockSymm t).val (E.core.incJ n) = (t : ℂ) • E.core.incJ n := by
  have h1 : E.core.symm 1 (E.core.incJ n) = E.core.incJ n := by
    have h : E.core.adjW 1 (E.core.incJ n) = 0 := by
      have h0 : Core.coef (-1) = 0 := by
        rw [Core.coef, show ((1 : ℝ) + -1) / 2 = 0 by ring, Real.sqrt_zero]
      rw [Core.adjW, h0, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        Core.adjH_incJ, Complex.ofReal_zero, zero_smul, smul_zero, add_zero]
    rw [Core.symm_apply]
    change _ - (2 : ℂ) • E.core.isoW 1 (E.core.adjW 1 (E.core.incJ n)) = _
    rw [h, map_zero, smul_zero, sub_zero]
  have h2 : E.core.symm (-1) (E.core.incJ n) = -E.core.incJ n := by
    have h0 : Core.coef (-1) = 0 := by
      rw [Core.coef, show ((1 : ℝ) + -1) / 2 = 0 by ring, Real.sqrt_zero]
    have h11 : Core.coef (- -1) = 1 := by
      rw [Core.coef, neg_neg, show ((1 : ℝ) + 1) / 2 = 1 by ring, Real.sqrt_one]
    have h : E.core.isoW (-1) (E.core.adjW (-1) (E.core.incJ n)) = E.core.incJ n := by
      simp only [Core.isoW, Core.adjW, h0, h11, Core.adjJ_incJ, Complex.ofReal_zero,
        Complex.ofReal_one, zero_smul, one_smul, add_zero]
    rw [Core.symm_apply]
    change _ - (2 : ℂ) • E.core.isoW (-1) (E.core.adjW (-1) (E.core.incJ n)) = _
    rw [h]
    module
  change (((1 + t) / 2 : ℝ) : ℂ) • E.core.symm 1 (E.core.incJ n) +
    (((1 - t) / 2 : ℝ) : ℂ) • E.core.symm (-1) (E.core.incJ n) = _
  rw [h1, h2, smul_neg, ← sub_eq_add_neg, ← sub_smul, ← Complex.ofReal_sub,
    show (1 + t) / 2 - (1 - t) / 2 = t by ring]

def idealRep (a : J.alg.carrier) : E.dilation.hilbert.adjointable := E.core.rep (i.toHom a, 0)

theorem idealRep_val (a : J.alg.carrier) : (E.idealRep a).val =
    E.core.incJ.comp ((ContinuousLinearMap.mul ℂ J.alg.carrier a).comp E.core.adjJ) :=
  E.core.rep_ideal a

theorem blockSymm_idealRep (t : ℝ) (a : J.alg.carrier) :
    E.blockSymm t * E.idealRep a = E.idealRep a * E.blockSymm t := by
  have hl : (E.core.symm (-1)).comp (E.idealRep a).val =
      (E.idealRep a).val.comp (E.core.symm (-1)) := E.core.symm_commute_left (i.toHom a, 0)
  have hr : (E.core.symm 1).comp (E.idealRep a).val =
      (E.idealRep a).val.comp (E.core.symm 1) := E.core.symm_commute_right (i.toHom a)
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  have h1 := DFunLike.congr_fun hr v
  have h2 := DFunLike.congr_fun hl v
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  change (((1 + t) / 2 : ℝ) : ℂ) • E.core.symm 1 ((E.idealRep a).val v) +
      (((1 - t) / 2 : ℝ) : ℂ) • E.core.symm (-1) ((E.idealRep a).val v) =
    (E.idealRep a).val ((((1 + t) / 2 : ℝ) : ℂ) • E.core.symm 1 v +
      (((1 - t) / 2 : ℝ) : ℂ) • E.core.symm (-1) v)
  rw [map_add, map_smul, map_smul, h1, h2]

theorem idealRep_compact (a : J.alg.carrier) :
    (E.idealRep a).val ∈ E.dilation.hilbert.compactOperators := by
  rw [idealRep_val, ← ContinuousLinearMap.comp_assoc]
  refine E.core.comp_mem_compact _ E.core.incJ _ (fun j k => ?_) (E.core.small_comp_mul _ _)
    E.core.inner_incJ
  change E.core.incJ (a * (j * k)) = E.core.module.right k (E.core.incJ (a * j))
  rw [E.core.right_incJ, mul_assoc]

theorem blockSymm_sub_compact {t : ℝ} (h₂ : t ≤ 1) (a : J.alg.carrier) :
    ((E.blockSymm t).val - E.core.symm t).comp (E.idealRep a).val ∈
      E.dilation.hilbert.compactOperators := by
  have hm : (E.core.incH.comp (ContinuousLinearMap.mul ℂ J.alg.carrier a)).comp E.core.adjJ ∈
      E.core.module.compactOperators := by
    refine E.core.comp_mem_compact _ E.core.incJ _ (fun j k => ?_) (E.core.small_comp_mul _ _)
      E.core.inner_incJ
    change E.core.incH (a * (j * k)) = E.core.module.right k (E.core.incH (a * j))
    rw [E.core.right_incH, mul_assoc]
  have he : ((E.blockSymm t).val - E.core.symm t).comp (E.idealRep a).val =
      (((2 * (Core.coef (-t) * Core.coef t) : ℝ)) : ℂ) •
        ((E.core.incH.comp (ContinuousLinearMap.mul ℂ J.alg.carrier a)).comp E.core.adjJ) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : (E.idealRep a).val v = E.core.incJ (a * E.core.adjJ v) := by
      rw [idealRep_val]
      rfl
    rw [ContinuousLinearMap.comp_apply, _root_.sub_apply, hv, blockSymm_incJ, Core.symm_apply]
    change (t : ℂ) • E.core.incJ (a * E.core.adjJ v) - (E.core.incJ (a * E.core.adjJ v) -
      (2 : ℂ) • E.core.isoW t (E.core.adjW t (E.core.incJ (a * E.core.adjJ v)))) =
      ((2 * (Core.coef (-t) * Core.coef t) : ℝ) : ℂ) • E.core.incH (a * E.core.adjJ v)
    have hW : E.core.isoW t (E.core.adjW t (E.core.incJ (a * E.core.adjJ v))) =
        ((Core.coef (-t) ^ 2 : ℝ) : ℂ) • E.core.incJ (a * E.core.adjJ v) +
          ((Core.coef (-t) * Core.coef t : ℝ) : ℂ) • E.core.incH (a * E.core.adjJ v) := by
      simp only [Core.isoW, Core.adjW, _root_.add_apply, _root_.smul_apply, Core.adjJ_incJ,
        Core.adjH_incJ, smul_zero, add_zero, map_smul, Complex.ofReal_mul, pow_two]
      module
    rw [hW, Core.coef_sq (by linarith : -1 ≤ -t)]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    module
  rw [he]
  exact E.core.module.compactOperators.smul_mem _ hm

def diagonalTotal (x : openCube 8) : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  (scale x : ℂ) • (coeff E.dilation (E.blockSymm (clampFirst x)) * E.unit₀ + E.clifford x)

theorem continuous_diagonalTotal : Continuous E.diagonalTotal := by
  have hc : Continuous (coeff E.dilation) :=
    AddMonoidHomClass.continuous_of_bound (coeff E.dilation) 1 fun T => by
      rw [one_mul]
      exact coeff_norm_le _ T
  have hm : Continuous fun x => E.clifford x :=
    (matrixAmp_continuous E.dilation).comp (continuous_cliffLinear.comp continuous_tail)
  exact (Complex.continuous_ofReal.comp continuous_scale).smul
    (((hc.comp (E.continuous_blockSymm.comp continuous_clampFirst)).mul continuous_const).add hm)

theorem diagonalTotal_star (x : openCube 8) : star (E.diagonalTotal x) = E.diagonalTotal x := by
  have h1 : star E.unit₀ = E.unit₀ := by rw [unit₀, ← map_star, C_star]
  have h2 : star (E.clifford x) = E.clifford x := by rw [clifford, ← map_star, cliffLinear_star]
  have h3 : star (coeff E.dilation (E.blockSymm (clampFirst x))) =
      coeff E.dilation (E.blockSymm (clampFirst x)) := by
    rw [← map_star, blockSymm_star]
  have h4 : E.unit₀ * coeff E.dilation (E.blockSymm (clampFirst x)) =
      coeff E.dilation (E.blockSymm (clampFirst x)) * E.unit₀ := matrix_coeff E.dilation _ _
  rw [diagonalTotal, star_smul, star_add, star_mul, h1, h2, h3, h4, Complex.star_def,
    Complex.conj_ofReal]

theorem diagonalTotal_sq (x : openCube 8) : E.diagonalTotal x * E.diagonalTotal x =
    ((scale x * scale x : ℝ) : ℂ) •
      (coeff E.dilation (E.blockSymm (clampFirst x) * E.blockSymm (clampFirst x)) +
        (radiusSq (tail x) : ℂ) • 1) := by
  set S := coeff E.dilation (E.blockSymm (clampFirst x)) with hS
  have h4 : E.unit₀ * S = S * E.unit₀ := matrix_coeff E.dilation _ _
  have h5 : E.clifford x * S = S * E.clifford x := matrix_coeff E.dilation _ _
  have h1 : (S * E.unit₀) * (S * E.unit₀) = S * S := by
    rw [mul_assoc, ← mul_assoc E.unit₀, h4, mul_assoc S, E.unit_sq, mul_one]
  have h2 : (S * E.unit₀) * E.clifford x + E.clifford x * (S * E.unit₀) = 0 := by
    rw [← mul_assoc (E.clifford x), h5, mul_assoc, mul_assoc, ← mul_add, E.anticomm, mul_zero]
  have h3 : (S * E.unit₀ + E.clifford x) * (S * E.unit₀ + E.clifford x) =
      (S * E.unit₀) * (S * E.unit₀) + ((S * E.unit₀) * E.clifford x +
        E.clifford x * (S * E.unit₀)) + E.clifford x * E.clifford x := by
    rw [add_mul, mul_add, mul_add]
    abel
  have h6 : coeff E.dilation (E.blockSymm (clampFirst x) * E.blockSymm (clampFirst x)) = S * S :=
    map_mul (coeff E.dilation) _ _
  rw [diagonalTotal, ← hS, smul_mul_smul_comm, h3, h1, h2, E.clifford_sq, add_zero, h6,
    ← Complex.ofReal_mul]

theorem diagonalTotal_norm_le (x : openCube 8) : ‖E.diagonalTotal x‖ ≤ 1 := by
  let _ : CStarRing (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
      (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable := BottTensor.adjointableCStarRing _
  have hr := radiusSq_nonneg (tail x)
  have hR : ‖E.blockSymm (clampFirst x)‖ ≤ 1 :=
    E.norm_blockSymm_le (clampFirst_mem x).1 (clampFirst_mem x).2
  have h1 : ‖coeff E.dilation (E.blockSymm (clampFirst x) * E.blockSymm (clampFirst x))‖ ≤ 1 :=
    (coeff_norm_le E.dilation _).trans ((norm_mul_le _ _).trans
      ((mul_le_mul hR hR (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have h2 : ‖(radiusSq (tail x) : ℂ) • (1 : (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
      (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable)‖ ≤ radiusSq (tail x) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr ContinuousLinearMap.norm_id_le
  have h : ‖E.diagonalTotal x‖ * ‖E.diagonalTotal x‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, E.diagonalTotal_star, E.diagonalTotal_sq, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
      (mul_self_nonneg _)).trans_eq ?_
    exact scale_sq x
  exact le_of_sq_le_sq (by rw [pow_two, one_pow]; exact h) zero_le_one

theorem act_total (r : ℝ) (T : E.dilation.hilbert.adjointable) {g : G}
    (hT : ∀ n, E.dilation.act g (T.val n) = T.val (E.dilation.act g n))
    (M : BottClifford.Mat ℂ) (w) :
    (tensorN E.dilation).act g (((r : ℂ) •
      (coeff E.dilation T * E.unit₀ + matrixAmp E.dilation M)).val w) =
      ((r : ℂ) • (coeff E.dilation T * E.unit₀ + matrixAmp E.dilation M)).val
        ((tensorN E.dilation).act g w) := by
  change (tensorN E.dilation).act g ((r : ℂ) •
      ((coeff E.dilation T).val (E.unit₀.val w) + (matrixAmp E.dilation M).val w)) =
    (r : ℂ) • ((coeff E.dilation T).val (E.unit₀.val ((tensorN E.dilation).act g w)) +
      (matrixAmp E.dilation M).val ((tensorN E.dilation).act g w))
  rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_add,
    act_coeff E.dilation g T T hT, unit₀, act_matrix, act_matrix]

def diagonalFamily : Op (B := J) E.dilation where
  F := E.diagonalTotal
  continuous := E.continuous_diagonalTotal
  norm_le := E.diagonalTotal_norm_le
  selfAdjoint := E.diagonalTotal_star
  odd x := by
    have h1 : matrixAmp E.dilation (parity ℂ) * E.unit₀ =
        -(E.unit₀ * matrixAmp E.dilation (parity ℂ)) := by
      rw [unit₀, ← map_mul, ← map_mul, ← map_neg, parity_C]
    have h2 : matrixAmp E.dilation (parity ℂ) * E.clifford x =
        -(E.clifford x * matrixAmp E.dilation (parity ℂ)) := by
      rw [clifford, ← map_mul, ← map_mul, ← map_neg, parity_cliffLinear]
    have h3 : matrixAmp E.dilation (parity ℂ) * coeff E.dilation (E.blockSymm (clampFirst x)) =
        coeff E.dilation (E.blockSymm (clampFirst x)) * matrixAmp E.dilation (parity ℂ) :=
      matrix_coeff E.dilation _ _
    rw [diagonalTotal, mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_add, add_mul, ← mul_assoc,
      h3, mul_assoc, h1, h2, mul_neg, mul_assoc, neg_add]
  equivariant x g w := E.act_total (scale x) (E.blockSymm (clampFirst x))
    (E.blockSymm_actCLM (clampFirst x) g) (cliffLinear ℂ (tail x)) w

theorem diagonal_commute (x : openCube 8) (a : J.alg.carrier) :
    E.diagonalTotal x * coeff E.dilation (E.idealRep a) =
      coeff E.dilation (E.idealRep a) * E.diagonalTotal x := by
  have h1 : E.unit₀ * coeff E.dilation (E.idealRep a) =
      coeff E.dilation (E.idealRep a) * E.unit₀ := matrix_coeff E.dilation _ _
  have h2 : E.clifford x * coeff E.dilation (E.idealRep a) =
      coeff E.dilation (E.idealRep a) * E.clifford x := matrix_coeff E.dilation _ _
  have h3 : coeff E.dilation (E.blockSymm (clampFirst x)) * coeff E.dilation (E.idealRep a) =
      coeff E.dilation (E.idealRep a) * coeff E.dilation (E.blockSymm (clampFirst x)) := by
    rw [← map_mul, ← map_mul, blockSymm_idealRep]
  rw [diagonalTotal, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h2, mul_assoc, h1,
    ← mul_assoc, h3, mul_assoc]

end Bost.KK.Excision.SemiSplit
