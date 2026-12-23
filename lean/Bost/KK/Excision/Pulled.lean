module

public import Bost.KK.Excision.Diagonal
public import Bost.KK.Excision.Perturb

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory Filter Topology
open scoped CStarAlgebra Matrix.Norms.L2Operator unitInterval

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford Family

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local instance pulledOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance pulledStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance pulledCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance pulledStarRing : StarRing (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

def pulled : J.Cycle (J.suspN 8) :=
  (E.cycle).homPullback E.coneInclusion.toHom E.coneInclusion.norm_le E.coneInclusion.equivariant

theorem pulled_star : star E.pulled.operator = E.pulled.operator := E.cycle_star

theorem ofHom_comp_rho [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : ofHom E.coneInclusion ≫ E.rho = cls E.pulled := by
  obtain ⟨d, hd, hD⟩ := exists_isKasparovProduct_homCycle (MeyerNest.KKCone.obj p).admissible.2.1
    J.admissible.2.1 (J.suspN 8).admissible.2.1 E.coneInclusion.toHom E.coneInclusion.norm_le
    E.coneInclusion.equivariant E.cycle E.cycle_star
  have he : ofHom E.coneInclusion = cls (homCycle (MeyerNest.KKCone.obj p).admissible.2.1
      E.coneInclusion.toHom E.coneInclusion.norm_le E.coneInclusion.equivariant) :=
    ofHom_eq_of_isHomomorphismCycle E.coneInclusion _ (isHomomorphismCycle_homCycle _ _ _ _)
  rw [rho, he, comp_eq_of_isKasparovProduct _ _ _ hd]
  exact hD

theorem phi_coneInclusion (x : openCube 8) (a : J.alg.carrier) :
    (E.rep (p := p)).φ x (E.coneInclusion.toHom a) = E.idealRep a := by
  change E.core.rep ((MeyerNest.KKCone.proj p).toHom (E.coneInclusion.toHom a),
    (MeyerNest.KKCone.eval p (level x)).toHom (E.coneInclusion.toHom a)) = _
  rw [E.eval_coneInclusion]
  rfl

def defectFamily (a : J.alg.carrier) (x : openCube 8) :=
  (E.diagonalTotal x - E.total x) * coeff E.dilation (E.idealRep a)

theorem defectFamily_eq (a : J.alg.carrier) (x : openCube 8) :
    E.defectFamily a x = (scale x : ℂ) •
      (coeff E.dilation ((E.blockSymm (clampFirst x) - E.core.symmAdj (clampFirst x)) *
        E.idealRep a) * E.unit₀) := by
  have h1 : E.unit₀ * coeff E.dilation (E.idealRep a) =
      coeff E.dilation (E.idealRep a) * E.unit₀ := matrix_coeff E.dilation _ _
  have h2 : coeff E.dilation ((E.blockSymm (clampFirst x) - E.core.symmAdj (clampFirst x)) *
      E.idealRep a) = (coeff E.dilation (E.blockSymm (clampFirst x)) - E.sign x) *
        coeff E.dilation (E.idealRep a) := by
    rw [map_mul, map_sub]
    rfl
  rw [defectFamily, diagonalTotal, total, ← smul_sub, smul_mul_assoc, h2,
    add_sub_add_right_eq_sub, ← sub_mul, mul_assoc, h1, mul_assoc]

theorem defect_compact (a : J.alg.carrier) (x : openCube 8) :
    (E.defectFamily a x).val ∈ (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
      (EuclideanSpace ℂ (Fin 2 × Fin 8))).compactOperators := by
  rw [defectFamily_eq]
  refine Submodule.smul_mem _ _ (HilbertModule.mul_adjointable_mem_compact _ E.unit₀
    (coeff_compact E.dilation _ ?_))
  exact E.blockSymm_sub_compact (clampFirst_mem x).2 a

theorem defect_zero (a : J.alg.carrier) (x : openCube 8) (h : 1 ≤ |first x|) :
    E.defectFamily a x = 0 := by
  have he : E.blockSymm (clampFirst x) = E.core.symmAdj (clampFirst x) := by
    rcases le_abs.mp h with h | h
    · have hu : clampFirst x = 1 := congrArg Subtype.val (Set.projIcc_of_right_le _ h)
      rw [hu, blockSymm_one]
    · have hu : clampFirst x = -1 :=
        congrArg Subtype.val (Set.projIcc_of_le_left _ (by linarith))
      rw [hu, blockSymm_neg_one]
  rw [defectFamily_eq, he, sub_self, zero_mul, map_zero, zero_mul, smul_zero]

theorem defect_norm_le (a : J.alg.carrier) (x : openCube 8) :
    ‖(E.defectFamily a x).val‖ ≤ 2 * ‖a‖ * Real.sqrt (2 * BottRadial.cubeDefect x) := by
  change ‖E.defectFamily a x‖ ≤ _
  by_cases h : 1 ≤ |first x|
  · rw [E.defect_zero a x h, norm_zero]
    positivity
  have hsc : scale x ≤ Real.sqrt (2 * BottRadial.cubeDefect x) := by
    have hr := radiusSq_nonneg (tail x)
    have h1 : first x ^ 2 ≤ 1 := by
      have h2 := abs_lt.mp (not_le.mp h)
      nlinarith [h2.1, h2.2]
    have hsq : scale x * scale x = (1 + radiusSq (tail x))⁻¹ :=
      eq_inv_of_mul_eq_one_left (scale_sq x)
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_two, hsq, cubeDefect_eq, radius_split, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (first x)]
  have hR : ‖E.blockSymm (clampFirst x) - E.core.symmAdj (clampFirst x)‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add
      (E.norm_blockSymm_le (clampFirst_mem x).1 (clampFirst_mem x).2)
      (show ‖E.core.symmAdj (clampFirst x)‖ ≤ 1 from
        E.core.norm_symm_le (clampFirst_mem x).1 (clampFirst_mem x).2)).trans_eq (by norm_num))
  have hr : ‖E.idealRep a‖ ≤ ‖a‖ := by
    refine (E.core.norm_rep_le _).trans (max_le ?_ ?_)
    · exact (E.core.i_norm a).le
    · change ‖(0 : Q.alg.carrier)‖ ≤ ‖a‖
      rw [norm_zero]
      exact norm_nonneg a
  have hu : ‖E.unit₀‖ ≤ 1 := (matrixAmp_norm_le E.dilation _).trans norm_C_le
  have ht : ‖coeff E.dilation ((E.blockSymm (clampFirst x) - E.core.symmAdj (clampFirst x)) *
      E.idealRep a) * E.unit₀‖ ≤ 2 * ‖a‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul
      ((coeff_norm_le E.dilation _).trans ((norm_mul_le _ _).trans
        (mul_le_mul hR hr (norm_nonneg _) zero_le_two))) hu (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _))
  rw [defectFamily_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (scale_nonneg x),
    mul_comm (2 * ‖a‖)]
  exact mul_le_mul hsc ht (norm_nonneg _) (Real.sqrt_nonneg _)

theorem continuous_defect (a : J.alg.carrier) :
    Continuous fun x => (E.defectFamily a x).val :=
  continuous_subtype_val.comp
    ((E.continuous_diagonalTotal.sub E.continuous_total).mul continuous_const)

theorem tendsto_defect (a : J.alg.carrier) :
    Tendsto (fun x => (E.defectFamily a x).val) (cocompact (openCube 8)) (𝓝 0) := by
  have h : Tendsto (fun x => 2 * ‖a‖ * Real.sqrt (2 * BottRadial.cubeDefect x))
      (cocompact (openCube 8)) (𝓝 0) := by
    simpa using ((tendsto_cubeDefect.const_mul 2).sqrt).const_mul (2 * ‖a‖)
  exact squeeze_zero_norm (fun x => E.defect_norm_le a x) h

end Bost.KK.Excision.SemiSplit
