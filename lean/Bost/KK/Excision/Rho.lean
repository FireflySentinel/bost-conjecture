module

public import Bost.KK.Excision.Class

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory Filter Topology
open scoped CStarAlgebra Matrix.Norms.L2Operator unitInterval

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford Family

universe u v

theorem commutator_identity {R : Type*} [Ring R] {S U P C : R} (h1 : U * P = P * U)
    (h2 : C * P = P * C) :
    (S * U + C) * P - P * (S * U + C) = (S * P - P * S) * U := by
  rw [add_mul, mul_add, h2, add_sub_add_right_eq_sub, mul_assoc, h1, sub_mul, ← mul_assoc,
    ← mul_assoc]

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local instance rhoOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance rhoStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance rhoCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance rhoStarRing : StarRing (HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert
    (EuclideanSpace ℂ (Fin 2 × Fin 8))).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

def twist (x : openCube 8) (c : (MeyerNest.KKCone.obj p).alg.carrier) : E.dilation.hilbert.adjointable :=
  E.core.symmAdj (clampFirst x) * (E.rep (p := p)).φ x c -
    (E.rep (p := p)).φ x c * E.core.symmAdj (clampFirst x)

theorem commutator_eq (x : openCube 8) (c : (MeyerNest.KKCone.obj p).alg.carrier) :
    E.total x * coeff E.dilation ((E.rep (p := p)).φ x c) -
        coeff E.dilation ((E.rep (p := p)).φ x c) * E.total x =
      (scale x : ℂ) • (coeff E.dilation (E.twist x c) * E.unit₀) := by
  have h1 : E.unit₀ * coeff E.dilation ((E.rep (p := p)).φ x c) =
      coeff E.dilation ((E.rep (p := p)).φ x c) * E.unit₀ := matrix_coeff E.dilation _ _
  have h2 : E.clifford x * coeff E.dilation ((E.rep (p := p)).φ x c) =
      coeff E.dilation ((E.rep (p := p)).φ x c) * E.clifford x := matrix_coeff E.dilation _ _
  have h3 : coeff E.dilation (E.twist x c) =
      E.sign x * coeff E.dilation ((E.rep (p := p)).φ x c) -
        coeff E.dilation ((E.rep (p := p)).φ x c) * E.sign x :=
    (map_sub (coeff E.dilation) _ _).trans
      (congrArg₂ (· - ·) (map_mul (coeff E.dilation) _ _) (map_mul (coeff E.dilation) _ _))
  rw [total, smul_mul_assoc, mul_smul_comm, ← smul_sub, h3, commutator_identity h1 h2]

theorem twist_compact (x : openCube 8) (c : (MeyerNest.KKCone.obj p).alg.carrier) :
    (E.twist x c).val ∈ E.dilation.hilbert.compactOperators := by
  refine E.core.symm_commutator_compact _ ?_
  by_cases h1 : first x ≤ -1
  · exact Or.inl (congrArg Subtype.val (Set.projIcc_of_le_left _ h1))
  by_cases h2 : 1 ≤ first x
  · exact Or.inr (Or.inl (congrArg Subtype.val (Set.projIcc_of_right_le _ h2)))
  refine Or.inr (Or.inr ?_)
  have h : level x = 1 := Set.projIcc_of_right_le _ (by linarith [not_le.mp h2])
  change p.toHom ((MeyerNest.KKCone.proj p).toHom c) =
    (MeyerNest.KKCone.eval p (level x)).toHom c
  rw [h, MeyerNest.KKCone.eval_one]

theorem twist_zero (x : openCube 8) (c : (MeyerNest.KKCone.obj p).alg.carrier) (h : 2 ≤ |first x|) :
    E.twist x c = 0 := by
  refine Subtype.ext (sub_eq_zero.mpr ?_)
  change (E.core.symm (clampFirst x)).comp ((E.rep (p := p)).φ x c).val =
    (((E.rep (p := p)).φ x c).val).comp (E.core.symm (clampFirst x))
  rcases le_abs.mp h with h | h
  · have hu : clampFirst x = 1 := congrArg Subtype.val (Set.projIcc_of_right_le _ (by linarith))
    have hl : level x = 0 := Set.projIcc_of_le_left _ (by linarith)
    have hr : (E.rep (p := p)).φ x c = E.core.rep ((MeyerNest.KKCone.proj p).toHom c, 0) := by
      change E.core.rep ((MeyerNest.KKCone.proj p).toHom c,
        (MeyerNest.KKCone.eval p (level x)).toHom c) = _
      rw [hl, MeyerNest.KKCone.eval_zero]
    rw [hu, hr]
    exact E.core.symm_commute_right _
  · have hu : clampFirst x = -1 := congrArg Subtype.val (Set.projIcc_of_le_left _ (by linarith))
    rw [hu]
    exact E.core.symm_commute_left _

theorem norm_twist_le (x : openCube 8) (c : (MeyerNest.KKCone.obj p).alg.carrier) : ‖E.twist x c‖ ≤ 2 * ‖c‖ := by
  have hs : ‖E.core.symmAdj (clampFirst x)‖ ≤ 1 :=
    E.core.norm_symm_le (clampFirst_mem x).1 (clampFirst_mem x).2
  have hr : ‖(E.rep (p := p)).φ x c‖ ≤ ‖c‖ := (E.rep (p := p)).norm_le x c
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
  · exact (mul_le_mul hs hr (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact (mul_le_mul hr hs (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

theorem norm_commutator_le (x : openCube 8) (c : (MeyerNest.KKCone.obj p).alg.carrier) :
    ‖(E.total x).val * (coeff E.dilation ((E.rep (p := p)).φ x c)).val -
        (coeff E.dilation ((E.rep (p := p)).φ x c)).val * (E.total x).val‖ ≤
      2 * ‖c‖ * Real.sqrt (5 * BottRadial.cubeDefect x) := by
  change ‖E.total x * coeff E.dilation ((E.rep (p := p)).φ x c) -
    coeff E.dilation ((E.rep (p := p)).φ x c) * E.total x‖ ≤ _
  rw [commutator_eq]
  by_cases h : 2 ≤ |first x|
  · rw [E.twist_zero x c h, map_zero, zero_mul, smul_zero, norm_zero]
    positivity
  have hsc : scale x ≤ Real.sqrt (5 * BottRadial.cubeDefect x) := by
    have hr := radiusSq_nonneg (tail x)
    have h1 : first x ^ 2 ≤ 4 := by
      have h2 := abs_lt.mp (not_le.mp h)
      nlinarith [h2.1, h2.2]
    have hsq : scale x * scale x = (1 + radiusSq (tail x))⁻¹ :=
      eq_inv_of_mul_eq_one_left (scale_sq x)
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_two, hsq, cubeDefect_eq, radius_split, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (first x)]
  have hu : ‖E.unit₀‖ ≤ 1 := (matrixAmp_norm_le E.dilation _).trans norm_C_le
  have ht : ‖coeff E.dilation (E.twist x c) * E.unit₀‖ ≤ 2 * ‖c‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul
      ((coeff_norm_le E.dilation _).trans (E.norm_twist_le x c)) hu (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (scale_nonneg x),
    mul_comm (2 * ‖c‖)]
  exact mul_le_mul hsc ht (norm_nonneg _) (Real.sqrt_nonneg _)

theorem compatible : Compatible (E.rep (p := p)) E.operatorFamily where
  commutator_compact x c := by
    change (E.total x * coeff E.dilation ((E.rep (p := p)).φ x c) -
      coeff E.dilation ((E.rep (p := p)).φ x c) * E.total x).val ∈ _
    rw [commutator_eq]
    exact Submodule.smul_mem _ _ (HilbertModule.mul_adjointable_mem_compact _ E.unit₀
      (coeff_compact E.dilation _ (E.twist_compact x c)))
  commutator_zero c := by
    have h : Tendsto (fun x => 2 * ‖c‖ * Real.sqrt (5 * BottRadial.cubeDefect x))
        (cocompact (openCube 8)) (𝓝 0) := by
      simpa using ((tendsto_cubeDefect.const_mul 5).sqrt).const_mul (2 * ‖c‖)
    exact squeeze_zero_norm (fun x => E.norm_commutator_le x c) h
  square_compact x c := by
    have h : (E.total x).val * (E.total x).val - 1 = 0 :=
      sub_eq_zero.mpr (congrArg Subtype.val (E.total_sq x))
    change ((E.total x).val * (E.total x).val - 1) *
      (coeff E.dilation ((E.rep (p := p)).φ x c)).val ∈ _
    rw [h, zero_mul]
    exact Submodule.zero_mem _
  square_zero c := by
    refine tendsto_const_nhds.congr fun x => ?_
    have h : (E.total x).val * (E.total x).val - 1 = 0 :=
      sub_eq_zero.mpr (congrArg Subtype.val (E.total_sq x))
    change 0 = ((E.total x).val * (E.total x).val - 1) *
      (coeff E.dilation ((E.rep (p := p)).φ x c)).val
    rw [h, zero_mul]

def cycle : (MeyerNest.KKCone.obj p).Cycle (J.suspN 8) :=
  Family.cycle (E.rep (p := p)) E.operatorFamily E.compatible

theorem cycle_star : star (E.cycle).operator = (E.cycle).operator :=
  Family.cycle_star _ _ _

def rho [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : MeyerNest.KKCone.obj p ⟶ J.suspN 8 := cls E.cycle

end Bost.KK.Excision.SemiSplit
