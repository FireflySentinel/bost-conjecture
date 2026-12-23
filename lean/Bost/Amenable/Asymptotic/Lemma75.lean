module

public import Bost.Amenable.Asymptotic.Lemma75Values
public import Bost.Amenable.Asymptotic.Lemma75Matrix
public import Bost.Amenable.Asymptotic.WeightCycle
public import Bost.Amenable.Asymptotic.RhoTwo
public import Bost.Amenable.Asymptotic.EtaEvenClass
public import Bost.Amenable.Asymptotic.BottPath

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance chainStage1 : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance chainStage2 : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance chainStage3 : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance chainStage4 : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance chainStage5 : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance chainStage6 : ContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ E.module.hilbert.adjointable)
    IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance chainStage7 : ContinuousFunctionalCalculus ℝ (Calkin E) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

def scalarPath (τ : ℝ) (x : openCube 1) : ℝ := (1 - τ) * rhoWeight x + τ * x.val 0

theorem coordinate_le_rhoWeight (x : openCube 1) : (x.val 0 : ℝ) ≤ rhoWeight x := by
  have h0 := (openCube_one_coord x).1
  have h1 := (openCube_one_coord x).2
  refine le_min h1.le ?_
  change (x.val 0 : ℝ) ≤ (x.val 0 : ℝ) / (1 - x.val 0)
  rw [le_div_iff₀ (sub_pos.mpr h1)]
  exact mul_le_of_le_one_right h0.le (sub_le_self _ h0.le)

theorem continuous_scalarPath (τ : ℝ) : Continuous (scalarPath τ) :=
  (continuous_const.mul continuous_rhoWeight).add (continuous_const.mul continuous_coordinate)

theorem scalarPath_bounds {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (x : openCube 1) :
    (x.val 0 : ℝ) ≤ scalarPath τ x ∧ scalarPath τ x ≤ rhoWeight x := by
  have h := coordinate_le_rhoWeight x
  have e1 : scalarPath τ x - x.val 0 = (1 - τ) * (rhoWeight x - x.val 0) := by
    rw [scalarPath]
    ring
  have e2 : rhoWeight x - scalarPath τ x = τ * (rhoWeight x - x.val 0) := by
    rw [scalarPath]
    ring
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)
  have h3 := mul_nonneg h0 (sub_nonneg.mpr h)
  exact ⟨by linarith, by linarith⟩

theorem scalarPath_mem {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (x : openCube 1) :
    scalarPath τ x ∈ Icc (0 : ℝ) 1 :=
  ⟨(openCube_one_coord x).1.le.trans (scalarPath_bounds h0 h1 x).1,
    (scalarPath_bounds h0 h1 x).2.trans (rhoWeight_le_one x)⟩

theorem tendsto_scalarPath_defect {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    Tendsto (fun x => scalarPath τ x * (1 - scalarPath τ x)) (cocompact (openCube 1)) (𝓝 0) := by
  have h := (tendsto_coordinate_defect).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero (fun x => mul_nonneg (scalarPath_mem h0 h1 x).1
    (sub_nonneg.mpr (scalarPath_mem h0 h1 x).2)) (fun x => ?_) h
  have hb := scalarPath_bounds h0 h1 x
  have hx0 := (openCube_one_coord x).1
  have hx1 := (openCube_one_coord x).2
  have hm := rhoWeight_le_one x
  have hm' : rhoWeight x * (1 - x.val 0) ≤ x.val 0 := by
    have h' : rhoWeight x ≤ (x.val 0 : ℝ) / (1 - x.val 0) := min_le_right _ _
    rwa [le_div_iff₀ (sub_pos.mpr hx1)] at h'
  have h2 : scalarPath τ x * (1 - scalarPath τ x) ≤ rhoWeight x * (1 - x.val 0) :=
    mul_le_mul hb.2 (by linarith [hb.1]) (sub_nonneg.mpr (scalarPath_mem h0 h1 x).2)
      (rhoWeight_nonneg x)
  have h3 : rhoWeight x * (1 - x.val 0) ≤ 1 - x.val 0 :=
    mul_le_of_le_one_left (sub_nonneg.mpr hx1.le) hm
  refine h2.trans ?_
  rcases le_total (x.val 0 : ℝ) (1 / 2) with h | h
  · refine hm'.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - (x.val 0 : ℝ) by linarith) hx0.le
    linarith
  · refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx1.le)
    linarith

def scalarPathRadius (τ : I) : openCube 1 →ᵇ E.module.hilbert.adjointable :=
  scalarRadius (E := E) (scalarPath τ.val) (continuous_scalarPath _)
    (scalarPath_mem τ.property.1 τ.property.2)

theorem scalarPathRadius_radius (F : E.module.hilbert.adjointable) (τ : I) :
    Radius F (scalarPathRadius E τ) :=
  scalarRadius_radius F _ _ _ (tendsto_scalarPath_defect τ.property.1 τ.property.2)

theorem continuous_scalarPathRadius : Continuous (scalarPathRadius E) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun τ τ' => ?_).continuous
  rw [NNReal.coe_one, one_mul]
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x => ?_
  change dist ((scalarPath τ.val x : ℂ) • (1 : E.module.hilbert.adjointable))
    ((scalarPath τ'.val x : ℂ) • 1) ≤ dist τ τ'
  have e : scalarPath τ.val x - scalarPath τ'.val x =
      (τ.val - τ'.val) * (x.val 0 - rhoWeight x) := by
    rw [scalarPath, scalarPath]
    ring
  have h1 : |(x.val 0 : ℝ) - rhoWeight x| ≤ 1 := by
    have h2 := coordinate_le_rhoWeight x
    have h3 := rhoWeight_le_one x
    have h4 := (openCube_one_coord x).1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [dist_eq_norm, ← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, e,
    Real.norm_eq_abs, abs_mul, Subtype.dist_eq, Real.dist_eq]
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    norm_one_adjointable_le).trans ?_
  exact mul_le_of_le_one_right (abs_nonneg _) h1

theorem circleFamily_coordinate (F : E.module.hilbert.adjointable) :
    circleFamily F (scalarPathRadius E 1) = weightFamily E F := by
  refine BoundedContinuousFunction.ext fun x => ?_
  have hc := coordinate_mem x
  have hsa : IsSelfAdjoint (scalarPathRadius E 1) :=
    (scalarPathRadius_radius E F 1).selfAdjoint
  have hr : scalarPathRadius E 1 x = ((x.val 0 : ℝ) : ℂ) • 1 := by
    change ((scalarPath 1 x : ℝ) : ℂ) • (1 : E.module.hilbert.adjointable) = _
    rw [scalarPath, sub_self, zero_mul, zero_add, one_mul]
  have hroot : circleRoot (scalarPathRadius E 1) x =
      ((Real.sqrt ((x.val 0 : ℝ) * (1 - x.val 0)) : ℝ) : ℂ) • 1 := by
    have h1 : circleRoot (scalarPathRadius E 1) x =
        cfc (fun t : ℝ => Real.sqrt (t * (1 - t))) (scalarPathRadius E 1 x) :=
      (evaluationHom E x).map_cfc (fun t : ℝ => Real.sqrt (t * (1 - t))) (scalarPathRadius E 1)
        (hf := continuous_circleProfileRoot.continuousOn)
        (hφ := continuous_evaluationHom E x) (ha := hsa) (hφa := hsa.map (evaluationHom E x))
    have h2 (c : ℝ) : ((c : ℝ) : ℂ) • (1 : E.module.hilbert.adjointable) =
        algebraMap ℝ E.module.hilbert.adjointable c := by
      rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [h1, hr, h2, h2, cfc_algebraMap]
  have h1 : weightDiagonalFirst x = ((x.val 0 : ℝ) : ℂ) := by
    rw [weightDiagonalFirst_apply, sineWeight_apply, cubeSine]
    push_cast
    ring
  have h2 : weightDiagonalSecond x = 1 - ((x.val 0 : ℝ) : ℂ) := by
    rw [weightDiagonalSecond_apply, sineWeight_apply, cubeSine]
    push_cast
    ring
  have h3 : weightOffDiagonal x = ((Real.sqrt ((x.val 0 : ℝ) * (1 - x.val 0)) : ℝ) : ℂ) := by
    have e : cubeCosine x.val = 2 * Real.sqrt ((x.val 0 : ℝ) * (1 - x.val 0)) := by
      rw [cubeCosine, mul_assoc, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [weightOffDiagonal_apply, cosineWeight_apply, e]
    push_cast
    ring
  change matrixOp E (scalarPathRadius E 1 x) (circleRoot (scalarPathRadius E 1) x * star F)
    (circleRoot (scalarPathRadius E 1) x * F) (1 - scalarPathRadius E 1 x) =
    matrixOp E (weightDiagonalFirst x • 1) (weightOffDiagonal x • star F)
      (weightOffDiagonal x • F) (weightDiagonalSecond x • 1)
  rw [hroot, hr, h1, h2, h3, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, sub_smul,
    one_smul]

end Bost.Asymptotic
