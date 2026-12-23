module

public import Bost.Amenable.Asymptotic.RadiusBlend
public import Bost.Amenable.Asymptotic.ScalarRadius
public import Bost.Amenable.Asymptotic.EtaModule
public import Bost.Amenable.Asymptotic.CentralUnit

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} {E : HilbertObj B}

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance : PartialOrder E.module.hilbert.adjointable := CStarAlgebra.spectralOrder _

local instance : StarOrderedRing E.module.hilbert.adjointable :=
  CStarAlgebra.spectralOrderedRing _

local instance : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

variable {S : Set E.module.hilbert.adjointable}
  (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion S)

def unitPath (t : Set.Ici (1 : ℝ)) : E.module.hilbert.adjointable :=
  E.compactsInclusion (w.unit t)

theorem continuous_unitPath : Continuous (unitPath w) :=
  continuous_subtype_val.comp w.continuous_unit

theorem norm_unitPath_le (t : Set.Ici (1 : ℝ)) : ‖unitPath w t‖ ≤ 1 := w.norm_le_one t

theorem isSelfAdjoint_unitPath (t : Set.Ici (1 : ℝ)) : IsSelfAdjoint (unitPath w t) :=
  (isSelfAdjoint_unit E.compacts.alg.action E.compactsInclusion w t).map E.compactsInclusion

theorem nonneg_unitPath (t : Set.Ici (1 : ℝ)) : 0 ≤ unitPath w t := by
  obtain ⟨b, hb⟩ := w.positive t
  change 0 ≤ E.compactsInclusion (w.unit t)
  rw [hb, map_mul, map_star]
  exact star_mul_self_nonneg _

def unitFamily : openCube 1 →ᵇ E.module.hilbert.adjointable :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => unitPath w (rhoTime x))
    ((continuous_unitPath w).comp continuous_rhoTime) 1 fun _ => norm_unitPath_le w _

def etaRadius (τ : ℝ) : openCube 1 →ᵇ E.module.hilbert.adjointable :=
  BoundedContinuousFunction.ofNormedAddCommGroup (radiusBlend (unitPath w) τ)
    (continuous_radiusBlend (continuous_unitPath w) τ) (|1 - τ| + |τ|)
    fun x => norm_radiusBlend_le_abs (norm_unitPath_le w) x

theorem etaRadius_apply (τ : ℝ) (x : openCube 1) :
    etaRadius w τ x = radiusBlend (unitPath w) τ x := rfl

theorem etaRadius_one :
    etaRadius w 1 = scalarRadius (E := E) rhoWeight continuous_rhoWeight rhoWeight_mem := by
  refine BoundedContinuousFunction.ext fun x => ?_
  rw [etaRadius_apply, scalarRadius_apply, radiusBlend, unitBlend, sub_self, Complex.ofReal_zero,
    zero_smul, zero_add, Complex.ofReal_one, one_smul]

theorem continuous_etaRadius : Continuous fun τ : I => etaRadius w (τ : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun τ τ' => ?_).continuous
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_
  have h4 : ‖τ.val - τ'.val‖ = dist τ τ' := by
    rw [Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs]
  rw [dist_eq_norm, NNReal.coe_ofNat, ← h4, etaRadius_apply, etaRadius_apply]
  exact norm_radiusBlend_parameter (norm_unitPath_le w) τ'.val x

theorem etaRadius_bounds {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : RadiusBounds E (etaRadius w τ) := by
  refine radiusBounds_of_norm ?_ ?_ ?_
  · refine BoundedContinuousFunction.ext fun x => ?_
    exact (isSelfAdjoint_radiusBlend (isSelfAdjoint_unitPath w) x).star_eq
  · exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x =>
      (norm_radiusBlend_le (norm_unitPath_le w) h0 h1 x).trans (rhoWeight_le_one x)
  · exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x =>
      norm_one_sub_radiusBlend_le (nonneg_unitPath w) (norm_unitPath_le w) h0 h1 x

end Bost.Asymptotic
