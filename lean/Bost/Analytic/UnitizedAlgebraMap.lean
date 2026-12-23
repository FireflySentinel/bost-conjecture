module

public import Definitions.Analytic.UnitizedAlgebraMap

public import Bost.Analytic.Unitization

@[expose] public section

noncomputable section
open WithLp

namespace Bost.Analytic

theorem continuous_unitizedIdealCoordinate {𝕜 E : Type*} [NormedField 𝕜] [NonUnitalNormedRing E]
    [NormedSpace 𝕜 E] : Continuous (fun x : BanachUnitization 𝕜 E => (ofLp x).snd) :=
  continuous_snd.comp ((homeomorphProd 1 𝕜 E).continuous.comp
    (uniformEquiv_unitization_addEquiv_prod 𝕜 E).continuous)

variable {𝕜 : Type*} [NormedField 𝕜] {E R : Type*}
    [NonUnitalNormedRing E] [NonUnitalNormedRing R]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 R]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    (f : E →ₙₐ[𝕜] R)

theorem unitizedComparison_apply (x : BanachUnitization 𝕜 E) :
    ofLp (unitizedComparison f x) = ⟨(ofLp x).fst, f (ofLp x).snd⟩ := by
  change ofLp (algebraMap 𝕜 (BanachUnitization 𝕜 R) (ofLp x).fst +
    includeIdeal 𝕜 (f (ofLp x).snd)) = _
  apply Unitization.ext
  · change (ofLp x).fst + 0 = _
    exact add_zero _
  · change 0 + f (ofLp x).snd = _
    exact zero_add _

theorem unitizedComparison_square (x : BanachUnitization 𝕜 E) :
    scalarQuotient 𝕜 (unitizedComparison f x) = scalarQuotient 𝕜 x := by
  rw [scalarQuotient_apply, scalarQuotient_apply, unitizedComparison_apply]

theorem unitizedComparison_include (a : E) :
    unitizedComparison f (includeIdeal 𝕜 a) = includeIdeal 𝕜 (f a) := by
  apply ofLp_injective 1
  rw [unitizedComparison_apply]
  rfl

theorem norm_unitizedComparison_le (hf : ∀ a, ‖f a‖ ≤ ‖a‖) (x : BanachUnitization 𝕜 E) :
    ‖unitizedComparison f x‖ ≤ ‖x‖ := by
  rw [unitization_norm_def, unitization_norm_def, unitizedComparison_apply]
  exact add_le_add_right (hf _) _

theorem denseRange_unitizedComparison (hf : DenseRange f) : DenseRange (unitizedComparison f) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp (hf (ofLp x).snd) ε hε
  let y : BanachUnitization 𝕜 E := toLp 1 ⟨(ofLp x).fst, b⟩
  refine ⟨unitizedComparison f y, ⟨y, rfl⟩, ?_⟩
  rw [dist_eq_norm, unitization_norm_def]
  change ‖(ofLp x).fst - (ofLp (unitizedComparison f y)).fst‖ +
    ‖(ofLp x).snd - (ofLp (unitizedComparison f y)).snd‖ < ε
  rw [unitizedComparison_apply]
  change ‖(ofLp x).fst - (ofLp x).fst‖ + ‖(ofLp x).snd - f b‖ < ε
  rw [sub_self, norm_zero, zero_add]
  exact (dist_eq_norm (ofLp x).snd (f b)).symm.trans_lt hb

end Bost.Analytic
