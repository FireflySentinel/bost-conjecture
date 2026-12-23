module

public import Bost.Almost.DeRhamLeftJContinuity
public import Bost.Almost.DeRhamThetaOneBound

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)


variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p)
    (hp1 : ∀ z, 1 < p z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" => fun z => ENNReal.ofReal (p z)
local notation "Q₀" => fun z => ENNReal.ofReal (q z)
local notation "Y" => fun z => C.wLp (-(t z)) (Q₀ z)
local notation "D" => fun z => C.EdomDual (s := t z) (p := P z) (q := Q₀ z)
local notation "T" => fun z => C.thetaLeftContraction (q := Q₀ z) (hz z)

local instance uniformLeftGraphSeminorm (z : Z) : SeminormedAddCommGroup (D z) := Submodule.seminormedAddCommGroup (D z)
local instance uniformLeftGraphNorm (z : Z) : NormedAddCommGroup (D z) := Submodule.normedAddCommGroup (D z)
local instance uniformLeftGraphSpace (z : Z) : NormedSpace ℂ (D z) := Submodule.normedSpace (D z)

include ht ha hp hz in
theorem uniform_JAtop_full_parameter_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z (y : ℂ × Y z),
    ‖C.JAtop (t z) (a z) (P z) (Q₀ z) y‖ ≤ M * ‖y‖ := by
  let F (z : Z) : ℝ × ℝ × ℝ≥0∞ := (t z,a z,P z)
  have hF : Continuous F := ht.prodMk (ha.prodMk (ENNReal.continuous_ofReal.comp hp))
  let K := Set.range F
  have hK : IsCompact K := isCompact_range hF
  have hKr : ∀ w ∈ K, C.regionA w.1 w.2.1 w.2.2 := by
    rintro w ⟨z,rfl⟩
    exact hz z
  obtain ⟨M,hM⟩ := C.JAtop_bound K hK hKr
  refine ⟨|M|,abs_nonneg _,fun z y => ?_⟩
  exact (hM (F z) ⟨z,rfl⟩ (Q₀ z) inferInstance inferInstance inferInstance y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))


def thetaLeftContractionNorm (z : Z) : ℝ := ‖T z‖

omit [TopologicalSpace Z] [CompactSpace Z] in
private theorem thetaLeftContractionNorm_bound (M N A : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hJ : ∀ z (y : ℂ × Y z), ‖C.JAtop (t z) (a z) (P z) (Q₀ z) y‖ ≤ M * ‖y‖)
    (hOne : ∀ z, ‖C.deRhamThetaOne (a z) (hz z)‖ ≤ N) (ha : ∀ z, |a z| ≤ A) :
    ∀ z, C.thetaLeftContractionNorm t a p q hz z ≤ 1 + M + M * N + 2 * A * M * C.rhoWedgeBound := by
  intro z
  exact C.thetaLeftContraction_norm_le (hz z) M N A hM hN hA (hJ z) (hOne z) (ha z)

include ht ha hp hp1 hz in
theorem thetaLeftContraction_uniform : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, C.thetaLeftContractionNorm t a p q hz z ≤ M := by
  obtain ⟨M,hM,hM'⟩ := C.uniform_JAtop_full_parameter_bound t a p q ht ha hp hz
  obtain ⟨N,hN,hN'⟩ := C.uniform_deRhamThetaOne_norm t a p ht ha hp hp1 hz
  obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn ha.continuousOn
  have hW := C.rhoWedgeBound_nonneg
  have hAb (z : Z) : |a z| ≤ A := by rw [← Real.norm_eq_abs]; exact hA z (mem_univ z)
  have hAbs (z : Z) : |a z| ≤ |A| := (hAb z).trans (le_abs_self A)
  exact ⟨1 + M + M * N + 2 * |A| * M * C.rhoWedgeBound,by positivity,
    C.thetaLeftContractionNorm_bound t a p q hz M N |A| hM hN (abs_nonneg _) hM' hN' hAbs⟩

end Bost.Lafforgue.Chart
