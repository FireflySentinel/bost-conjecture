module

public import Bost.Lafforgue.Poincare.EquivariantGraphRegularizerSequence
public import Bost.Lafforgue.Poincare.EquivariantDualRegularizer
public import Bost.Lafforgue.Poincare.EquivariantConvFinite
public import Bost.Lafforgue.Poincare.EquivariantFiniteApprox

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

theorem prodScalar_rankSum_approx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : X →L[ℂ] X)
    (hP : ∀ ε, 0 < ε → ∃ F : X →L[ℂ] X, IsRankSum F ∧ ‖P-F‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : (ℂ × X) →L[ℂ] (ℂ × X), IsRankSum F ∧ ‖(ContinuousLinearMap.id ℂ ℂ).prodMap P-F‖ < ε := by
  obtain ⟨F,hF,hFn⟩ := hP ε hε
  let A := (ContinuousLinearMap.inl ℂ ℂ (X)).comp (ContinuousLinearMap.fst ℂ ℂ (X))
  let B := (ContinuousLinearMap.inr ℂ ℂ (X)).comp (F.comp (ContinuousLinearMap.snd ℂ ℂ (X)))
  have hA : IsRankSum A := by
    simpa only [comp_id] using (IsRankSum.of_finiteDimensional (ContinuousLinearMap.fst ℂ ℂ (X))).comp
      (ContinuousLinearMap.inl ℂ ℂ (X)) (ContinuousLinearMap.id ℂ _)
  refine ⟨A+B,hA.add (hF.comp _ _),?_⟩
  refine (opNorm_le_bound _ (norm_nonneg (P-F)) fun x => ?_).trans_lt hFn
  change max ‖x.1-(x.1+0)‖ ‖P x.2-(0+F x.2)‖ ≤ _
  rw [add_zero,sub_self,norm_zero,zero_add,max_eq_right (norm_nonneg _)]
  exact ((P-F).le_opNorm x.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))


namespace Chart

variable (C : Chart V Q)

theorem hatLiftScalar_rankSum_approx {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ ε, 0 < ε → ∃ F : C.wLp s p →L[ℂ] C.wLp s p, IsRankSum F ∧ ‖P-F‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p), IsRankSum F ∧ ‖C.hatLiftScalar P-F‖ < ε := by
  exact prodScalar_rankSum_approx P hP ε hε

end Chart

end Bost.Lafforgue
