module

public import Bost.Lafforgue.Poincare.EquivariantFixedParameter

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem JA_weightedApprox_transport {t α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.regionA t α p) (g : Q)
    {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2)
    (F E : (ℂ × C.wLp (t+α) p) →L[ℂ] (ℂ × C.wLp (t+α) p))
    (hF : ∀ x, C.hatEmbed (t+α) p (F x) = C.finRankOp a b (C.hatEmbed (t+α) p x))
    (hG : AnticommutatorOn (C.Ehat (t+α) p) (C.weightedResidualOp hz.2.2 α g-F) E)
    {η L ε : ℝ} (hη : 0 ≤ η) (hL : Real.exp |α| ≤ L) (hε : L*(η*L) ≤ ε)
    (hS : ‖C.weightedResidualOp hz.2.2 α g-F‖ ≤ η) (hE : ‖E‖ ≤ η) :
    C.EquivariantApproxAt t p (C.EhatA t α p) (C.JAAmb α) g ε (fun i => thetaTest α (a i)) (fun i => thetaTest (-α) (b i)) := by
  let I := C.thetaInOp t α p
  let O := C.thetaOutOp t α p
  let S := C.weightedResidualOp hz.2.2 α g
  have hI : ‖I‖ ≤ Real.exp |α| := by
    change ‖C.thetaInOp t α p‖ ≤ Real.exp |α|
    rw [thetaInOp_def]
    exact LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _
  have hO : ‖O‖ ≤ Real.exp |α| := by
    change ‖C.thetaOutOp t α p‖ ≤ Real.exp |α|
    rw [thetaOutOp_def]
    exact LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _
  have hn (T : (ℂ × C.wLp (t+α) p) →L[ℂ] (ℂ × C.wLp (t+α) p)) (hT : ‖T‖ ≤ η) : ‖O.comp (T.comp I)‖ ≤ ε := by
    calc
      _ ≤ ‖O‖*(‖T‖*‖I‖) := (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg O))
      _ ≤ L*(η*L) := mul_le_mul (hO.trans hL) (mul_le_mul hT (hI.trans hL) (norm_nonneg I) hη) (mul_nonneg (norm_nonneg T) (norm_nonneg I)) ((Real.exp_pos _).le.trans hL)
      _ ≤ ε := hε
  apply C.equivariantApproxAt_of_operators (O.comp ((S-F).comp I)) (O.comp (E.comp I))
    (AnticommutatorOn.transport C.thetaInGraph C.thetaOutGraph hG) (hn _ hS) (hn _ hE)
  intro x
  have he : O.comp ((S-F).comp I) = C.hatJAResidualOp hz g-O.comp (F.comp I) := by
    rw [C.hatJAResidual_eq hz g]
    apply ContinuousLinearMap.ext
    intro y
    change O (S (I y)-F (I y)) = O (S (I y))-O (F (I y))
    rw [map_sub]
  rw [he,sub_apply,map_sub,C.hatJAResidual_amb hz g,C.thetaOut_finRank a b ha F hF]

end Chart

end Bost.Lafforgue
