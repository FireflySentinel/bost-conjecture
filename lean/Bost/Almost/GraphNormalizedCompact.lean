module

public import Bost.Almost.GraphNormalizedAction
public import Bost.Almost.DiracLocalizedCompact

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem compact_adjoint_of_compact {T : E →L[ℂ] E} (hT : IsCompactOperator T) : IsCompactOperator (star T : E →L[ℂ] E) := by
  apply isCompactOperator_of_mul_adjoint
  rw [star_star]
  exact isCompactOperator_mul_left _ hT

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (K F W : E →L[ℂ] E) (hK : K*K=K) (hKs : IsSelfAdjoint K) (hW : Commute W K)
    (hF : F*F*(1-K)=1-K) (U V : Q → E →L[ℂ] E)
    (hU : ∀ g, (K+W*(1-K))*V g=U g*(K+W*(1-K)))

local notation "A" => (1-K)

def normalizedGraphDerivativeDefect (g : Q) : E →L[ℂ] E := F*A*V g - U g*(F*A)

def normalizedGraphCrossDefect (g : Q) : E →L[ℂ] E := W*F*normalizedGraphDerivativeDefect K F U V g*K

omit [CompleteSpace E] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] in
include hK hW hF hU in
theorem normalizedGraphCrossDefect_eq (g : Q) : normalizedGraphCrossDefect K F W U V g = A*U g*K :=
  (normalizedGraph_cross_formula K F W (U g) (V g) hK hW hF (hU g)).symm

omit [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] in
omit [CompleteSpace E] in
theorem normalizedGraphCrossDefect_compact (hD : ∀ g, IsCompactOperator (normalizedGraphDerivativeDefect K F U V g)) (g : Q) :
    IsCompactOperator (normalizedGraphCrossDefect K F W U V g) :=
  isCompactOperator_mul_right (isCompactOperator_mul_left _ (hD g)) _

def normalizedGraphOtherCrossDefect (g : Q) : E →L[ℂ] E :=
  star (normalizedGraphCrossDefect K F W U V g⁻¹)-K*(star (U g⁻¹)-U g)*A

omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
include hK hKs hW hF hU in
theorem normalizedGraphOtherCrossDefect_eq (g : Q) : normalizedGraphOtherCrossDefect K F W U V g = K*U g*A := by
  rw [normalizedGraphOtherCrossDefect,normalizedGraphCrossDefect_eq K F W hK hW hF U V hU]
  rw [star_mul,star_mul,hKs.star_eq,star_sub,star_one,hKs.star_eq]
  noncomm_ring

omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem normalizedGraphOtherCrossDefect_compact (hD : ∀ g, IsCompactOperator (normalizedGraphDerivativeDefect K F U V g))
    (hA : ∀ g, IsCompactOperator (star (U g⁻¹)-U g)) (g : Q) :
    IsCompactOperator (normalizedGraphOtherCrossDefect K F W U V g) :=
  (compact_adjoint_of_compact (normalizedGraphCrossDefect_compact K F W U V hD g⁻¹)).sub
    (isCompactOperator_mul_right (isCompactOperator_mul_left K (hA g)) A)

omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
include hK hKs hW hF hU in
theorem normalizedGraphFinalDefect_eq (g : Q) :
    V g-U g = normalizedGraphOtherCrossDefect K F W U V g*(W-1) +
      F*normalizedGraphDerivativeDefect K F U V g+(F*U g-U g*F)*F*A +
      normalizedGraphOtherCrossDefect K F W U V g-normalizedGraphCrossDefect K F W U V g := by
  rw [normalizedGraphOtherCrossDefect_eq K F W hK hKs hW hF U V hU,
    normalizedGraphCrossDefect_eq K F W hK hW hF U V hU,normalizedGraphDerivativeDefect]
  exact normalizedGraph_difference_formula K F W (U g) (V g) hK hW hF (hU g)

omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
include hK hKs hW hF hU in
theorem normalizedGraphFinalDefect_compact (hD : ∀ g, IsCompactOperator (normalizedGraphDerivativeDefect K F U V g))
    (hA : ∀ g, IsCompactOperator (star (U g⁻¹)-U g))
    (hC : ∀ g, IsCompactOperator (F*U g-U g*F)) (g : Q) : IsCompactOperator (V g-U g) := by
  rw [normalizedGraphFinalDefect_eq K F W hK hKs hW hF U V hU]
  let h₁ := normalizedGraphOtherCrossDefect_compact K F W U V hD hA g
  let h₂ := normalizedGraphCrossDefect_compact K F W U V hD g
  exact ((((isCompactOperator_mul_right h₁ (W-1)).add (isCompactOperator_mul_left F (hD g))).add
    (isCompactOperator_mul_right (isCompactOperator_mul_right (hC g) F) A)).add h₁).sub h₂

include hK hKs hW hF hU in
theorem normalizedGraphFinalDefect_continuous (hD : Continuous (normalizedGraphDerivativeDefect K F U V))
    (hA : Continuous fun g => star (U g⁻¹)-U g) (hC : Continuous fun g => F*U g-U g*F) :
    Continuous fun g => V g-U g := by
  have hX : Continuous (normalizedGraphCrossDefect K F W U V) := (continuous_const.mul hD).mul continuous_const
  have hY : Continuous (normalizedGraphOtherCrossDefect K F W U V) :=
    ((hX.comp continuous_inv).star).sub ((continuous_const.mul hA).mul continuous_const)
  have hc : Continuous fun g => normalizedGraphOtherCrossDefect K F W U V g*(W-1) +
      F*normalizedGraphDerivativeDefect K F U V g+(F*U g-U g*F)*F*A +
      normalizedGraphOtherCrossDefect K F W U V g-normalizedGraphCrossDefect K F W U V g :=
    ((((hY.mul continuous_const).add (continuous_const.mul hD)).add
      ((hC.mul continuous_const).mul continuous_const)).add hY).sub hX
  exact hc.congr fun g => (normalizedGraphFinalDefect_eq K F W hK hKs hW hF U V hU g).symm

end Bost.Lafforgue.Dirac
