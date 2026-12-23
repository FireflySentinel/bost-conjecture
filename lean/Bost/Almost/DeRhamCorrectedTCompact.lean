module

public import Bost.Almost.DeRhamCorrectionCovariance
public import Bost.Almost.DeRhamCorrectedCycleDBasic

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

section Algebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem compact_corrected_step_aux (φ : (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X))
    (W K E δ : X →L[ℂ] X) (b c : ℂ)
    (hW : φ W=W+δ) (hK : φ K=K) (hE : φ E=E)
    (hδK : IsCompactOperator (↑(δ*K) : X → X)) (hKδ : IsCompactOperator (↑(K*δ) : X → X))
    (hδE : IsCompactOperator (↑(δ*E) : X → X)) (hδWK : IsCompactOperator (↑(δ*(W*K)) : X → X)) :
    let M := E-c • (W*K+K*W)
    let B := (b • W)*M
    IsCompactOperator (↑(φ B-B) : X → X) := by
  intro M B
  have hM : φ M-M=-(c • (δ*K+K*δ)) := by
    dsimp only [M]
    rw [map_sub,map_smul,map_add,map_mul,map_mul,hW,hK,hE,add_mul,mul_add]
    module
  have hcM : IsCompactOperator (↑(φ M-M) : X → X) := by
    rw [hM]
    exact ((hδK.add hKδ).smul c).neg
  have hδM : δ*M=δ*E-c • (δ*(W*K)+(δ*K)*W) := by
    dsimp only [M]
    rw [mul_sub,mul_smul_comm,mul_add,mul_assoc]
  have hcδM : IsCompactOperator (↑(δ*M) : X → X) := by
    rw [hδM]
    exact hδE.sub ((hδWK.add (hδK.comp_clm W)).smul c)
  have hB : φ B-B=b • ((W+δ)*(φ M-M)+δ*M) := by
    dsimp only [B]
    rw [map_mul,map_smul,hW,smul_mul_assoc,smul_mul_assoc,← smul_sub]
    congr 1
    noncomm_ring
  rw [hB]
  exact ((hcM.clm_comp (W+δ)).add hcδM).smul b

theorem compact_difference_conj_mul (φ : (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X)) (U R : X →L[ℂ] X)
    (hU : IsCompactOperator (↑(φ U-U) : X → X)) (hR : IsCompactOperator (↑(φ R-R) : X → X)) :
    IsCompactOperator (↑(φ (U*R)-U*R) : X → X) := by
  rw [map_mul]
  exact compact_difference_mul hU hR


end Algebra

namespace Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)

local notation "Y" => C.wLp s p
local notation "w" => C.rhoWedgeOp s p
local notation "k" => C.KOp (s := s) hp
local notation "E" => C.EOp (s := s) hp
local notation "φ" => C.chartConjugation (s := s) (p := p)
local notation "δ" => C.deltaWedgeOp (s := s) (p := p)

variable (a : ℝ) (n : ℕ)
    (hA : ‖(((a/n:ℝ):ℂ) • w)*k‖ < 1)

include hp₁ in
theorem correctionStepAmbientB_groupCompact (g : Q) (j : ℕ) :
    IsCompactOperator (↑(φ g (C.correctionStepAmbientB (t := s) hp a n j)-
      C.correctionStepAmbientB (t := s) hp a n j) : Y → Y) :=
  compact_corrected_step_aux (φ g) w k E (δ g) ((a/n:ℝ):ℂ) (((j:ℝ)*(a/n):ℝ):ℂ)
    (C.chartConjugation_W (s := s) (p := p) g) (C.chartConjugation_K hp g) (C.chartConjugation_E hp g)
    (C.deltaWedge_K_compact (s := s) (p := p) hp₁ hp g) (C.K_deltaWedge_compact (s := s) (p := p) hp₁ hp g)
    (C.deltaWedge_E_compact (s := s) (p := p) hp₁ hp g) (C.deltaWedge_WK_compact (s := s) (p := p) hp₁ hp g)

end Chart

end Bost.Lafforgue
