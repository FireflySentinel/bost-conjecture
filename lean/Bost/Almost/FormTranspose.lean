module

public import Bost.Almost.UnaugmentedPair
public import Bost.Lafforgue.Poincare.EquivariantDualRegularizer

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞)

local notation "B" => C.formBilinear (s := s) (p := p) (q := q)

def formTranspose (T : C.wLp s p →L[ℂ] C.wLp s p) : C.wLp (-s) q →L[ℂ] C.wLp (-s) q :=
  (ContinuousLinearMap.snd ℂ ℂ _).comp ((C.hatTranspose (q := q) hp1 hpt (C.hatLiftScalar T)).comp (ContinuousLinearMap.inr ℂ ℂ _))

theorem formTranspose_pair (T : C.wLp s p →L[ℂ] C.wLp s p) (y : C.wLp (-s) q) (x : C.wLp s p) :
    B (C.formTranspose hp1 hpt T y) x = B y (T x) := by
  have he := C.hatTranspose_pair hp1 hpt (C.hatLiftScalar T) (0,y) (0,x)
  rw [C.formBilinear_apply,C.formBilinear_apply]
  change C.hatPair (C.hatTranspose hp1 hpt (C.hatLiftScalar T) (0,y)) (0,x) = C.hatPair (0,y) (0,T x) at he
  simp only [hatPair,mul_zero,zero_add] at he
  exact he

include hp1 hpt in
theorem formPair_unique (y z : C.wLp (-s) q) (h : ∀ x : C.wLp s p, B y x = B z x) : y = z := by
  have h' : ∀ x : ℂ × C.wLp s p, C.hatPair (0,y) x = C.hatPair (0,z) x := by
    intro x
    simp only [hatPair,zero_mul,zero_add]
    exact (C.formBilinear_apply y x.2).symm.trans ((h x.2).trans (C.formBilinear_apply z x.2))
  exact congrArg Prod.snd (C.hatPair_unique hp1 hpt (0,y) (0,z) h')

theorem formTranspose_norm (T : C.wLp s p →L[ℂ] C.wLp s p) : ‖C.formTranspose (q := q) hp1 hpt T‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  apply C.norm_le_of_bil (p := p) hp1 hpt
  intro f
  rw [← C.formBilinear_apply (p := p),C.formTranspose_pair]
  rw [C.formBilinear_apply]
  exact (C.norm_integral_bil_le y (T f)).trans (by calc
    ‖y‖*‖T f‖ ≤ ‖y‖*(‖T‖*‖f‖) := mul_le_mul_of_nonneg_left (T.le_opNorm f) (norm_nonneg _)
    _ = (‖T‖*‖y‖)*‖f‖ := by ring)

theorem formTranspose_sequence_strong (hqt : q ≠ ∞)
    (P : ℕ → C.wLp s p →L[ℂ] C.wLp s p) (φ : ℕ → ContDiffBump (0:V))
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (hφ1 : ∀ n, (φ n).rOut ≤ 1)
    {M : ℝ} (hM : ∀ n, ‖P n‖ ≤ M)
    (hP : ∀ n f, ((P n f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) (f : C.Amb))
    (y : C.wLp (-s) q) : Tendsto (fun n => C.formTranspose hp1 hpt (P n) y) atTop (𝓝 y) := by
  have h := C.cutConvTranspose_sequence_strong (q := q) hp1 hpt hqt P φ hφ hφ1
    (M := max 1 M) (fun n => (C.norm_hatLiftScalar_le (P n)).trans (max_le_max le_rfl (hM n))) hP (0,y)
  exact continuous_snd.continuousAt.tendsto.comp h

end Bost.Lafforgue.Chart
