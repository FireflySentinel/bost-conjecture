module

public import Bost.Lafforgue.Poincare.EquivariantSmoothRegularizer
public import Bost.Lafforgue.Poincare.EquivariantCompactDual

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

theorem cutConv_sequence_strong {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (P : ℕ → C.wLp s p →L[ℂ] C.wLp s p) (φ : ℕ → ContDiffBump (0:V))
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (hφ1 : ∀ n, (φ n).rOut ≤ 1)
    {M A : ℝ} (hM : ∀ n, ‖P n‖ ≤ M) (hA : 0 ≤ A)
    (hPb : ∀ n (f : C.wLp s p), ((P n f : C.Amb) : V → Lam V) =ᵐ[C.vol]
      C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) (f : C.Amb))
    (hAb : ∀ (n : ℕ) (f : V → Lam V) D, 0 ≤ D → (∀ x, ‖f x‖ ≤ D) →
      ∀ x, ‖C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) f x‖ ≤ A*D) :
    ∀ f : C.wLp s p, Tendsto (fun n => P n f) atTop (𝓝 f) := by
  refine strong_approximation_of_dense (C.dense_test hpt) P (.of_forall hM) ?_
  rintro f ⟨ω,hω,hf⟩
  let u := C.frmT ω
  have hu := C.pt_isTest_continuous ω hω
  have huc := C.pt_isTest_hasCompactSupport ω hω
  obtain ⟨D,hD⟩ := hu.bounded_above_of_compact_support huc
  have h0 : 0 ≤ |D| := abs_nonneg D
  have hD' (x : V) : ‖u x‖ ≤ |D| := (hD x).trans (le_abs_self _)
  have hLim := C.cutConvRaw_test_tendsto (s := s) (p := p) (ne_of_gt (zero_lt_one.trans_le Fact.out)) hpt hφ hφ1 hu huc
    (M := (A+1)*|D|) (by positivity) fun n x =>
      (norm_sub_le _ _).trans (by rw [add_mul,one_mul]; exact add_le_add (hAb n u |D| h0 hD' x) (hD' x))
  have hcoe : ((f : C.Amb) : V → Lam V) =ᵐ[C.vol] u := by
    rw [hf]
    exact C.pt_coe_ambOf hu.aestronglyMeasurable
  have he (n : ℕ) : ‖P n f-f‖ = (eLpNorm (fun x => wt s x • (C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) u x-u x)) p C.vol).toReal := by
    rw [C.norm_wLp]
    congr 1
    apply eLpNorm_congr_ae
    have h1 := hPb n f
    have h2 := C.chartConvRaw_congr (φ n) hcoe
    change (fun x => wt s x • (((P n f-f : C.wLp s p) : C.Amb) x)) =ᵐ[C.vol] _
    rw [Submodule.coe_sub]
    filter_upwards [h1,hcoe,AEEqFun.coeFn_sub (P n f : C.Amb) (f : C.Amb)] with x hx hfx hs
    rw [hs,Pi.sub_apply,hx,hfx]
    simp only [cutConvRaw,h2]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLim).congr fun n => (he n).symm

end Chart

end Bost.Lafforgue
