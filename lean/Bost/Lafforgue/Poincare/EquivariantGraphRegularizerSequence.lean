module

public import Bost.Lafforgue.Poincare.EquivariantRegularizerGraph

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

theorem exists_cutConv_regularizer_sequence {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    ∃ (P W : ℕ → C.wLp s p →L[ℂ] C.wLp s p) (φ : ℕ → ContDiffBump (0:V)) (A B : ℝ),
      (∀ n, ‖P n‖ ≤ A) ∧ (∀ n, ‖W n‖ ≤ B/((n:ℝ)+1)) ∧
      Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) ∧ (∀ n, (φ n).rOut ≤ 1) ∧
      (∀ n f, ((P n f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) (f : C.Amb)) ∧
      (∀ n, CommutatorOn (C.Ehat s p) (C.hatLiftScalar (P n)) (C.hatConvGraphDefect hz (P n) (W n))) ∧
      ∀ f, Tendsto (fun n => P n f) atTop (𝓝 f) := by
  obtain ⟨A,B,hA,hB,hreg⟩ := C.exists_cutConv_graph_regularizer hz
  obtain ⟨D,hD,hlocal⟩ := C.chartConv_local_bound
  choose δ hδ hδ1 hδb using fun n : ℕ => hreg ((n:ℝ)+1) (by positivity)
  choose δ' hδ' hδ'1 hρ hloc using fun n : ℕ => hlocal (2*((n:ℝ)+1))
  let r := fun n : ℕ => min (min (δ n) (δ' n)) (1/((n:ℝ)+1))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; exact lt_min (lt_min (hδ n) (hδ' n)) (by positivity)
  let φ : ℕ → ContDiffBump (0:V) := fun n => ⟨r n/2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have hφδ (n : ℕ) : (φ n).rOut ≤ δ n := (min_le_left _ _).trans (min_le_left _ _)
  have hφδ' (n : ℕ) : (φ n).rOut ≤ δ' n := (min_le_left _ _).trans (min_le_right _ _)
  have hφ1 (n : ℕ) : (φ n).rOut ≤ 1 := (hφδ n).trans (hδ1 n)
  choose P W hP hW hco hG using fun n : ℕ => hδb n (φ n) (hφδ n)
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (φ n).rOut_pos.le) (fun n => show r n ≤ 1/((n:ℝ)+1) from min_le_right _ _)
    exact ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr (fun n => by rw [one_div]; rfl)
  refine ⟨P,W,φ,A,B,hP,hW,hφ,hφ1,hco,hG,?_⟩
  apply C.cutConv_sequence_strong hz.2.1 P φ hφ hφ1 hP ENNReal.toReal_nonneg hco
  intro n f E hE hf x
  exact C.cutConvRaw_norm_of_bounded hE hf hD (fun x => (abs_of_nonneg (GraphCutoff.cut_nonneg _ x)).le.trans (GraphCutoff.cut_le_one _ x))
    (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (hloc n (φ n) (hφδ' n) f) x

theorem hatLiftScalar_sequence_strong {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : ℕ → C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ f, Tendsto (fun n => P n f) atTop (𝓝 f)) :
    ∀ x, Tendsto (fun n => C.hatLiftScalar (P n) x) atTop (𝓝 x) := by
  intro x
  exact tendsto_const_nhds.prodMk_nhds (hP x.2)

theorem hatConvGraphDefect_sequence_tendsto {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (P W : ℕ → C.wLp s p →L[ℂ] C.wLp s p) {B : ℝ}
    (hW : ∀ n, ‖W n‖ ≤ B/((n:ℝ)+1))
    (hP : ∀ f, Tendsto (fun n => P n f) atTop (𝓝 f)) :
    Tendsto (fun n => C.hatConvGraphDefect hz (P n) (W n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => (C.norm_hatConvGraphDefect_le hz (P n) (W n)).trans
    (add_le_add (hW n) le_rfl))
  have h₁ : Tendsto (fun n : ℕ => B/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul B)
  have h₂ := ((hP (C.oneW hz)).const_sub (C.oneW hz)).norm
  simpa only [sub_self,norm_zero,add_zero] using h₁.add h₂

end Chart

end Bost.Lafforgue
