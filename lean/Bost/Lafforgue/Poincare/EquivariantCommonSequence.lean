module

public import Bost.Lafforgue.Poincare.EquivariantCommonRegularizer
public import Bost.Lafforgue.Poincare.EquivariantRankTest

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

variable {C}

noncomputable def CommonRegularizer.hatP {R φ s p} [Fact (1 ≤ p)] {hz : C.region s p} {A B}
    (r : C.CommonRegularizer R φ s p hz A B) := C.hatLiftScalar r.P

noncomputable def CommonRegularizer.rightD {R φ s p} [Fact (1 ≤ p)] {hz : C.region s p} {A B}
    (r : C.CommonRegularizer R φ s p hz A B) := r.L-C.hatConvGraphDefect hz r.P r.W

theorem CommonRegularizer.hatP_raw {R φ s p} [Fact (1 ≤ p)] {hz : C.region s p} {A B}
    (r : C.CommonRegularizer R φ s p hz A B) (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (r.hatP x) = C.hatCutConvAmb R φ (C.hatEmbed s p x) := Prod.ext rfl (r.raw_P x.2)

theorem CommonRegularizer.P_ae {R φ s p} [Fact (1 ≤ p)] {hz : C.region s p} {A B}
    (r : C.CommonRegularizer R φ s p hz A B) (f : C.wLp s p) :
    ((r.P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut R) φ (f : C.Amb) := by
  rw [r.raw_P]
  exact C.pt_coe_ambOf (C.cutConvRaw_continuous (GraphCutoff.contDiff_cut R).continuous φ
    (C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2)).aestronglyMeasurable

variable (C)

theorem exists_commonRegularizerSequence :
    ∃ (φ : ℕ → ContDiffBump (0:V)) (A B : ℝ)
      (r : ∀ (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hz : C.region s p),
        C.CommonRegularizer ((n:ℝ)+1) (φ n) s p hz A B),
      0 ≤ A ∧ 0 ≤ B ∧ Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) ∧ (∀ n, (φ n).rOut ≤ 1) ∧
      ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hz : C.region s p) (f : C.wLp s p),
        Tendsto (fun n => (r n s p hz).P f) atTop (𝓝 f) := by
  classical
  obtain ⟨A,B,hA,hB,hReg⟩ := C.cutConv_common_reg_exists
  obtain ⟨D,hD,hlocal⟩ := C.chartConv_local_bound
  choose δ hδ hδ1 hδb using fun n : ℕ => hReg ((n:ℝ)+1) (by positivity)
  choose δ' hδ' hδ'1 hρ hloc using fun n : ℕ => hlocal (2*((n:ℝ)+1))
  let t := fun n : ℕ => min (min (δ n) (δ' n)) (1/((n:ℝ)+1))
  have ht (n : ℕ) : 0 < t n := lt_min (lt_min (hδ n) (hδ' n)) (by positivity)
  let φ : ℕ → ContDiffBump (0:V) := fun n => ⟨t n/2,t n,half_pos (ht n),half_lt_self (ht n)⟩
  have hφδ (n : ℕ) : (φ n).rOut ≤ δ n := (min_le_left _ _).trans (min_le_left _ _)
  have hφδ' (n : ℕ) : (φ n).rOut ≤ δ' n := (min_le_left _ _).trans (min_le_right _ _)
  have hφ1 (n : ℕ) : (φ n).rOut ≤ 1 := (hφδ n).trans (hδ1 n)
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (φ n).rOut_pos.le) (fun n => show t n ≤ 1/((n:ℝ)+1) from min_le_right _ _)
    exact ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr (fun n => by rw [one_div]; rfl)
  let r (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hz : C.region s p) := Classical.choice (hδb n (φ n) (hφδ n) s p hz)
  refine ⟨φ,A.toReal,B.toReal,@r,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,hφ,hφ1,?_⟩
  intro s p inst hz f
  apply C.cutConv_sequence_strong (A := D.toReal) hz.2.1 (fun n => (r n s p hz).P) φ hφ hφ1
    (fun n => (r n s p hz).norm_P) ENNReal.toReal_nonneg (fun n => (r n s p hz).P_ae)
  intro n u E hE hu x
  exact C.cutConvRaw_norm_of_bounded hE hu hD (fun x => (abs_of_nonneg (GraphCutoff.cut_nonneg _ x)).le.trans (GraphCutoff.cut_le_one _ x))
    (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (hloc n (φ n) (hφδ' n) u) x

end Chart

end Bost.Lafforgue
