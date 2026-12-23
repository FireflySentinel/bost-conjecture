module

public import Bost.Lafforgue.Poincare.EquivariantCommonRegularizer
public import Bost.Lafforgue.Poincare.EquivariantGraphRegularizerSequence

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)

variable {R : ℝ} {φ : ContDiffBump (0:V)} {A B : ℝ} (J : C.CommonRegularizer R φ s p hz A B)

theorem commonRegularizer_raw_W (f : C.wLp s p) : (J.W f : C.Amb) = C.cutConvWedgeAmb R φ f := by
  have he := congrArg Prod.snd (J.raw_L (0,f))
  have hf := congrArg Prod.snd (J.raw_R (0,f))
  change ((J.L (0,f)).2 : C.Amb) = C.cutConvDerivAmb R φ f + C.cutConvWedgeAmb R φ f + (0:ℂ) • C.oneAmb at he
  have he' : ((J.L (0,f)).2 : C.Amb) = C.cutConvDerivAmb R φ f + C.cutConvWedgeAmb R φ f := he.trans
    ((congrArg (fun w : C.Amb => C.cutConvDerivAmb R φ f + C.cutConvWedgeAmb R φ f + w) (zero_smul ℂ C.oneAmb)).trans (add_zero _))
  change (((J.L (0,f)).2 - (J.W f + (0:ℂ) • (C.oneW hz-J.P (C.oneW hz))) : C.wLp s p) : C.Amb) =
    C.cutConvDerivAmb R φ f + (0:ℂ) • C.cutConvAmb R φ C.oneAmb at hf
  have hg : J.W f + (0:ℂ) • (C.oneW hz-J.P (C.oneW hz)) = J.W f := (congrArg (J.W f+·) (zero_smul ℂ (C.oneW hz-J.P (C.oneW hz)))).trans (add_zero _)
  have hi : C.cutConvDerivAmb R φ f + (0:ℂ) • C.cutConvAmb R φ C.oneAmb = C.cutConvDerivAmb R φ f :=
    (congrArg (fun z : C.Amb => C.cutConvDerivAmb R φ f+z) (zero_smul ℂ (C.cutConvAmb R φ C.oneAmb))).trans (add_zero _)
  let V0 := (J.L (0,f)).2
  let W0 := J.W f
  let D0 := C.cutConvDerivAmb R φ f
  let U0 := C.cutConvWedgeAmb R φ f
  have hf' : (V0 : C.Amb) - (W0 : C.Amb) = D0 :=
    (congrArg (fun z : C.wLp s p => (V0-z : C.Amb)) hg).symm.trans (hf.trans hi)
  have hU : D0+U0-(W0:C.Amb) = D0 := (congrArg (fun z : C.Amb => z-(W0:C.Amb)) he').symm.trans hf'
  have hg' : D0 + (U0-(W0:C.Amb)) = D0 + 0 := (add_sub_assoc _ _ _).symm.trans (hU.trans (add_zero _).symm)
  exact (sub_eq_zero.mp (add_left_cancel hg')).symm

theorem commonRegularizer_graph (x : C.wLp s p × C.wLp s p) (hx : x ∈ C.Edom s p) :
    (J.P x.1,J.P x.2+J.W x.1) ∈ C.Edom s p := by
  let z : (ℂ × C.wLp s p) × (ℂ × C.wLp s p) := ((0,x.1),(0,x.2))
  have hz' : z ∈ C.Ehat s p := (C.mem_Ehat_iff hz _).2 ⟨rfl,by simpa [z] using hx⟩
  have he := J.graph_R z hz'
  have hh := J.graph_L z.1
  have he' : (J.L z.1) = C.hatLiftScalar J.P z.2 + C.hatConvGraphDefect hz J.P J.W z.1 := by
    rw [sub_apply] at he
    calc _ = (J.L z.1-(C.hatConvGraphDefect hz J.P J.W) z.1)+(C.hatConvGraphDefect hz J.P J.W) z.1 := (sub_add_cancel _ _).symm
      _ = _ := congrArg (· + (C.hatConvGraphDefect hz J.P J.W) z.1) he.symm
  rw [he'] at hh
  have h := (C.mem_Ehat_iff hz _).1 hh
  simpa [z,hatLiftScalar,hatConvGraphDefect] using h.2

theorem exists_commonRegularizer_sequence :
    ∃ (A B : ℝ) (φ : ℕ → ContDiffBump (0:V)), ∃ (J : ∀ n : ℕ, C.CommonRegularizer ((n:ℝ)+1) (φ n) s p hz A B),
      Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) ∧ (∀ n, (φ n).rOut ≤ 1) ∧
      ∀ f, Tendsto (fun n => (J n).P f) atTop (𝓝 f) := by
  obtain ⟨A,B,hA,hB,hreg⟩ := C.cutConv_common_reg_exists
  obtain ⟨D,hD,hlocal⟩ := C.chartConv_local_bound
  choose δ hδ hδ1 hδb using fun n : ℕ => hreg ((n:ℝ)+1) (by positivity)
  choose δ' hδ' hδ'1 hρ hloc using fun n : ℕ => hlocal (2*((n:ℝ)+1))
  let r := fun n : ℕ => min (min (δ n) (δ' n)) (1/((n:ℝ)+1))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; exact lt_min (lt_min (hδ n) (hδ' n)) (by positivity)
  let φ : ℕ → ContDiffBump (0:V) := fun n => ⟨r n/2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have hφδ (n : ℕ) : (φ n).rOut ≤ δ n := (min_le_left _ _).trans (min_le_left _ _)
  have hφδ' (n : ℕ) : (φ n).rOut ≤ δ' n := (min_le_left _ _).trans (min_le_right _ _)
  have hφ1 (n : ℕ) : (φ n).rOut ≤ 1 := (hφδ n).trans (hδ1 n)
  let J (n : ℕ) := (hδb n (φ n) (hφδ n) s p hz).some
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (φ n).rOut_pos.le) (fun n => show r n ≤ 1/((n:ℝ)+1) from min_le_right _ _)
    exact ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr (fun n => by rw [one_div]; rfl)
  refine ⟨A.toReal,B.toReal,φ,J,hφ,hφ1,?_⟩
  have hP : ∀ n f, (((J n).P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut ((n:ℝ)+1)) (φ n) (f : C.Amb) := by
    intro n f
    rw [(J n).raw_P f]
    exact C.pt_coe_ambOf (C.cutConvRaw_continuous (GraphCutoff.contDiff_cut _).continuous (φ n) (C.locallyIntegrable_of_memLp_wt Fact.out hz.2.1 f.2)).aestronglyMeasurable
  apply C.cutConv_sequence_strong hz.2.1 (fun n => (J n).P) φ hφ hφ1 (fun n => (J n).norm_P) ENNReal.toReal_nonneg hP
  intro n f E hE hf x
  exact C.cutConvRaw_norm_of_bounded hE hf hD (fun x => (abs_of_nonneg (GraphCutoff.cut_nonneg _ x)).le.trans (GraphCutoff.cut_le_one _ x))
    (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (hloc n (φ n) (hφδ' n) f) x

end Bost.Lafforgue.Chart
