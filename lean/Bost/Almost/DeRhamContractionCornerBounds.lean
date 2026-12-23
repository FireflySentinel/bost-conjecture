module

public import Bost.Almost.DeRhamContractionPolynomial
public import Bost.Almost.GraphGroup
public import Bost.Lafforgue.Poincare.EquivariantParamNeighborhood

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : C.region s p) (g₀ : Q)

private def OpsLocallyBounded (f : Q → C.CompatibleOperator) : Prop :=
  ∃ M ≥ 0, ∀ᶠ g in 𝓝 g₀, ‖(f g).op s p hs‖ ≤ M

local notation "Bounded " f:max => C.OpsLocallyBounded hs g₀ f

private theorem opsLocallyBounded_const (T : C.CompatibleOperator) : Bounded (fun _ => T) :=
  ⟨‖T.op s p hs‖,norm_nonneg _,Eventually.of_forall fun _ => le_rfl⟩

private theorem opsLocallyBounded_add {f h : Q → C.CompatibleOperator} (hf : Bounded f) (hh : Bounded h) :
    Bounded (fun g => (f g).add (h g)) := by
  obtain ⟨M,hM,hf⟩ := hf
  obtain ⟨N,hN,hh⟩ := hh
  refine ⟨M+N,add_nonneg hM hN,?_⟩
  filter_upwards [hf,hh] with g hg hg'
  exact (norm_add_le _ _).trans (add_le_add hg hg')

private theorem opsLocallyBounded_sub {f h : Q → C.CompatibleOperator} (hf : Bounded f) (hh : Bounded h) :
    Bounded (fun g => (f g).sub (h g)) := by
  obtain ⟨M,hM,hf⟩ := hf
  obtain ⟨N,hN,hh⟩ := hh
  refine ⟨M+N,add_nonneg hM hN,?_⟩
  filter_upwards [hf,hh] with g hg hg'
  exact (norm_sub_le _ _).trans (add_le_add hg hg')

private theorem opsLocallyBounded_comp {f h : Q → C.CompatibleOperator} (hf : Bounded f) (hh : Bounded h) :
    Bounded (fun g => (f g).comp (h g)) := by
  obtain ⟨M,hM,hf⟩ := hf
  obtain ⟨N,hN,hh⟩ := hh
  refine ⟨M*N,mul_nonneg hM hN,?_⟩
  filter_upwards [hf,hh] with g hg hg'
  exact (opNorm_comp_le _ _).trans (mul_le_mul hg hg' (norm_nonneg _) hM)

private theorem opsLocallyBounded_weight (a : ℝ) : Bounded (C.compatibleChartWeight a) := by
  let w : Q → (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) := fun g => C.hatWeightOp a g
  have hw : ContinuousAt w g₀ := (C.hatWeightOp_continuousAt (s := s) (p := p) (a,g₀)).comp
    ((continuous_const (y := a)).prodMk continuous_id).continuousAt
  refine ⟨‖w g₀‖+1,by positivity,?_⟩
  exact hw.norm.eventually (Iic_mem_nhds (lt_add_one _))

private theorem norm_compatibleChartAction_le (g : Q) :
    ‖(C.compatibleChartAction g).op s p hs‖ ≤ Real.exp (|s| * C.orbitLength g) := by
  apply opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  exact C.norm_hatFormAct_le s p g x

private theorem opsLocallyBounded_actions :
    Bounded (C.compatibleChartAction) ∧ Bounded (fun g => C.compatibleChartAction g⁻¹) := by
  let L := C.orbitLength g₀ + 1
  have hl : ∀ᶠ g in 𝓝 g₀, C.orbitLength g ≤ L :=
    C.orbitLength.continuous_toFun.continuousAt.eventually (Iic_mem_nhds (lt_add_one _))
  let M := Real.exp (|s| * L)
  have hm : 0 ≤ M := (Real.exp_pos _).le
  have hc (g : Q) (hg : C.orbitLength g ≤ L) : ‖(C.compatibleChartAction g).op s p hs‖ ≤ M :=
    (C.norm_compatibleChartAction_le hs g).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg (abs_nonneg _)))
  exact ⟨⟨M,hm,hl.mono hc⟩,⟨M,hm,hl.mono fun g hg => hc g⁻¹ (by simpa only [C.orbitLength.inv] using hg)⟩⟩

private theorem opsLocallyBounded_conjugation (a : ℝ) (T : C.CompatibleOperator) :
    Bounded (fun g => C.compatibleTwistedConj a g T) := by
  obtain ⟨hA,hI⟩ := C.opsLocallyBounded_actions hs g₀
  exact C.opsLocallyBounded_comp hs g₀ (C.opsLocallyBounded_weight hs g₀ (-a))
    (C.opsLocallyBounded_comp hs g₀ hA (C.opsLocallyBounded_comp hs g₀ (C.opsLocallyBounded_const hs g₀ T)
      (C.opsLocallyBounded_comp hs g₀ hI (C.opsLocallyBounded_weight hs g₀ a))))

theorem contractionGroupFirstPolynomial_cornerBound (a : ℝ) (n N : ℕ) (T : C.CompatibleOperator) :
    ∃ M ≥ 0, ∀ᶠ g in 𝓝 g₀, ‖((C.contractionGroupFirstPolynomial a n N g).sub T).op s p hs‖ ≤ M := by
  let J := C.compatibleCorrectedContractionPolynomial C.compatibleDeRhamHomotopy a n N
  exact C.opsLocallyBounded_sub hs g₀ (C.opsLocallyBounded_sub hs g₀
    (C.opsLocallyBounded_conjugation hs g₀ a J) (C.opsLocallyBounded_const hs g₀ J))
    (C.opsLocallyBounded_const hs g₀ T)

theorem contractionGroupSecondPolynomial_cornerBound (a : ℝ) (n N : ℕ) (T : C.CompatibleOperator) :
    ∃ M ≥ 0, ∀ᶠ g in 𝓝 g₀, ‖((C.contractionGroupSecondPolynomial a n N g).sub T).op s p hs‖ ≤ M := by
  let J := C.compatibleCorrectedContractionPolynomial C.compatibleDeRhamHomotopy a n N
  let P := C.compatibleCorrectedContractionPolynomial C.compatibleDeRhamProjection a n N
  let B := ((C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).shift a).toCompatible
  have hJ := C.opsLocallyBounded_const hs g₀ J
  have hP := C.opsLocallyBounded_const hs g₀ P
  have hB := C.opsLocallyBounded_const hs g₀ B
  have hJg := C.opsLocallyBounded_conjugation hs g₀ a J
  have hPg := C.opsLocallyBounded_conjugation hs g₀ a P
  have hBg := C.opsLocallyBounded_conjugation hs g₀ a B
  have h₁ := C.opsLocallyBounded_sub hs g₀ (C.opsLocallyBounded_comp hs g₀ hJ hB)
    (C.opsLocallyBounded_comp hs g₀ hJg hBg)
  have h₂ := C.opsLocallyBounded_sub hs g₀ hP hPg
  have h₃ := C.opsLocallyBounded_sub hs g₀ (C.opsLocallyBounded_comp hs g₀ hB hJ)
    (C.opsLocallyBounded_comp hs g₀ hBg hJg)
  exact C.opsLocallyBounded_sub hs g₀ (C.opsLocallyBounded_add hs g₀ (C.opsLocallyBounded_add hs g₀ h₁ h₂) h₃)
    (C.opsLocallyBounded_const hs g₀ T)

theorem compatibleOperator_normAt_eventually_small {o : ℝ × ℝ} {d H A η : ℝ} (F : Q → C.CompatibleOperator)
    (hd : 0 < d) (hH : 0 ≤ H) (hbox : ∀ x ∈ interpBox o d, C.interpRegion x ∧ |x.1| ≤ H)
    (hA : 0 < A) (hη : 8*Real.exp (4*H)*A < η)
    (hc : ∀ᶠ g in 𝓝 g₀, (F g).normAt C o ≤ A)
    (hb : ∀ x, C.interpRegion x → ∃ M ≥ 0, ∀ᶠ g in 𝓝 g₀, (F g).normAt C x ≤ M) :
    ∃ d' > 0, ∀ᶠ g in 𝓝 g₀, ∀ x ∈ interpBox o d', (F g).normAt C x ≤ η := by
  have hc' (i j : Bool) := hb _ (hbox _ (interpCorner_mem_box _ hd.le i j)).1
  choose M hM hMb using hc'
  let N := M false false + M false true + M true false + M true true + 1
  have hN : 0 < N := by dsimp [N]; positivity [hM false false,hM false true,hM true false,hM true true]
  have hMN (i j : Bool) : M i j ≤ N := by
    dsimp [N]
    cases i <;> cases j <;> linarith only [hM false false,hM false true,hM true false,hM true true]
  exact CompatibleOperator.normAt_eventually_small_of_bounds C F hd hH hbox hA hη hN hc
    (fun i j => (hMb i j).mono fun _ h => h.trans (hMN i j))

end Bost.Lafforgue.Chart
