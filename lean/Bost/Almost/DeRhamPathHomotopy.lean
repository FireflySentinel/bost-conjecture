module

public import Bost.Almost.DeRhamParameters
public import Bost.Almost.DeRhamZeroEndpoint
public import Bost.Almost.DeRhamFieldOdd
public import Bost.Almost.DeRhamFieldContractionDefect
public import Bost.Almost.FieldFiberCompact
public import Bost.Almost.DeRhamPathPoint

@[expose] public noncomputable section

open Set Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped ENNReal unitInterval

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)

local instance deRhamPathUnit : ContractiveApproxUnit ℂ :=
  ContractiveApproxUnit.of_isCStar (Criterion.Haar.scalar_isCStar ℂ)

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ Q ℂ)

variable (t a p q : I → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))
    {M : ℝ} (hM : 0 ≤ M) (ht₁ : ∀ z, 0 ≤ t z) (ht₂ : ∀ z, t z ≤ M)

local notation "ρ" => leftJRightWeight t p hp1
local notation "hρ" => ht.prodMk (hp.subtype_mk (fun z => zero_lt_one.trans (hp1 z)))
local notation "σw" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1

local instance deRhamUnitExpP : ∀ z, Fact (1 ≤ ENNReal.ofReal ((ρ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hp1 z).le⟩

local instance deRhamUnitExpQ : ∀ z, Fact (1 ≤ ENNReal.ofReal ((σw z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance deRhamUnitExpHolder : ∀ z, (ENNReal.ofReal ((ρ z).2.val)).HolderConjugate (ENNReal.ofReal ((σw z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local notation "L" => C.orbitLength.scale M hM
local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "A" => C.deRhamFieldAction ρ σw hρ hσ (fun _ : I => rfl) hM ht₁ ht₂
local notation "Γ" => C.deRhamGammaFiberFamily t p q ht hp hq hp1 hq1
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "J" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz
local notation "T" => C.deRhamFieldFredholm t a p q ht ha hp hq hp1 hq1 hz
local notation "S" => (FieldPair.ActionData.sectionGroup F A)
local notation "B" z => (FieldPair.ActionData.fiberGroup F A z)
local notation "hL" => C.deRhamChainField_left_dense t p q ht hp hq hp1 hq1
local notation "hR" => C.deRhamChainField_right_dense t p q ht hp hq hp1 hq1
local notation "hΓsq" => C.deRhamChainGrade_square t p q ht hp hq hp1 hq1
local notation "hΓtr" => C.deRhamChainGrade_translate t p q ht hp hq hp1 hq1 hM ht₁ ht₂
local notation "hOdd" => C.deRhamFieldFredholm_odd t a p q ht ha hp hq hp1 hq1 hz
local notation "hSq" => C.deRhamFieldSquare_compact t a p q ht ha hp hq hp1 hq1 hz

omit [IsTopologicalGroup Q] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))] in
private theorem deRhamField_fiberGroupDefects
    (U : (F).OperatorFamily) (hK : ∀ g : Q, (S).translate g U.sectionOp-U.sectionOp ∈ (F).toBanachPair.compactOperators)
    (hC : Continuous fun g : Q => (S).translate g U.sectionOp-U.sectionOp) (z : I) :
    (∀ g, (B z).translate g (U.fiber z)-U.fiber z ∈ ((F).fiberPair z).compactOperators) ∧
    Continuous fun g => (B z).translate g (U.fiber z)-U.fiber z := by
  let hEval (g : Q) := (U.evaluates.translate A g).sub U.evaluates
  exact ⟨fun g => (hEval g).fiber_compact hL hR (hK g) z,
    FieldPair.Evaluates.continuous_fiber hL hR hEval hC z⟩

omit [IsTopologicalGroup Q] in
private theorem deRhamField_fiberSquare (z : I) :
    composeOperator ((T).fiber z) ((T).fiber z)-operatorId ((F).fiberPair z) ∈ ((F).fiberPair z).compactOperators :=
  (((T).evaluates.comp (T).evaluates).sub FieldPair.Evaluates.id).fiber_compact hL hR hSq z

private theorem deRhamFieldOrdinaryPhase_unit {β : ℝ} (hβ : C.region β 2)
    (ha₀ : a 0=0) (ht₂₀ : t 1=0) (haβ : a 1=β) (hp₂ : p 1=2) (hq₂ : q 1=2)
    (hproper : ∀ R, IsCompact {g : Q | L g≤R})
    (hD : FieldPair.ContinuousCompactDefect ((A).sectionCovariance F) (D).sectionOp)
    (hJ : FieldPair.ContinuousCompactDefect ((A).sectionCovariance F) (J).sectionOp) :
    (iota L (C.deRhamOrdinaryPhaseCycle hβ)).toKK=(scalarBanachUnit L).toKK := by
  have hT : FieldPair.ContinuousCompactDefect ((A).sectionCovariance F) (T).sectionOp :=
    FieldPair.ContinuousCompactDefect.add ((A).sectionCovariance F) hD (FieldPair.ContinuousCompactDefect.comp ((A).sectionCovariance F) hJ
      (FieldPair.ContinuousCompactDefect.comp ((A).sectionCovariance F) hD hJ))
  let hTf := C.deRhamField_fiberGroupDefects t p q ht hp hq hp1 hq1 hM ht₁ ht₂ T hT.compact hT.continuous
  let hSqf := C.deRhamField_fiberSquare t a p q ht ha hp hq hp1 hq1 hz
  let x := (F).fiberCycle A (Γ).fiber (T).fiber (Γ).module_fiber (T).module_fiber hΓsq hΓtr hOdd
    (fun z => (hTf z).1) (fun z => (hTf z).2) hSqf
  have h01 : (x 0).toKK=(x 1).toKK := BanachCycle.toKK_eq_of_homotopy
    ((F).fieldHomotopy A (Γ).sectionOp (T).sectionOp (Γ).fiber (T).fiber (Γ).evaluates (T).evaluates
      (Γ).module_fiber (T).module_fiber hΓsq hΓtr hOdd hT.compact hT.continuous hSq
      hL hR (fun z => (hTf z).1) (fun z => (hTf z).2) hSqf)
  have h0 : (x 0).toKK=(scalarBanachUnit L).toKK :=
    C.deRhamFieldZero_toKK t a p q ht ha hp hq hp1 hq1 hz hM ht₁ ht₂ 0 ha₀
      hΓtr hOdd (fun z => (hTf z).1) (fun z => (hTf z).2) hSqf
  let P := (FieldPair.OperatorFamily.id.sub ((D).comp J)).sub ((J).comp D)
  have hP := P.evaluates.fiber_compact hL hR
    (C.deRhamFieldCohomologyProjection_compact t a p q ht ha hp hq hp1 hq1 hz) (1:I)
  have hSrc (b : ℂ) : (x 1).cov.sourceOperator b=b • operatorId (x 1).E :=
    scalarSourceCov_source α ((F).fiberPair 1) (B 1) b
  have hProj : composeOperator ((D).fiber 1) ((J).fiber 1)+composeOperator ((J).fiber 1) ((D).fiber 1)-
      operatorId ((F).fiberPair 1) ∈ ((F).fiberPair 1).compactOperators := by
    have he : composeOperator ((D).fiber 1) ((J).fiber 1)+composeOperator ((J).fiber 1) ((D).fiber 1)-
        operatorId ((F).fiberPair 1) = -(P.fiber 1) := by
      change _ = -(operatorId ((F).fiberPair 1)-composeOperator ((D).fiber 1) ((J).fiber 1)-
        composeOperator ((J).fiber 1) ((D).fiber 1))
      abel
    rw [he]
    exact ((F).fiberPair 1).compactOperators.neg_mem hP
  have hJf := C.deRhamField_fiberGroupDefects t p q ht hp hq hp1 hq1 hM ht₁ ht₂ J hJ.compact hJ.continuous 1
  have hIn : (x 1).InE ((D).fiber 1) ((J).fiber 1) :=
    ⟨⟨(J).module_fiber 1, C.deRhamFieldJ_odd t a p q ht ha hp hq hp1 hq1 hz 1,
      scalarSourceCov_defects α ((F).fiberPair 1) (B 1) ((J).fiber 1) hJf.1 hJf.2⟩,
      scalarCompact_negligible (x 1) hSrc hProj⟩
  have hp₂' : ENNReal.ofReal (p 1)=(2:ℝ≥0∞) := by rw [hp₂]; norm_num
  have hq₂' : ENNReal.ofReal (q 1)=(2:ℝ≥0∞) := by rw [hq₂]; norm_num
  have hn := C.deRhamFieldCorrectionCount_ne_zero t a p q ht ha hp hq hp1 hq1
  have hA : ‖((a 1/C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1:ℝ):ℂ) •
      C.rhoWedgeOp (t 1) (ENNReal.ofReal (p 1)) * C.KOp (s := t 1) ENNReal.ofReal_ne_top‖ < 1 :=
    C.deRhamFieldAmbientBound t a p q ht ha hp hq hp1 hq1 (1:I)
  have h1 : (x 1).toKK=(iota L (C.deRhamOrdinaryPhaseCycle hβ)).toKK := by
    refine C.deRhamPoint_toKK (u := t 1) (p₀ := ENNReal.ofReal (p 1)) (q₀ := ENNReal.ofReal (q 1))
      (b := a 1) (β := β) ht₂₀ hp₂' hq₂' (ht₁ 1) ENNReal.ofReal_ne_top haβ hβ
      (C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1) hn
      (C.deRhamFieldGraphBound t a p q ht ha hp hq hp1 hq1 (1:I)) hA hproper
      (x 1) (ContinuousLinearEquiv.refl ℂ _) (ContinuousLinearEquiv.refl ℂ _)
      ?hLP ?hRP ?hLS ?hRS ?hP ?hGR ?hGam hSrc ((D).fiber 1) ((J).fiber 1)
      ((D).module_fiber 1) hIn ?hY ((D).fiber 1).2
      (C.deRhamFieldCorrectedDifferential_right t a p q ht ha hp hq hp1 hq1 1) ?hDi
    case hLP => intro b v; rfl
    case hRP => intro b w; rfl
    case hLS => intro b v; rfl
    case hRS => intro b w; rfl
    case hP => intro v w; rfl
    case hGR => intro g w; rfl
    case hGam => intro w; rfl
    case hY => rfl
    case hDi => exact fun _ => rfl
  exact h1.symm.trans (h01.symm.trans h0)

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q) (i : ℕ) {β : ℝ} (hβ : C.region β 2)

local instance deRhamDividedUnit : ContractiveApproxUnit ℂ :=
  ContractiveApproxUnit.of_isCStar (Criterion.Haar.scalar_isCStar ℂ)

local notation "s" => (1/((i:ℝ)+1))
local notation "hs" => (Nat.one_div_pos_of_nat : 0 < s)

def deRhamPathBase : ℝ := Exists.choose (C.exists_deRhamPathExponent (hs) hβ)

omit [MeasurableSpace V] [BorelSpace V] [IsTopologicalGroup Q] in
theorem deRhamPathBase_spec : 1 < C.deRhamPathBase i hβ ∧
    C.region (s) (ENNReal.ofReal (C.deRhamPathBase i hβ)) ∧
    C.region β (ENNReal.ofReal (C.deRhamPathBase i hβ)) :=
  Exists.choose_spec (C.exists_deRhamPathExponent (hs) hβ)

local notation "p₀" => C.deRhamPathBase i hβ
local notation "hp₀" => C.deRhamPathBase_spec i hβ
local notation "t" => deRhamPathWeight s
local notation "a" => deRhamPathTwist β
local notation "p" => deRhamPathExponent p₀
local notation "q" => deRhamPathDualExponent p₀
local notation "ht" => continuous_deRhamPathWeight s
local notation "ha" => continuous_deRhamPathTwist β
local notation "hp" => continuous_deRhamPathExponent p₀
local notation "hq" => continuous_deRhamPathDualExponent (And.left hp₀)
local notation "hp1" => deRhamPathExponent_one_lt (And.left hp₀)
local notation "hq1" => deRhamPathDualExponent_one_lt (And.left hp₀)
local notation "hz" => C.deRhamPath_region (And.left hp₀) (And.left (And.right hp₀)) (And.right (And.right hp₀)) hβ
local notation "ρ" => leftJRightWeight t p hp1
local notation "hρ" => Continuous.prodMk ht (Continuous.subtype_mk hp (fun z => zero_lt_one.trans (hp1 z)))
local notation "σw" => leftJWeight t q hq1
local notation "hσ" => continuous_leftJWeight t q ht hq hq1
local notation "L" => dividedLength C.orbitLength i

local instance deRhamPath_factP : ∀ z, Fact (1 ≤ ENNReal.ofReal (p z)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hp1 z).le⟩

local instance deRhamPath_factQ : ∀ z, Fact (1 ≤ ENNReal.ofReal (q z)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance deRhamPath_holder : ∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)) :=
  deRhamPath_holderConjugate hp₀.1

local instance deRhamPath_factRight : ∀ z, Fact (1 ≤ ENNReal.ofReal ((ρ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hp1 z).le⟩

local instance deRhamPath_factLeft : ∀ z, Fact (1 ≤ ENNReal.ofReal ((σw z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance deRhamPath_holderWeight : ∀ z, (ENNReal.ofReal ((ρ z).2.val)).HolderConjugate
    (ENNReal.ofReal ((σw z).2.val)) :=
  fun z => inferInstanceAs ((ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z)))

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "A" => C.deRhamFieldAction ρ σw hρ hσ (fun _ : I => rfl)
  (le_of_lt hs) (deRhamPathWeight_nonneg (le_of_lt hs)) (deRhamPathWeight_le (le_of_lt hs))
local notation "W" => (FieldPair.ActionData.sectionCovariance F A)
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "J" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz

private theorem deRhamDividedPathDefects :
    FieldPair.ContinuousCompactDefect W (D).sectionOp ∧ FieldPair.ContinuousCompactDefect W (J).sectionOp := by
  have ht₁ := deRhamPathWeight_nonneg (hs).le
  have ht₂ := deRhamPathWeight_le (hs).le
  refine ⟨C.deRhamFieldDifferentialDefect t a p q ht ha hp hq hp1 hq1 (hs).le ht₁ ht₂,
    C.deRhamFieldContractionDefect_threeStage t a p q ht ha hp hq hp1 hq1 hz (hs).le ht₁ ht₂
      (β := β) (r := s) (l := p₀) (m := Real.conjExponent p₀) ?_⟩
  intro z
  rcases deRhamPath_fixed_twist_or_fixed_weight_exponent s β p₀ z with hz' | ⟨ht',hp'⟩
  · exact Or.inl hz'
  · exact Or.inr ⟨ht',hp',congrArg Real.conjExponent hp'⟩

theorem deRhamDividedOrdinaryPhase_unit (hProper : IsProperMap (fun g : Q => g • (0 : V))) :
    (iota L (C.deRhamOrdinaryPhaseCycle hβ)).toKK=(scalarBanachUnit L).toKK := by
  have hDefect := C.deRhamDividedPathDefects i hβ
  exact C.deRhamFieldOrdinaryPhase_unit t a p q ht ha hp hq hp1 hq1 hz (hs).le
    (deRhamPathWeight_nonneg (hs).le) (deRhamPathWeight_le (hs).le) hβ (deRhamPathTwist_zero β)
    (deRhamPathWeight_one s) (deRhamPathTwist_one β) (deRhamPathExponent_one p₀) (deRhamPathDualExponent_one p₀)
    (C.isCompact_dividedOrbitLength hProper i) hDefect.1 hDefect.2

end Bost.Lafforgue.Chart
