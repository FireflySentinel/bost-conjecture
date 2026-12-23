module

public import Bost.MeyerNest.DeRhamStabilizerPhase
public import Bost.MeyerNest.ScalarPhaseClass
public import Bost.KK.Pullback
public import Bost.LocallyCompact.KasparovContinuousConjugation

@[expose] public noncomputable section

open CategoryTheory MeasureTheory ContinuousLinearMap Bost.KK Bost.KK.ScalarIndex
open scoped ENNReal ComplexOrder

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance stabilizerClassExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance stabilizerClassCStar : Fact (Bost.Statement.IsCStar ℂ ℂ) :=
  ⟨Bost.Criterion.Haar.scalar_isCStar ℂ⟩
local instance stabilizerClassStar {H : Type*} [Group H] :
    (IsometricAction.trivial : IsometricAction ℂ H ℂ).PreservesStar := ⟨fun _ _ => rfl⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance stabilizerClassInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance stabilizerClassComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

omit [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q] in
private theorem deRhamHilbertPhase_translate_stabilizer (g : Q) (hg : g • (0 : V) = 0) :
    scalarFredholmTranslate C.deRhamHilbertAct g (C.deRhamHilbertPhase hs) = C.deRhamHilbertPhase hs := by
  let F := C.deRhamHilbertPhase hs
  let U := C.deRhamHilbertGroupOperator g
  let W := C.deRhamHilbertGroupOperator g⁻¹
  have hu : U*W = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change C.deRhamHilbertAct g (C.deRhamHilbertAct g⁻¹ x) = x
    rw [← C.deRhamHilbertAct_mul,mul_inv_cancel,C.deRhamHilbertAct_one]
  change U*F*W = F
  rw [← (C.deRhamHilbertPhase_commutes_stabilizer hs g hg).eq,mul_assoc,hu,mul_one]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q] in
theorem deRhamOrdinaryPhaseClass_pullback_stabilizer (q : G →* Q) (hq : Continuous q)
    (hfix : ∀ g : G, q g • (0 : V) = 0) :
    let X := trivialCoeffObj (𝕜:=ℂ) (G:=G) ℂ
    cls (X := X) (Y := X) ((C.deRhamOrdinaryPhaseCycle hs).pullbackGroup q hq) = 𝟙 X := by
  let e : Lam V ≃L[ℂ] Fin (Module.finrank ℂ (Lam V)) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let : SecondCountableTopology (Lam V) := e.toHomeomorph.secondCountableTopology
  let : Fact (2 ≠ (∞ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology L2 := Lp.SecondCountableTopology
  let U (g : G) := C.deRhamHilbertAct (q g)
  have hU₁ (x : L2) : U 1 x = x := by
    change C.deRhamHilbertAct (q 1) x = x
    rw [map_one,C.deRhamHilbertAct_one]
  have hU₂ (g h : G) (x : L2) : U (g*h) x = U g (U h x) := by
    change C.deRhamHilbertAct (q (g*h)) x = _
    rw [map_mul]
    exact C.deRhamHilbertAct_mul (q g) (q h) x
  have hCont (x : L2) : Continuous fun g : G => U g x := (C.deRhamHilbertAct_continuous x).comp hq
  have hΓG (g : G) : scalarFredholmTranslate U g C.deRhamParityOperator = C.deRhamParityOperator := by
    unfold scalarFredholmTranslate
    change C.deRhamHilbertGroupOperator (q g)*C.deRhamParityOperator*C.deRhamHilbertGroupOperator (q g⁻¹) = _
    rw [map_inv]
    exact C.deRhamHilbertParity_translate (q g)
  have hFG (g : G) : scalarFredholmTranslate U g (C.deRhamHilbertPhase hs) = C.deRhamHilbertPhase hs := by
    unfold scalarFredholmTranslate
    change C.deRhamHilbertGroupOperator (q g)*C.deRhamHilbertPhase hs*C.deRhamHilbertGroupOperator (q g⁻¹) = _
    rw [map_inv]
    exact C.deRhamHilbertPhase_translate_stabilizer hs (q g) (hfix g)
  exact ScalarPhaseClass.kernelPhaseCycle_class U hU₁ hU₂ hCont C.deRhamHilbert_countablyGenerated
    (C.deRhamKernelUnit hs) (C.deRhamKernelUnit_norm hs) (fun g => C.deRhamKernelUnit_fixed hs (q g) (hfix g))
    C.deRhamParityOperator (C.deRhamHilbertPhase hs) C.deRhamHilbertParity_selfAdjoint
    (C.deRhamHilbertPhase_selfAdjoint hs) C.deRhamHilbertParityOperator_sq (C.deRhamHilbertPhase_odd hs)
    hΓG hFG (C.deRhamKernelUnit_even hs) (C.deRhamHilbertPhase_on_unit hs)
    (C.deRhamHilbertPhase_unit_square hs)

omit [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q] in
theorem deRhamOrdinaryPhaseClass_pullback_fixed (q : G →* Q) (hq : Continuous q) (p : V)
    (hfix : ∀ g : G, q g • p = p) :
    let X := trivialCoeffObj (𝕜:=ℂ) (G:=G) ℂ
    cls (X := X) (Y := X) ((C.deRhamOrdinaryPhaseCycle hs).pullbackGroup q hq) = 𝟙 X := by
  let u := (C.sec p)⁻¹
  let q' := Bost.Analytic.conjugateGroupHom u q
  have hq' := Bost.Analytic.ContinuousKasparovCycle.continuous_conjugateGroupHom q hq u
  have hf (g : G) : q' g • (0:V) = 0 := by
    change ((C.sec p)⁻¹ * q g * ((C.sec p)⁻¹)⁻¹) • (0:V) = 0
    rw [mul_smul,mul_smul,inv_inv,C.sec_smul_zero,hfix]
    exact (congrArg ((C.sec p)⁻¹ • ·) (C.sec_smul_zero p).symm).trans (inv_smul_smul _ _)
  let c := C.deRhamOrdinaryPhaseCycle hs
  let c' := c.transportContinuousConjugateRestriction q hq u
  let X := trivialCoeffObj (𝕜:=ℂ) (G:=G) ℂ
  have h₀ : cls (X:=X) (Y:=X) (c.pullbackGroup q' hq') = cls (X:=X) (Y:=X) c' :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨c.continuousConjugateRestrictionHomotopy q hq u⟩)
  have e : Group.CycleEquiv (c.pullbackGroup q hq).toKasparovCycle c'.toKasparovCycle :=
    ⟨ContinuousLinearEquiv.refl ℂ L2, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  exact e.mk_eq.trans (h₀.symm.trans (C.deRhamOrdinaryPhaseClass_pullback_stabilizer hs q' hq' hf))

end Bost.Lafforgue.Chart
