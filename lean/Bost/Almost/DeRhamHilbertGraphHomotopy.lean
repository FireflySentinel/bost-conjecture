module

public import Bost.Almost.DeRhamHilbertCorrectedGraph
public import Bost.Almost.DeRhamHilbertCorrectionCompact
public import Bost.Almost.CorrectedHodgePairHomotopy

@[expose] public section

noncomputable section
open Set Topology MeasureTheory ContinuousLinearMap Bost.Analytic Bost.LocallyCompact LinearPMap
open scoped ENNReal unitInterval

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (hs : C.region s 2) (n : ℕ)

local instance correctedHilbertHomotopyExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
local instance correctedHilbertHomotopyInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance correctedHilbertHomotopyComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

variable (hG : ‖((s/n:ℝ):ℂ) • C.rhoWedgeGraph (t:=0) (p:=2)*C.localKGraph (s:=0) hp‖ < 1)
    (hA : ‖((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp‖ < 1)
    (hn : n≠0)

local notation "Γ" => C.deRhamParityOperator
local notation "F" => C.deRhamHilbertPhase hs
local notation "Sh" => C.correctedHilbertAmbient n hA
local notation "Bh" => C.correctedHilbertRemainder n hA
local notation "U" => C.hilbertLinearRep

omit [IsTopologicalGroup Q] in
theorem hilbertLinearRep_commute_grading (g : Q) : Commute (U g) Γ := by
  apply ContinuousLinearMap.ext
  intro x
  exact (C.deRhamHilbertParity_act g x).symm

omit [IsTopologicalGroup Q] in
theorem twistedExteriorDerivative_anticommute_grading (x y : L2) (h : (x,y) ∈ (C.twistedExteriorDerivative hs).graph) :
    (Γ x,-Γ y) ∈ (C.twistedExteriorDerivative hs).graph := by
  let d : L2→ₗ.[ℂ] L2 := C.twistedExteriorDerivative hs
  have hG (x y : L2) : (x,y) ∈ d.graph ↔ (x,y) ∈ C.twistedEdom s :=
    graphPartial_mem (C.twistedEdom s) (C.twistedEdom_vertical_zero hs)
  exact (hG _ _).mpr (C.deRhamHilbertParity_twistedGraph x y ((hG _ _).mp h))

local notation "α" => (IsometricAction.trivial : IsometricAction ℂ Q ℂ)

def deRhamHilbertGraphHomotopy (len : ContinuousLength Q) (hproper : ∀ r : ℝ, IsCompact {g : Q | len g≤r}) :
    Σ c₀ : BanachCycle α α len, Σ c₁ : BanachCycle α α len, BanachHomotopy c₀ c₁ :=
  @Dirac.correctedHodgePairHomotopy L2 Q (inferInstanceAs (NormedAddCommGroup L2)) (correctedHilbertHomotopyInner C) (correctedHilbertHomotopyComplete C) _ _ _
    (C.unweightedExteriorDerivative hs) (C.twistedExteriorDerivative hs) Sh Bh (C.correctedHilbertGraph_mem hs n hG hA hn)
    (C.unweightedExteriorDerivative_dense hs) U (C.unweightedGraph_group_mem hs) C.hilbertLinearRep_norm
    (C.correctedRemainder_commutator_compact n hA) (C.correctedRemainder_commutator_continuous n hA)
    (C.twistedExteriorDerivative_closed hs) (C.twistedExteriorDerivative_dense hs) (C.twistedExteriorDerivative_square hs)
    (C.twistedDirac_selfAdjoint hs) (C.twistedDirac_gap hs) C.hilbertLinearRep_unitary C.hilbertLinearRep_strong
    (C.correctedAmbient_commutator_compact n hA) (C.correctedAmbient_commutator_continuous n hA)
    (C.deRhamHilbertPhase_group_commutator_compact hs) (C.deRhamHilbertPhase_group_commutator_continuous hs)
    Γ C.deRhamHilbertParity_selfAdjoint C.deRhamHilbertParityOperator_sq (C.twistedExteriorDerivative_anticommute_grading hs)
    C.hilbertLinearRep_commute_grading (C.correctedHilbertAmbient_even n hA)
    (C.deRhamHilbertPhase_square_defect_compact hs) len hproper

end Bost.Lafforgue.Chart
