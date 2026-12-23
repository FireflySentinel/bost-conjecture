module

public import Bost.Almost.CliffordDiracCycleCore
public import Bost.Almost.CliffordProductDensity
public import Bost.Almost.CliffordRadialMultiplier
public import Bost.Almost.CliffordRadialGraph
public import Bost.Almost.DiracCliffordGradedCommutator
public import Bost.Analytic.GradedKasparovProduct

@[expose] public noncomputable section

open Bost.Analytic MeasureTheory ContinuousLinearMap
open scoped ENNReal ZeroAtInfty InnerProductSpace ComplexOrder

namespace Bost.Lafforgue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : Type*} [NonUnitalCStarAlgebra B]

def scalarDiracCreation (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : B →L[ℂ] (H →L[ℂ] H) :=
  (ρ : B →ₗ[ℂ] (H →L[ℂ] H)).mkContinuous 1 fun a => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le ρ a

theorem scalarDiracCreation_inner (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a b : B) (u v : H) :
    ⟪ρ a u,ρ b v⟫_ℂ=⟪u,ρ (star a*b) v⟫_ℂ := by
  rw [map_mul,map_star]
  exact (adjoint_inner_right (ρ a) u (ρ b v)).symm

theorem scalarDiracCreation_smul (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : ℂ) (f : B) (u : H) :
    a • scalarDiracCreation ρ f u=scalarDiracCreation ρ (a • f) u := by
  have h := DFunLike.congr_fun (map_smul ρ a f) u
  exact h.symm

def DiracConnectionCompact (A B F₀ F : H →L[ℂ] H) : Prop :=
  IsCompactOperator (A*F₀-F*B)

omit [CompleteSpace H] in
theorem diracConnectionCompact_of_defects (A B F₀ F : H →L[ℂ] H)
    (h₁ : Dirac.GradedCompact F₀ B A) (h₂ : IsCompactOperator ((F-F₀)*B)) :
    DiracConnectionCompact A B F₀ F := by
  have he : A*F₀-F*B = -((F₀*B-A*F₀)+(F-F₀)*B) := by noncomm_ring
  change IsCompactOperator (A*F₀-F*B)
  rw [he]
  exact (h₁.add h₂).neg

theorem diracConnection_mem_mixed (A B F₀ F : H →L[ℂ] H)
    (h : DiracConnectionCompact A B F₀ F) :
    A.comp F₀-F.comp B ∈ (scalarFredholmModule (H:=H)).mixedCompactOperators
      (scalarFredholmModule (H:=H)) := scalarHilbert_memCompact _ h

theorem scalarPositiveCompression (P F K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (hP : (P*F+F*P+K).IsPositive) (a : ℂ) :
    ∃ k ∈ (scalarFredholmModule (H:=H)).compactOperators,
      KasparovCycle.IsPositiveOperator (M := scalarFredholmModule (H:=H))
        (scalarRepresentation H a*(P*F+F*P)*scalarRepresentation H (star a)+k) := by
  let U := scalarRepresentation H a
  have hU : star U=scalarRepresentation H (star a) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [star_eq_adjoint,adjoint_inner_left]
    change ⟪x,a • y⟫_ℂ=⟪star a • x,y⟫_ℂ
    rw [inner_smul_right,inner_smul_left]
    change a * ⟪x,y⟫_ℂ = star (star a) * ⟪x,y⟫_ℂ
    rw [star_star]
  let k := U*K*star U
  have hk : IsCompactOperator k := Dirac.isCompactOperator_mul_right (Dirac.isCompactOperator_mul_left U hK) _
  refine ⟨k,scalarHilbert_memCompact k hk,?_⟩
  rw [← hU]
  have he : U*(P*F+F*P)*star U+k = U*(P*F+F*P+K)*star U := by
    dsimp only [k]
    noncomm_ring
  rw [he]
  have h := hP.conj_adjoint U
  intro u
  have hu : 0 ≤ ⟪u,(U*(P*F+F*P+K)*star U) u⟫_ℂ := h.inner_nonneg_right u
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu

theorem scalarPositiveCompression_exists (P F : H →L[ℂ] H) (h : Dirac.PositiveAnticommutator P F) :
    ∀ a : ℂ, ∃ k ∈ (scalarFredholmModule (H:=H)).compactOperators,
      KasparovCycle.IsPositiveOperator (M := scalarFredholmModule (H:=H))
        (scalarRepresentation H a*(P*F+F*P)*scalarRepresentation H (star a)+k) := by
  obtain ⟨K,hK,hP⟩ := h
  exact scalarPositiveCompression P F K hK hP

end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "CS" => C₀(V,CliffordFibre V)
local instance cliffordProductExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordProductLamNormedAdd : NormedAddCommGroup H :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordProductLamComplex : NormedSpace ℂ H :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
local instance cliffordProductL2NormedAdd : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordProductL2Complex : NormedSpace ℂ L2 := MeasureTheory.Lp.instNormedSpace
local instance cliffordProductL2OpRing : NormedRing (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedRing
local instance cliffordProductL2OpNormedAdd : NormedAddCommGroup (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedAddCommGroup
local instance cliffordProductL2OpComplex : NormedSpace ℂ (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedSpace
local instance cliffordProductL2OpMul : Mul (L2 →L[ℂ] L2) := ContinuousLinearMap.instMul
local instance cliffordProductL2OpSub : Sub (L2 →L[ℂ] L2) := ContinuousLinearMap.sub
local instance cliffordProductL2OpAdd : Add (L2 →L[ℂ] L2) := ContinuousLinearMap.add
local instance cliffordProductInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordProductComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local instance cliffordProductFibre : CStarAlgebra (CliffordFibre V) := cliffordFibreCStar V
local instance cliffordProductFibreNonUnital : NonUnitalCStarAlgebra (CliffordFibre V) :=
  @CStarAlgebra.toNonUnitalCStarAlgebra (CliffordFibre V) (cliffordFibreCStar V)
local instance cliffordProductFibreNormedAdd : NormedAddCommGroup (CliffordFibre V) :=
  cliffordProductFibreNonUnital.toNonUnitalNormedRing.toNormedAddCommGroup
local instance cliffordProductFibreComplex : NormedSpace ℂ (CliffordFibre V) :=
  cliffordProductFibreNonUnital.toNormedSpace
local instance cliffordProductSections : NonUnitalCStarAlgebra CS := inferInstance

local notation "P" => C.radialCliffordMultiplier
local notation "F" => C.deRhamHilbertPhase hs
local notation "F₀" => (@Dirac.btr L2 (cliffordProductL2NormedAdd C) (cliffordProductInner C) (cliffordProductComplete C) (C.unweightedDirac hs) (C.unweightedDirac_selfAdjoint hs))
local notation "κ" => C.cliffordCoefficientGrading
local notation "η" => C.cliffordEta

def cliffordProductCreation : CS →L[ℂ] (L2 →L[ℂ] L2) := scalarDiracCreation C.cliffordRepresentation

omit [IsTopologicalGroup Q] [LocallyCompactSpace Q] in
theorem radialCliffordMultiplier_creation (f : CS) (u : L2) :
    (P) (C.cliffordMultiply f u) =
      C.cliffordMultiply ((sectionMultiplierOp (cliffordRadial (V:=V))
        continuous_cliffordRadial cliffordRadial_norm_le).val f) u := by
  apply Lp.ext
  filter_upwards [C.radialCliffordMultiplier_coe (C.cliffordMultiply f u),
    C.cliffordMultiply_coe f u,
    C.cliffordMultiply_coe ((sectionMultiplierOp (cliffordRadial (V:=V))
      continuous_cliffordRadial cliffordRadial_norm_le).val f) u] with x hx hf hg
  rw [hx,hf,hg]
  have h := sectionMultiplierOp_apply (cliffordRadial (V:=V)) continuous_cliffordRadial
    cliffordRadial_norm_le f x
  change _ = ((sectionMultiplierOp (cliffordRadial (V:=V))
    continuous_cliffordRadial cliffordRadial_norm_le).val f x).val (u x)
  rw [h]
  rfl

theorem cliffordProductWitnessCore
    (hComm : ∀ f : CS, Dirac.GradedCompact (F₀) (C.cliffordMultiply f)
      (C.cliffordMultiply (cliffordSectionGrade (V:=V) f)))
    (hPositive : Dirac.PositiveAnticommutator (P) (F)) :
    GradedProductWith (κ) (η) (C.cliffordDiracCycleCore hs hComm) (C.deRhamOrdinaryPhaseCycle hs)
      C.cliffordProductCreation := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro f h u v
    exact scalarDiracCreation_inner C.cliffordRepresentation f h u v
  · exact C.cliffordRepresentation_dense
  · intro a f u
    exact scalarDiracCreation_smul C.cliffordRepresentation a f u
  · exact C.cliffordRepresentation_grade
  · exact C.cliffordRepresentation_equivariant
  · intro f
    have hDiff := C.phase_sub_unweighted_cliffordMultiply_compact hs (cliffordSectionGrade (V:=V) f)
    have hCom := hComm (cliffordSectionGrade (V:=V) f)
    have he := cliffordSectionGrade_square (V:=V) f
    have h₁ := congrArg C.cliffordMultiply he
    have hc := (h₁ ▸ hCom : Dirac.GradedCompact (F₀) (C.cliffordMultiply (cliffordSectionGrade (V:=V) f))
      (C.cliffordMultiply f))
    have hConn := @diracConnectionCompact_of_defects L2 (cliffordProductL2NormedAdd C) (cliffordProductInner C)
      _ _ _ _ hc hDiff
    have h := @diracConnection_mem_mixed L2 (cliffordProductL2NormedAdd C) (cliffordProductInner C)
      (cliffordProductComplete C) _ _ _ _ hConn
    exact h
  · refine ⟨scalarAdjointableOperator (P),?_,?_⟩
    · exact C.radialCliffordMultiplier_creation
    · have h := @scalarPositiveCompression_exists L2 (cliffordProductL2NormedAdd C)
        (cliffordProductInner C) (cliffordProductComplete C) (P) (F) hPositive
      exact h

def cliffordDirac :
    GradedKasparovCycle C.cliffordCoefficientGrading
      (CoefficientGrading.trivial (IsometricAction.trivial : IsometricAction ℂ Q ℂ)) :=
  C.cliffordDiracCycleCore hs (C.unweightedBtr_cliffordGraded_compact hs)

omit [MeasurableSpace V] [BorelSpace V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] in
theorem exists_region_two_ge (B : ℝ) : ∃ s : ℝ, C.region s 2 ∧ B ≤ s := by
  let a : ℝ := ((Module.finrank ℝ V : ℝ) - 1) * Real.sqrt C.curv
  let r : ℝ := max (max B 1) (|a| + 1)
  refine ⟨r, ?_, (le_max_left B 1).trans (le_max_left _ _)⟩
  have hr : 1 ≤ r := (le_max_right B 1).trans (le_max_left _ _)
  have ha : a < r := by
    have h : a < |a| + 1 := by linarith [le_abs_self a]
    exact h.trans_le (le_max_right _ _)
  change 1 < (2 : ℝ≥0∞) ∧ 2 ≠ ∞ ∧ 0 < r ∧ a < r * (2 : ℝ≥0∞).toReal
  refine ⟨by norm_num, by norm_num, zero_lt_one.trans_le hr, ?_⟩
  norm_num
  linarith

omit [IsTopologicalGroup Q] [LocallyCompactSpace Q] in
theorem exists_radialPhase_positive :
    ∃ s : ℝ, ∃ hs : C.region s 2,
      Dirac.PositiveAnticommutator C.radialCliffordMultiplier (C.deRhamHilbertPhase hs) := by
  obtain ⟨s₀,hs₀,_⟩ := C.exists_region_two_ge 0
  obtain ⟨B,hB,hZ⟩ := C.radialDiracDefect_globally_bounded hs₀
  obtain ⟨s,hs,hS⟩ := C.exists_region_two_ge B
  have hPos := C.radialPhase_positive hs (C.unweightedTestGraphCore_true hs) B hB hS hZ
  exact ⟨s,hs,anticommutator_pos_comm _ _ hPos⟩

end Bost.Lafforgue.Chart
