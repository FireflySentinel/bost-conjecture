module

public import Bost.Almost.GraphHilbertStep
public import Bost.Almost.GraphCorrectedEndpoint
public import Bost.Almost.GraphAmbientEndpoint
public import Bost.Almost.DeRhamHilbertGraphHomotopy

@[expose] public noncomputable section

open Set Topology LinearPMap ContinuousLinearMap MeasureTheory Bost.Analytic Bost.LocallyCompact
open scoped ENNReal unitInterval

namespace Bost.Lafforgue

theorem map_eq_one_add_of {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [AddMonoidHomClass F R S] (φ : F)
    {u a : R} (h : φ 1 = 1) (hu : u = 1+a) : φ u = 1+φ a := by
  rw [hu,_root_.map_add,h]

theorem map_orderedStepUnits_const {R S : Type*} [Ring R] [Monoid S] (T : R → S) (h₁ : T 1 = 1)
    (hm : ∀ x y, T (x*y) = T x*T y) (u : Rˣ) (m : ℕ) :
    T (orderedStepUnits (fun _ => u) m).val = (T u.val)^m := by
  induction m with
  | zero => rw [pow_zero]; exact h₁
  | succ m ih => rw [orderedStepUnits,Units.val_mul,hm,ih,pow_succ']

end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    [IsTopologicalGroup Q] (C : Chart V Q) {s : ℝ} (n : ℕ)

local instance graphAmbientExp : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance graphAmbientStar : (IsometricAction.trivial : IsometricAction ℂ Q ℂ).PreservesStar :=
  ⟨fun _ _ => rfl⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local notation "hp" => (ENNReal.ofNat_ne_top : (2:ℝ≥0∞)≠∞)
local instance graphAmbientInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance graphAmbientComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

local notation "E" => C.wLp 0 2
local notation "e" => C.zeroWeightedEquiv
local notation "A₀" => (((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp)
local notation "Γ" => C.deRhamParityOperator
local notation "U" => C.hilbertLinearRep

local notation "A" => C.hilbertCorrectionStep (s:=s) n

variable (hA : ‖((((s/n:ℝ):ℂ) • C.rhoWedgeOp 0 2*C.KOp (s:=0) hp))‖<1)

local notation "S" => C.correctedHilbertAmbient n hA
local notation "hsmall" => C.hilbertCorrectionStep_small n hA

omit [IsTopologicalGroup Q] in
theorem correctedHilbertAmbient_similarity :
    (S).toContinuousLinearMap=(smallSimilarity A hsmall n 1).val := by
  rw [smallSimilarity_val,show (1:I).val=1 from rfl,one_smul]
  rw [C.correctedHilbertAmbient_transport]
  have hu : C.hilbertOperatorTransport (C.deRhamCorrectionAmbientStep (t:=0) hp (s/n) hA).val=1+A :=
    map_eq_one_add_of C.hilbertOperatorTransport C.hilbertOperatorTransport_one (differentialStepUnit_val _ _ hA)
  exact (map_orderedStepUnits_const (C.hilbertOperatorTransport) C.hilbertOperatorTransport_one
    C.hilbertOperatorTransport_mul _ n).trans (congrArg (·^n) hu)

omit [IsTopologicalGroup Q] in
theorem correctedHilbertAmbient_inv_similarity :
    (S).symm.toContinuousLinearMap=((smallSimilarity A hsmall n 1)⁻¹).val := by
  let W := smallSimilarity A hsmall n 1
  have hS := C.correctedHilbertAmbient_similarity n hA
  have h : (S).toContinuousLinearMap*(S).symm.toContinuousLinearMap=1 := ContinuousLinearMap.ext (S).apply_symm_apply
  have h' : (S).symm.toContinuousLinearMap*(S).toContinuousLinearMap=1 := ContinuousLinearMap.ext (S).symm_apply_apply
  change (S).symm.toContinuousLinearMap=W⁻¹.val
  have hW : (S).toContinuousLinearMap*W⁻¹.val=1 := by rw [hS]; exact W.mul_inv
  calc
    _ = (S).symm.toContinuousLinearMap*((S).toContinuousLinearMap*W⁻¹.val) := by rw [hW,mul_one]
    _ = W⁻¹.val := by rw [← mul_assoc,h',one_mul]

end Bost.Lafforgue.Chart
