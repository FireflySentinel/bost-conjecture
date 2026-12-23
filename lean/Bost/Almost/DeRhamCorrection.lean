module

public import Bost.Almost.DeRhamCorrectedBounds

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

section Unit

variable {R : Type*} [Ring R]

def orderedStepUnits (S : ℕ → Rˣ) : ℕ → Rˣ
  | 0 => 1
  | n+1 => S n*orderedStepUnits S n

@[simp] theorem orderedStepUnits_val (S : ℕ → Rˣ) (n : ℕ) :
    ((orderedStepUnits S n : Rˣ) : R) = differentialChange (fun j => (S j : R)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((S n : R)*·) ih

end Unit

section Intertwine

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def unitCLE (U : (X →L[ℂ] X)ˣ) : X ≃L[ℂ] X :=
  ContinuousLinearEquiv.equivOfInverse U.val U⁻¹.val
    (fun x => congrArg (fun T : X →L[ℂ] X => T x) U.inv_mul)
    (fun x => congrArg (fun T : X →L[ℂ] X => T x) U.mul_inv)

@[simp] theorem unitCLE_apply (U : (X →L[ℂ] X)ˣ) (x : X) : unitCLE U x = U.val x := rfl
@[simp] theorem unitCLE_symm_apply (U : (X →L[ℂ] X)ˣ) (x : X) : (unitCLE U).symm x = U⁻¹.val x := rfl

theorem unitCLE_intertwine_inv (f : X →L[ℂ] Y) (U : (X →L[ℂ] X)ˣ) (V : (Y →L[ℂ] Y)ˣ)
    (h : ∀ x, f (unitCLE U x) = unitCLE V (f x)) (x : X) :
    f ((unitCLE U).symm x) = (unitCLE V).symm (f x) := by
  apply (unitCLE V).injective
  exact (h ((unitCLE U).symm x)).symm.trans
    ((congrArg f ((unitCLE U).apply_symm_apply x)).trans ((unitCLE V).apply_symm_apply (f x)).symm)

theorem orderedStepUnits_intertwine (f : X →L[ℂ] Y)
    (U : ℕ → (X →L[ℂ] X)ˣ) (V : ℕ → (Y →L[ℂ] Y)ˣ)
    (h : ∀ j x, f ((U j).val x) = (V j).val (f x)) (n : ℕ) (x : X) :
    f ((orderedStepUnits U n).val x) = (orderedStepUnits V n).val (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h n ((orderedStepUnits U n).val x)).trans (congrArg (V n).val ih)

theorem differentialStepUnit_intertwine [CompleteSpace X] [CompleteSpace Y]
    (f : X →L[ℂ] Y) (A K : X →L[ℂ] X) (B L : Y →L[ℂ] Y)
    (hA : ‖A*K‖ < 1) (hB : ‖B*L‖ < 1)
    (h : ∀ x, f (A (K x)) = B (L (f x))) (x : X) :
    f ((differentialStepUnit A K hA).val x) = (differentialStepUnit B L hB).val (f x) := by
  rw [differentialStepUnit_val,differentialStepUnit_val]
  change f (x+A (K x)) = f x+B (L (f x))
  rw [map_add,h x]


end Intertwine

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)

local instance : CompleteSpace (C.Edom t p) :=
  (C.testGraph t p).isClosed_topologicalClosure.completeSpace_coe

def deRhamCorrectionGraphStep (δ : ℝ)
    (h : ‖((δ:ℂ) • C.rhoWedgeGraph (t := t) (p := p))*C.localKGraph (s := t) hp‖ < 1) : (C.Edom t p →L[ℂ] C.Edom t p)ˣ :=
  differentialStepUnit ((δ:ℂ) • C.rhoWedgeGraph (t := t) (p := p)) (C.localKGraph (s := t) hp) h

def deRhamCorrectionAmbientStep (δ : ℝ)
    (h : ‖((δ:ℂ) • C.rhoWedgeOp t p)*C.KOp (s := t) hp‖ < 1) : (C.wLp t p →L[ℂ] C.wLp t p)ˣ :=
  differentialStepUnit ((δ:ℂ) • C.rhoWedgeOp t p) (C.KOp (s := t) hp) h

theorem deRhamCorrectionStep_first (δ : ℝ)
    (hG : ‖((δ:ℂ) • C.rhoWedgeGraph (t := t) (p := p))*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((δ:ℂ) • C.rhoWedgeOp t p)*C.KOp (s := t) hp‖ < 1) (x : C.Edom t p) :
    ((C.deRhamCorrectionGraphStep hp δ hG).val x).val.1 = (C.deRhamCorrectionAmbientStep hp δ hA).val x.val.1 := by
  let f := (ContinuousLinearMap.fst ℂ _ _).comp (C.Edom t p).subtypeL
  exact differentialStepUnit_intertwine f
    ((δ:ℂ) • C.rhoWedgeGraph (t := t) (p := p)) (C.localKGraph (s := t) hp)
    ((δ:ℂ) • C.rhoWedgeOp t p) (C.KOp (s := t) hp) hG hA
    (fun y => congrArg (fun u : C.wLp t p => (δ:ℂ) • u) (C.rhoWedgeGraph_first (C.localKGraph hp y))) x

variable (a : ℝ) (n : ℕ)

variable (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)

def deRhamCorrectionGraph : (C.Edom t p →L[ℂ] C.Edom t p)ˣ :=
  orderedStepUnits (R := C.Edom t p →L[ℂ] C.Edom t p) (fun _ => C.deRhamCorrectionGraphStep hp (a/n) hG) n

def deRhamCorrectionAmbient : (C.wLp t p →L[ℂ] C.wLp t p)ˣ :=
  orderedStepUnits (fun _ => C.deRhamCorrectionAmbientStep hp (a/n) hA) n

theorem deRhamCorrection_first (x : C.Edom t p) :
    ((C.deRhamCorrectionGraph hp a n hG).val x).val.1 = (C.deRhamCorrectionAmbient hp a n hA).val x.val.1 :=
  orderedStepUnits_intertwine ((ContinuousLinearMap.fst ℂ _ _).comp (C.Edom t p).subtypeL)
    (fun _ => C.deRhamCorrectionGraphStep hp (a/n) hG)
    (fun _ => C.deRhamCorrectionAmbientStep hp (a/n) hA)
    (fun _ => C.deRhamCorrectionStep_first hp (a/n) hG hA) n x

end Chart
end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_correction_step_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (W K : X →L[ℂ] X) (a : ℝ) {M N : ℝ} (hM : 0 ≤ M)
    (hW : ‖W‖ ≤ M) (hK : ‖K‖ ≤ N) : ‖((a:ℂ) • W)*K‖ ≤ |a| * (M*N) := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hW hK (norm_nonneg _) hM) (abs_nonneg _)

theorem exists_small_step {β B : ℝ} (hβ : 0 ≤ β) (hB : 1 ≤ B) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : ℝ, |a| ≤ β → |a/(n:ℝ)| *B < 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (β*B+1)
  have hnR : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ β*B+1) hn
  have hn₀ : 0 < n := by exact_mod_cast hnR
  refine ⟨n,hn₀,fun a ha => ?_⟩
  rw [abs_div,abs_of_nonneg hnR.le,div_mul_eq_mul_div,div_lt_iff₀ hnR,one_mul]
  exact ((mul_le_mul_of_nonneg_right ha (zero_le_one.trans hB)).trans_lt (lt_add_one _)).trans hn


end Bost.Lafforgue.Chart
