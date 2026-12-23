module

public import Bost.Almost.DeRhamCorrectedCycleDBasic

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

theorem correctedD_transport_eq {R : Type*} [Ring R] (S : Rˣ) (B : R)
    {A₁ A₂ D₁ D₂ : R} (hA : A₁=A₂) (hD : D₁=D₂)
    (h : S⁻¹.val*A₁*S.val=D₁+S⁻¹.val*B) : S⁻¹.val*A₂*S.val=D₂+S⁻¹.val*B := by
  rw [← hA,← hD]
  exact h

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞)
    (a : ℝ) (n : ℕ)
    (hG : ‖((a/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t) (p := p)*C.localKGraph (s := t) hp‖ < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1)

local instance : CompleteSpace (C.Edom t p) := (C.testGraph t p).isClosed_topologicalClosure.completeSpace_coe

local notation "X" => C.Edom t p
local notation "Y" => C.wLp t p
local notation "d" => C.deRhamRightGraphDifferential (s := t) (p := p)
local notation "W" => C.rhoWedgeGraph (t := t) (p := p)
local notation "w" => C.rhoWedgeOp t p
local notation "K" => C.localKGraph (s := t) hp
local notation "k" => C.KOp (s := t) hp

theorem correctionStepD_formula (j : ℕ) :
    C.correctionStepD (t := t) (p := p) a n j = d+(((j:ℝ)*(a/n):ℝ):ℂ) • W := rfl

theorem correctionStepD_zero_aux {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (d₀ W₀ : Z) (a : ℝ) (n : ℕ) :
    d₀+((((0:ℕ):ℝ)*(a/n):ℝ):ℂ) • W₀ = d₀ := by simp

theorem correctionStepD_zero : C.correctionStepD (t := t) (p := p) a n 0 = d :=
  correctionStepD_zero_aux d W a n

set_option backward.isDefEq.respectTransparency false in
include hp₁ hp in
theorem correctionStepD_last (hn : n ≠ 0) :
    C.correctionStepD (t := t) (p := p) a n n = C.thetaGraphDifferential (t := t) (p := p) a := by
  have he : (n:ℝ)*(a/n) = a := by rw [mul_comm,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  exact (congrArg (fun z : ℝ => d+(z:ℂ) • W) he).trans (C.thetaGraphDifferential_formula (t := t) (p := p) hp₁ hp a).symm

set_option backward.isDefEq.respectTransparency false in
include hp₁ hp in
theorem correctionStepD_square (j : ℕ) : C.correctionStepD (t := t) (p := p) a n j*C.correctionStepD (t := t) (p := p) a n j = 0 := by
  have h := C.thetaGraphDifferential_formula (t := t) (p := p) hp₁ hp ((j:ℝ)*(a/n))
  exact (congrArg (fun u : X →L[ℂ] X => u*u) h.symm).trans (C.thetaGraphDifferential_square (t := t) (p := p) _)

theorem correctionStep_succ_aux {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (d₀ W₀ : Z) (a : ℝ) (n j : ℕ) :
    d₀+((((j+1:ℕ):ℝ)*(a/n):ℝ):ℂ) • W₀ = d₀+(((j:ℝ)*(a/n):ℝ):ℂ) • W₀+((a/n:ℝ):ℂ) • W₀ := by
  rw [Nat.cast_succ,add_mul,one_mul,Complex.ofReal_add,add_smul,add_assoc]

theorem correctionStepD_succ (j : ℕ) :
    C.correctionStepD (t := t) (p := p) a n (j+1) = C.correctionStepD (t := t) (p := p) a n j+((a/n:ℝ):ℂ) • W :=
  correctionStep_succ_aux d W a n j

end Chart

end Bost.Lafforgue
