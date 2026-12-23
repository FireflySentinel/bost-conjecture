module

public import Bost.Almost.DeRhamCorrectionUniform

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

section Ring

variable {R : Type*} [Ring R]

theorem differential_transport_units (D B : ℕ → R) (S : ℕ → Rˣ)
    (h : ∀ j, D (j+1)*(S j : R) = (S j : R)*D j+B j) (n : ℕ) :
    (↑(orderedStepUnits S n)⁻¹ : R)*D n*(orderedStepUnits S n : R) =
      D 0+(↑(orderedStepUnits S n)⁻¹ : R)*differentialRemainder (fun j => (S j : R)) B n := by
  have he := differential_change_identity D (fun j => (S j : R)) B h n
  rw [← orderedStepUnits_val] at he
  calc
    _ = (↑(orderedStepUnits S n)⁻¹ : R)*(D n*(orderedStepUnits S n : R)) := mul_assoc _ _ _
    _ = _ := by rw [he,mul_add,← mul_assoc,Units.inv_mul,one_mul]

theorem differential_step_of_eq (D D' A K M S B : R) (hS : S=1+A*K) (hD : D'=D+A)
    (hB : B=A*M) (hd : D*D=0) (hd' : D'*D'=0) (hm : M=1-(D*K+K*D)) :
    D'*S=S*D+B := by
  rw [hS,hD,hB]
  rw [hD] at hd'
  exact differential_step D A K M hd hd' (by rw [hm,sub_sub_cancel])

end Ring

theorem correction_graph_clmComplete {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    CompleteSpace (X →L[ℂ] X) := inferInstance

section Intertwine

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem remainder_intertwine (f : X →L[ℂ] Y) (S B : ℕ → X →L[ℂ] X) (S' B' : ℕ → Y →L[ℂ] Y)
    (hS : ∀ n x, f (S n x) = S' n (f x)) (hB : ∀ n x, f (B n x) = B' n (f x)) (n : ℕ) (x : X) :
    f (differentialRemainder S B n x) = differentialRemainder S' B' n (f x) := by
  have hC (j : ℕ) : ∀ u, f (differentialChange S j u) = differentialChange S' j (f u) := by
    induction j with
    | zero => intro u; rfl
    | succ j ih =>
      intro u
      exact (hS j (differentialChange S j u)).trans (congrArg (S' j) (ih u))
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    change f (S n (differentialRemainder S B n x)+B n (differentialChange S n x)) =
      S' n (differentialRemainder S' B' n (f x))+B' n (differentialChange S' n (f x))
    rw [map_add,hS,hB,ih,hC]

end Intertwine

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


def correctionStepD (j : ℕ) : X →L[ℂ] X := d+(((j:ℝ)*(a/n):ℝ):ℂ) • W

def correctionStepM (j : ℕ) : X →L[ℂ] X :=
  1-(C.correctionStepD (t := t) (p := p) a n j*K+K*C.correctionStepD (t := t) (p := p) a n j)

def correctionStepAmbientM (j : ℕ) : Y →L[ℂ] Y :=
  C.EOp (s := t) hp-(((j:ℝ)*(a/n):ℝ):ℂ) • (w*k+k*w)

def correctionStepB (j : ℕ) : X →L[ℂ] X := ((a/n:ℝ):ℂ) • W*C.correctionStepM (t := t) (p := p) hp a n j

def correctionStepAmbientB (j : ℕ) : Y →L[ℂ] Y := ((a/n:ℝ):ℂ) • w*C.correctionStepAmbientM (t := t) (p := p) hp a n j

def deRhamCorrectedD : X →L[ℂ] X :=
  (C.deRhamCorrectionGraph (t := t) (p := p) hp a n hG)⁻¹.val*C.thetaGraphDifferential (t := t) (p := p) a*(C.deRhamCorrectionGraph (t := t) (p := p) hp a n hG).val

def deRhamCorrectedT : Y →L[ℂ] Y :=
  (C.deRhamCorrectionAmbient (t := t) (p := p) hp a n hA)⁻¹.val*
    differentialRemainder (fun _ => (C.deRhamCorrectionAmbientStep (t := t) (p := p) hp (a/n) hA).val) (C.correctionStepAmbientB (t := t) (p := p) hp a n) n

end Chart

end Bost.Lafforgue
