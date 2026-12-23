module

public import Bost.Almost.DeRhamRemainderBound

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

section Operators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem orderedStepUnits_differentialStep_inv (A K : X →L[ℂ] X) (h : ‖A*K‖ < 1)
    (h' : ‖-(A*K)‖ < 1) (U : (X →L[ℂ] X)ˣ) (n : ℕ)
    (hU : U = orderedStepUnits (fun _ => differentialStepUnit A K h) n) :
    U⁻¹.val = ((Units.oneSub (-(A*K)) h')⁻¹.val)^n := by
  have hpow (u : (X →L[ℂ] X)ˣ) (m : ℕ) : orderedStepUnits (fun _ => u) m = u^m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [orderedStepUnits,ih,pow_succ']
  have e : differentialStepUnit A K h = Units.oneSub (-(A*K)) h' := Units.ext rfl
  rw [hU,e,hpow,← inv_pow,Units.val_pow_eq_pow_val]

theorem correctedStep_error (A K B P : X →L[ℂ] X) (h : ‖A*K‖ < 1) (U : (X →L[ℂ] X)ˣ) (n N : ℕ)
    (hU : U = orderedStepUnits (fun _ => differentialStepUnit A K h) n)
    (hP : P = (finiteNeumann (-(A*K)) N)^n*B) {r M : ℝ} (hr : r < 1) (hA : ‖A*K‖ ≤ r)
    (hB : ‖B‖ ≤ M) (hN : N ≠ 0) :
    ‖U⁻¹.val*B-P‖ ≤ n*(2*(1+(1-r)⁻¹)+1)^n*(1+(1-r)⁻¹)*M*r^N := by
  let x : X →L[ℂ] X := -(A*K)
  have hx : ‖x‖ ≤ r := by simpa only [x,norm_neg] using hA
  let u := Units.oneSub x (hx.trans_lt hr)
  have hi : U⁻¹.val = (u⁻¹.val)^n :=
    orderedStepUnits_differentialStep_inv A K h (hx.trans_lt hr) U n hU
  change P = (finiteNeumann x N)^n*B at hP
  rw [hi,hP,← sub_mul]
  have h0 : 0 ≤ ‖(1:X →L[ℂ] X)‖+(1-r)⁻¹ :=
    add_nonneg (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hr).le)
  have h1 : ‖(1:X →L[ℂ] X)‖+(1-r)⁻¹ ≤ 1+(1-r)⁻¹ := add_le_add_left ContinuousLinearMap.norm_id_le _
  have h3 : 0 ≤ r := (norm_nonneg x).trans hx
  have hM : 0 ≤ M := (norm_nonneg _).trans hB
  have hI : 0 ≤ 1+(1-r)⁻¹ := h0.trans h1
  have hE := invPowerNeumann_error x hr hx n hN
  change ‖(u⁻¹.val)^n-(finiteNeumann x N)^n‖ ≤
    (n:ℝ)*(2*(‖(1:X →L[ℂ] X)‖+(1-r)⁻¹)+1)^n*(‖(1:X →L[ℂ] X)‖+(1-r)⁻¹)*r^N at hE
  refine (norm_mul_le _ _).trans ((mul_le_mul hE hB (norm_nonneg _) (by positivity)).trans ?_)
  calc
    _ = (n:ℝ)*(2*(‖(1:X →L[ℂ] X)‖+(1-r)⁻¹)+1)^n*(‖(1:X →L[ℂ] X)‖+(1-r)⁻¹)*M*r^N := by ring
    _ ≤ _ := by gcongr

theorem correctedStep_norm (A K B : X →L[ℂ] X) (h : ‖A*K‖ < 1) (U : (X →L[ℂ] X)ˣ) (n : ℕ)
    (hU : U = orderedStepUnits (fun _ => differentialStepUnit A K h) n) {r M : ℝ} (hr : r < 1)
    (hA : ‖A*K‖ ≤ r) (hB : ‖B‖ ≤ M) (hn : n ≠ 0) :
    ‖U⁻¹.val*B‖ ≤ (1+(1-r)⁻¹)^n*M := by
  let x : X →L[ℂ] X := -(A*K)
  have hx : ‖x‖ ≤ r := by simpa only [x,norm_neg] using hA
  let u := Units.oneSub x (hx.trans_lt hr)
  have hi : U⁻¹.val = (u⁻¹.val)^n :=
    orderedStepUnits_differentialStep_inv A K h (hx.trans_lt hr) U n hU
  have hu : ‖u⁻¹.val‖ ≤ 1+(1-r)⁻¹ :=
    (invOneSub_norm_le x hr hx).trans (add_le_add_left ContinuousLinearMap.norm_id_le _)
  rw [hi]
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_pow_le' _ (Nat.pos_of_ne_zero hn)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hu n)) hB (norm_nonneg _)
    (pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (sub_pos.mpr hr).le)) n))

omit [CompleteSpace X] in
theorem groupDefect_error (φ : (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X)) (B₁ B₂ : X →L[ℂ] X) (L E M : ℝ)
    (hL : 0 ≤ L) (hφ : ∀ T, ‖φ T‖ ≤ L*‖T‖) (hE : ‖B₁-B₂‖ ≤ E) (hM : ‖B₁‖ ≤ M) (hM' : ‖B₂‖ ≤ M) :
    ‖(φ B₁-B₁)-(φ B₂-B₂)‖ ≤ (L+1)*E ∧
    ‖(B₁*B₁-φ B₁*φ B₁)-(B₂*B₂-φ B₂*φ B₂)‖ ≤ (L+1)*(2*M*E) := by
  have hSub (A₁ A₂ : X →L[ℂ] X) (f : ℝ) (hf : ‖A₁-A₂‖ ≤ f) :
      ‖(φ A₁-A₁)-(φ A₂-A₂)‖ ≤ (L+1)*f := by
    rw [show (φ A₁-A₁)-(φ A₂-A₂) = φ (A₁-A₂)-(A₁-A₂) by rw [map_sub]; abel]
    calc
      _ ≤ ‖φ (A₁-A₂)‖+‖A₁-A₂‖ := norm_sub_le _ _
      _ ≤ L*f+f := add_le_add ((hφ _).trans (mul_le_mul_of_nonneg_left hf hL)) hf
      _ = _ := by ring
  have hPow : ‖B₁*B₁-B₂*B₂‖ ≤ 2*M*E := by
    have he : B₁*B₁-B₂*B₂=B₁*(B₁-B₂)+(B₁-B₂)*B₂ := by rw [mul_sub,sub_mul,sub_add_sub_cancel]
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul hM hE (norm_nonneg _) ((norm_nonneg _).trans hM)))
      ((norm_mul_le _ _).trans
        (mul_le_mul hE hM' (norm_nonneg _) ((norm_nonneg _).trans hE))))).trans_eq (by ring)
  refine ⟨hSub _ _ _ hE,?_⟩
  rw [← map_mul,← map_mul,← neg_sub (φ (B₁*B₁)) (B₁*B₁),
    ← neg_sub (φ (B₂*B₂)) (B₂*B₂),neg_sub_neg,norm_sub_rev]
  exact hSub _ _ _ hPow

end Operators

end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (a : ℝ) (n : ℕ)

local notation "Y" => C.wLp s p
local notation "W" => C.rhoWedgeOp s p
local notation "K" => C.KOp (s := s) hp
local notation "B" => AmbientFormOperator.op (C.correctionRemainderPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n n) s p hp
local notation "P" N => AmbientFormOperator.op (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N) s p hp

local instance : CompleteSpace (Y →L[ℂ] Y) := correction_clmComplete

theorem deRhamCorrectedT_eq_step (h : ‖((a/n:ℝ):ℂ) • W*K‖ < 1) :
    C.deRhamCorrectedT hp a n h = (C.deRhamCorrectionAmbient (t := s) hp a n h)⁻¹.val*B :=
  congrArg (fun z => (C.deRhamCorrectionAmbient (t := s) hp a n h)⁻¹.val*z)
    (C.correctedTPolynomial_remainder hp a n h).symm

theorem deRhamCorrectionAmbient_eq_step (h : ‖((a/n:ℝ):ℂ) • W*K‖ < 1) :
    C.deRhamCorrectionAmbient (t := s) hp a n h =
      orderedStepUnits (fun _ => differentialStepUnit (((a/n:ℝ):ℂ) • W) K h) n := by
  unfold deRhamCorrectionAmbient deRhamCorrectionAmbientStep
  rfl

theorem correctedTPolynomial_error {r M : ℝ} (hr : r < 1)
    (hA : ‖((a/n:ℝ):ℂ) • W*K‖ ≤ r) (hB : ‖B‖ ≤ M)
    {N : ℕ} (hN : N ≠ 0) :
    let I := 1+(1-r)⁻¹
    let D := 2*I+1
    ‖C.deRhamCorrectedT hp a n (hA.trans_lt hr)-P N‖ ≤ n*D^n*I*M*r^N := by
  have e₁ : C.allWeightWedge.op s p hp = W := by dsimp only [allWeightWedge]
  have e₂ : C.allWeightK.op s p hp = K := by dsimp only [allWeightK]
  have hP := C.correctedTPolynomial_op (s := s) hp C.allWeightWedge C.allWeightK C.allWeightE a n N
  rw [e₁,e₂] at hP
  rw [C.deRhamCorrectedT_eq_step hp a n (hA.trans_lt hr)]
  exact correctedStep_error (((a/n:ℝ):ℂ) • W) K B (P N) (hA.trans_lt hr)
    (C.deRhamCorrectionAmbient (t := s) hp a n (hA.trans_lt hr)) n N
    (C.deRhamCorrectionAmbient_eq_step hp a n (hA.trans_lt hr)) hP hr hA hB hN

theorem correctedT_norm_bound {r M : ℝ} (hr : r < 1)
    (hA : ‖((a/n:ℝ):ℂ) • W*K‖ ≤ r) (hB : ‖B‖ ≤ M) (hn : n ≠ 0) :
    ‖C.deRhamCorrectedT hp a n (hA.trans_lt hr)‖ ≤ (1+(1-r)⁻¹)^n*M := by
  rw [C.deRhamCorrectedT_eq_step hp a n (hA.trans_lt hr)]
  exact correctedStep_norm (((a/n:ℝ):ℂ) • W) K B (hA.trans_lt hr)
    (C.deRhamCorrectionAmbient (t := s) hp a n (hA.trans_lt hr)) n
    (C.deRhamCorrectionAmbient_eq_step hp a n (hA.trans_lt hr)) hr hA hB hn

theorem chartConjugation_norm_le (g : Q) (T : Y →L[ℂ] Y) :
    ‖C.chartConjugation g T‖ ≤ Real.exp (2 * |s| * C.orbitLength g)*‖T‖ := by
  let A := C.chartAct s p g
  let B₀ := C.chartAct s p g⁻¹
  let M := Real.exp (|s| * C.orbitLength g)
  have hA : ‖A‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (C.chartAct_norm s p g)
  have hB : ‖B₀‖ ≤ M := by
    have h := ContinuousLinearMap.opNorm_le_bound B₀
      (Real.exp_pos (|s| * C.orbitLength g⁻¹)).le (C.chartAct_norm s p g⁻¹)
    change ‖B₀‖ ≤ Real.exp (|s| * C.orbitLength g⁻¹) at h
    rwa [C.orbitLength.inv g] at h
  rw [C.chartConjugation_eq]
  calc
    _ ≤ (‖A‖*‖T‖)*‖B₀‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (M*‖T‖)*M := by gcongr
    _ = _ := by
      dsimp [M]
      rw [show 2 * |s| * C.orbitLength g = |s| * C.orbitLength g + |s| * C.orbitLength g by ring,Real.exp_add]
      ring

theorem differentialGroupPolynomial_error (a : ℝ) (n N : ℕ)
    (hA : ‖((a/n:ℝ):ℂ) • W*K‖ < 1) (g : Q) (E M : ℝ)
    (hE : ‖C.deRhamCorrectedT hp a n hA-(C.correctedTPolynomial
      C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp‖ ≤ E)
    (hM : ‖C.deRhamCorrectedT hp a n hA‖ ≤ M)
    (hM' : ‖(C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp‖ ≤ M) :
    let lam := Real.exp (2 * |s| * C.orbitLength g)+1
    ‖C.deRhamDifferentialGroupFirst hp a n hA g-(C.differentialGroupFirstPolynomial a n N g).op s p hp‖ ≤ lam*E ∧
    ‖C.deRhamDifferentialGroupSecond hp a n hA g-(C.differentialGroupSecondPolynomial a n N g).op s p hp‖ ≤ lam*(2*M*E) := by
  have hG : (C.correctedTPolynomial (C.allWeightWedge.add (C.allWeightDeltaWedge g))
      C.allWeightK C.allWeightE a n N).op s p hp = C.chartConjugation (s := s) (p := p) g
        ((C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp) :=
    C.correctedTPolynomial_group hp a n N g
  have h := groupDefect_error (C.chartConjugation (s := s) (p := p) g) (C.deRhamCorrectedT hp a n hA)
    ((C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp)
    (Real.exp (2 * |s| * C.orbitLength g)) E M (Real.exp_pos _).le (C.chartConjugation_norm_le g) hE hM hM'
  have e₁ : (C.differentialGroupFirstPolynomial a n N g).op s p hp =
      C.chartConjugation (s := s) (p := p) g
        ((C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp) -
      (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp := by
    rw [← hG]
    unfold differentialGroupFirstPolynomial AmbientFormOperator.sub
    rfl
  have e₂ : (C.differentialGroupSecondPolynomial a n N g).op s p hp =
      (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp *
        (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp -
      C.chartConjugation (s := s) (p := p) g
          ((C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp) *
        C.chartConjugation (s := s) (p := p) g
          ((C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp) := by
    rw [← hG]
    unfold differentialGroupSecondPolynomial AmbientFormOperator.sub AmbientFormOperator.mul
    rfl
  intro lam
  rw [e₁,e₂]
  unfold deRhamDifferentialGroupFirst deRhamDifferentialGroupSecond
  exact h

end Bost.Lafforgue.Chart
