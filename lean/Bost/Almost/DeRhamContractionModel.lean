module

public import Bost.Almost.DeRhamContractionShift

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

theorem orderedStepUnits_const {R : Type*} [Ring R] (u : Rˣ) (m : ℕ) :
    orderedStepUnits (fun _ => u) m=u^m := by
  induction m with
  | zero => rw [orderedStepUnits,pow_zero]
  | succ m ih => rw [orderedStepUnits,ih,pow_succ']

theorem norm_mul_mul_sub_le {R : Type*} [NormedRing R] (A B J T : R) {a b : ℝ}
    (h : ‖A-B‖≤a) (hT : ‖T‖≤b) : ‖A*J*T-B*J*T‖≤a*‖J‖*b := by
  rw [← sub_mul,← sub_mul]
  exact (norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) hT
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h) (norm_nonneg _)))

theorem norm_conj_oneSub_pow_sub_le {R : Type*} [NormedRing R] [CompleteSpace R]
    (h1 : ‖(1:R)‖≤1) (x J : R) {r : ℝ} (hr : r<1) (hx : ‖x‖≤r) (n : ℕ) {N : ℕ} (hN : N≠0) :
    ‖((Units.oneSub x (hx.trans_lt hr))^n)⁻¹.val*J*((Units.oneSub x (hx.trans_lt hr))^n).val-
        (finiteNeumann x N)^n*J*(1-x)^n‖≤
      (n:ℝ)*(2*(1+(1-r)⁻¹)+1)^n*(1+(1-r)⁻¹)*‖J‖*2^n*r^N := by
  let S := Units.oneSub x (hx.trans_lt hr)
  let M := 1+(1-r)⁻¹
  let L := 2*M+1
  let M' := ‖(1:R)‖+(1-r)⁻¹
  let L' := 2*M'+1
  have hM : M'≤M := add_le_add_left h1 _
  have hL : L'≤L := by dsimp [L',L]; linarith
  have hr₀ : 0≤r := (norm_nonneg _).trans hx
  have hM₀ : 0≤M' := by dsimp [M']; positivity [sub_pos.mpr hr]
  have hL₀ : 0≤L' := by dsimp [L']; positivity
  have hI : ‖(S^n)⁻¹.val-(finiteNeumann x N)^n‖≤(n:ℝ)*L^n*M*r^N := by
    rw [← inv_pow,Units.val_pow_eq_pow_val]
    have hE := invPowerNeumann_error x hr hx n hN
    change ‖(S⁻¹.val)^n-(finiteNeumann x N)^n‖≤(n:ℝ)*L'^n*M'*r^N at hE
    exact hE.trans (by gcongr)
  have hT : ‖(1-x)^n‖≤2^n := by
    have hstep : ‖1-x‖≤2 :=
      ((norm_sub_le _ _).trans (add_le_add h1 (hx.trans hr.le))).trans_eq one_add_one_eq_two
    rcases n.eq_zero_or_pos with hn|hn
    · simpa only [hn,pow_zero] using h1
    · exact (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) hstep _)
  have hv : (S^n).val=(1-x)^n := by rw [Units.val_pow_eq_pow_val,Units.val_oneSub]
  change ‖(S^n)⁻¹.val*J*(S^n).val-(finiteNeumann x N)^n*J*(1-x)^n‖≤(n:ℝ)*L^n*M*‖J‖*2^n*r^N
  rw [hv]
  exact (norm_mul_mul_sub_le _ _ J _ hI hT).trans_eq (by ring)

theorem norm_conj_sub_neumann_le {R : Type*} [NormedRing R] [CompleteSpace R]
    (h1 : ‖(1:R)‖≤1) (x J : R) {r : ℝ} (hr : r<1) (hx : ‖x‖≤r) (n : ℕ) {N : ℕ} (hN : N≠0)
    (T : Rˣ) (V W : R) (hT : T=(Units.oneSub x (hx.trans_lt hr))^n)
    (hV : V=(finiteNeumann x N)^n) (hW : W=(1-x)^n) :
    ‖T⁻¹.val*J*T.val-V*J*W‖≤(n:ℝ)*(2*(1+(1-r)⁻¹)+1)^n*(1+(1-r)⁻¹)*‖J‖*2^n*r^N := by
  subst hT hV hW
  exact norm_conj_oneSub_pow_sub_le h1 x J hr hx n hN

end Bost.Lafforgue

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (a : ℝ) (n : ℕ)

local notation "Y" => C.wLp t p
local notation "W" => C.allWeightWedge
local notation "K" => C.allWeightK
local notation "U" => AmbientFormOperator.pow (C.correctionStepPolynomial W K a n) n
local notation "R" N => (AmbientFormOperator.pow (AmbientFormOperator.geometric (AmbientFormOperator.mul (AmbientFormOperator.smul (-((a/n:ℝ):ℂ)) W) K) N) n)

theorem correctionStepPolynomial_pow_op
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ < 1) :
    (U).op t p hp=(C.deRhamCorrectionAmbient (t := t) hp a n hA).val := by
  have hstep : (C.correctionStepPolynomial W K a n).op t p hp=
      (C.deRhamCorrectionAmbientStep (t := t) hp (a/n) hA).val := (differentialStepUnit_val _ _ _).symm
  exact (AmbientFormOperator.op_pow C hp _ n).trans ((congrArg (fun z => z^n) hstep).trans
    ((Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val (orderedStepUnits_const _ n)).symm))

def correctedContractionFormPolynomial (N : ℕ) (J : Y →L[ℂ] Y) : Y →L[ℂ] Y :=
  (R N).op t p hp*J*(U).op t p hp

theorem correctedContractionFormPolynomial_error
    (J : Y →L[ℂ] Y) {r : ℝ} (hr : r<1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖≤r)
    {N : ℕ} (hN : N≠0) :
    let M := 1+(1-r)⁻¹
    let L := 2*M+1
    let U₀ := C.deRhamCorrectionAmbient (t := t) hp a n (hA.trans_lt hr)
    ‖U₀⁻¹.val*J*U₀.val-C.correctedContractionFormPolynomial hp a n N J‖≤
      (n:ℝ)*L^n*M*‖J‖*2^n*r^N := by
  let x : Y →L[ℂ] Y := -(((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp)
  have hx : ‖x‖≤r := by simpa only [x,norm_neg] using hA
  have hU : C.deRhamCorrectionAmbient (t := t) hp a n (hA.trans_lt hr)=
      (Units.oneSub x (hx.trans_lt hr))^n := orderedStepUnits_const _ n
  have h₁ : (R N).op t p hp=(finiteNeumann x N)^n :=
    (AmbientFormOperator.op_pow C hp _ n).trans (congrArg (fun z => z^n)
      ((AmbientFormOperator.op_geometric C hp _ N).trans
        (congrArg (fun z => finiteNeumann z N) (neg_smul_comp_eq _ _ _))))
  have h₂ : (U).op t p hp=(1-x)^n :=
    (AmbientFormOperator.op_pow C hp _ n).trans (congrArg (fun z => z^n) (sub_neg_eq_add _ _).symm)
  exact norm_conj_sub_neumann_le ContinuousLinearMap.norm_id_le x J hr hx n hN _ _ _ hU h₁ h₂

end Bost.Lafforgue.Chart
