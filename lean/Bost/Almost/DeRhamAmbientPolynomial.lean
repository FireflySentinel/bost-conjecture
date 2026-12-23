module

public import Bost.Almost.DeRhamAllWeightInterpolation
public import Bost.Almost.DeRhamDifferentialParameter
public import Bost.Almost.DeRhamNeumannApproximation

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    {C : Chart V Q}

structure AmbientFormOperator (C : Chart V Q) where
  raw : C.Amb → C.Amb
  op : ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → C.wLp s p →L[ℂ] C.wLp s p
  embed : ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : C.wLp s p),
    (op s p hp x : C.Amb) = raw x.val

def AmbientFormOperator.toAllWeight (T : C.AmbientFormOperator) : C.AllWeightOperator where
  raw x := (0,T.raw x.2)
  op s p _ hp := (0 : ℂ →L[ℂ] ℂ).prodMap (T.op s p hp)
  embed s p _ hp x := Prod.ext rfl (T.embed s p hp x.2)

def AmbientFormOperator.zero : C.AmbientFormOperator where
  raw _ := 0
  op _ _ _ _ := 0
  embed _ _ _ _ _ := rfl

def AmbientFormOperator.id : C.AmbientFormOperator where
  raw := _root_.id
  op _ _ _ _ := ContinuousLinearMap.id ℂ _
  embed _ _ _ _ _ := rfl

def AmbientFormOperator.add (S T : C.AmbientFormOperator) : C.AmbientFormOperator where
  raw x := S.raw x+T.raw x
  op s p _ h := S.op s p h+T.op s p h
  embed s p _ h x := by rw [add_apply,Submodule.coe_add,S.embed,T.embed]

def AmbientFormOperator.sub (S T : C.AmbientFormOperator) : C.AmbientFormOperator where
  raw x := S.raw x-T.raw x
  op s p _ h := S.op s p h-T.op s p h
  embed s p _ h x := by rw [sub_apply,Submodule.coe_sub,S.embed,T.embed]

def AmbientFormOperator.mul (S T : C.AmbientFormOperator) : C.AmbientFormOperator where
  raw x := S.raw (T.raw x)
  op s p _ h := S.op s p h*T.op s p h
  embed s p _ h x := by rw [mul_apply_eq_comp,S.embed,T.embed]

def AmbientFormOperator.smul (a : ℂ) (S : C.AmbientFormOperator) : C.AmbientFormOperator where
  raw x := a • S.raw x
  op s p _ h := a • S.op s p h
  embed s p _ h x := by rw [smul_apply,C.amb_coe_smul,S.embed]

def AmbientFormOperator.pow (S : C.AmbientFormOperator) : ℕ → C.AmbientFormOperator
  | 0 => id
  | n+1 => S.mul (S.pow n)

def AmbientFormOperator.geometric (S : C.AmbientFormOperator) : ℕ → C.AmbientFormOperator
  | 0 => zero
  | n+1 => id.add (S.mul (S.geometric n))

section Operators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem eq_differentialRemainder (S : X →L[ℂ] X) (B Q : ℕ → X →L[ℂ] X) (h₀ : Q 0 = 0)
    (h : ∀ j, Q (j+1) = S*Q j+B j*S^j) (m : ℕ) : Q m = differentialRemainder (fun _ => S) B m := by
  have hS (j : ℕ) : differentialChange (fun _ => S) j = S^j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [differentialChange,ih,pow_succ']
  induction m with
  | zero => exact h₀
  | succ m ih => rw [h,ih,differentialRemainder,hS]

theorem neg_smul_comp_eq (c : ℂ) (x y : X →L[ℂ] X) : (-c) • x*y = -(c • x*y) := by
  rw [neg_smul,neg_mul]

theorem correctedT_conj (φ : (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X)) (w w' k e : X →L[ℂ] X) (δ : ℂ)
    (n N : ℕ) (Q Q' : ℕ → X →L[ℂ] X)
    (hQ : ∀ m, Q m = differentialRemainder (fun _ => 1+δ • w*k)
      (fun j => (δ • w)*(e-((j:ℂ)*δ) • (w*k+k*w))) m)
    (hQ' : ∀ m, Q' m = differentialRemainder (fun _ => 1+δ • w'*k)
      (fun j => (δ • w')*(e-((j:ℂ)*δ) • (w'*k+k*w'))) m)
    (hw : φ w = w') (hk : φ k = k) (he : φ e = e) :
    (finiteNeumann (-(δ • w'*k)) N)^n*Q' n = φ ((finiteNeumann (-(δ • w*k)) N)^n*Q n) := by
  let S := 1+δ • w*k
  let S' := 1+δ • w'*k
  let B (j : ℕ) := (δ • w)*(e-((j:ℂ)*δ) • (w*k+k*w))
  let B' (j : ℕ) := (δ • w')*(e-((j:ℂ)*δ) • (w'*k+k*w'))
  have hs : φ S = S' := by
    simp only [S,S',map_add,map_one,map_mul,map_smul,hw,hk]
  have hb (j : ℕ) : φ (B j) = B' j := by
    simp only [B,B',map_add,map_sub,map_mul,map_smul,hw,hk,he]
  have hd (m : ℕ) : φ (differentialChange (fun _ => S) m) = differentialChange (fun _ => S') m ∧
      φ (differentialRemainder (fun _ => S) B m) = differentialRemainder (fun _ => S') B' m := by
    induction m with
    | zero => exact ⟨map_one φ,map_zero φ⟩
    | succ m ih =>
      constructor
      · simp only [differentialChange,map_mul,hs,ih.1]
      · simp only [differentialRemainder,map_add,map_mul,hs,hb,ih.1,ih.2]
  have hf : φ (finiteNeumann (-(δ • w*k)) N) = finiteNeumann (-(δ • w'*k)) N := by
    simp only [finiteNeumann,map_sum,map_pow,map_neg,map_mul,map_smul,hw,hk]
  rw [map_mul,map_pow,hf,hQ,hQ',(hd n).2]

end Operators

variable (C)

def allWeightK : C.AmbientFormOperator :=
  ⟨ (fun x => C.ambOf (C.Kraw (x : V → Lam V)))
    , fun s p _ hp => C.KOp (s := s) (p := p) hp, fun _ _ _ _ _ => rfl⟩

def allWeightE : C.AmbientFormOperator :=
  ⟨ (fun x => C.ambOf (C.Eraw (x : V → Lam V)))
    , fun s p _ hp => C.EOp (s := s) (p := p) hp, fun _ _ _ _ _ => rfl⟩

def allWeightWedge : C.AmbientFormOperator :=
  ⟨ (fun u => C.ambOf (fun v => C.wedgeField (fderiv ℝ rhoP) v (u v)))
    , fun s p _ _ => C.rhoWedgeOp s p, fun _ _ _ _ u => by
      apply AEEqFun.ext
      have h := C.rhoWedgeOp_coe u
      exact h.trans (C.pt_coe_ambOf ((C.rhoWedgeOp _ _ u).val.aestronglyMeasurable.congr h)).symm⟩

def allWeightDeltaWedge (g : Q) : C.AmbientFormOperator :=
  ⟨ (fun u => C.ambOf (fun v => C.wedgeField (fderiv ℝ (C.weightDelta g)) v (u v)))
    , fun s p _ _ => C.deltaWedgeOp (s := s) (p := p) g, fun _ _ _ _ u => by
      apply AEEqFun.ext
      have h := C.deltaWedgeOp_coe g u
      exact h.trans (C.pt_coe_ambOf ((C.deltaWedgeOp g u).val.aestronglyMeasurable.congr h)).symm⟩

def correctionStepPolynomial (w k : C.AmbientFormOperator) (a : ℝ) (n : ℕ) : C.AmbientFormOperator :=
  AmbientFormOperator.id.add ((w.smul ((a/n:ℝ):ℂ)).mul k)

def correctionRemainderPolynomial (w k e : C.AmbientFormOperator) (a : ℝ) (n : ℕ) :
    ℕ → C.AmbientFormOperator
  | 0 => .zero
  | j+1 =>
      let δ := ((a/n:ℝ):ℂ)
      let b := (w.smul δ).mul (e.sub (((w.mul k).add (k.mul w)).smul ((j:ℂ)*δ)))
      ((C.correctionStepPolynomial w k a n).mul (correctionRemainderPolynomial w k e a n j)).add
        (b.mul ((C.correctionStepPolynomial w k a n).pow j))

def correctedTPolynomial (w k e : C.AmbientFormOperator) (a : ℝ) (n N : ℕ) : C.AmbientFormOperator :=
  let s := (w.smul (-((a/n:ℝ):ℂ))).mul k
  ((s.geometric N).pow n).mul (C.correctionRemainderPolynomial w k e a n n)

def differentialGroupFirstPolynomial (a : ℝ) (n N : ℕ) (g : Q) : C.AmbientFormOperator :=
  (C.correctedTPolynomial (C.allWeightWedge.add (C.allWeightDeltaWedge g)) C.allWeightK C.allWeightE a n N).sub
    (C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N)

def differentialGroupSecondPolynomial (a : ℝ) (n N : ℕ) (g : Q) : C.AmbientFormOperator :=
  let B := C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N
  let G := C.correctedTPolynomial (C.allWeightWedge.add (C.allWeightDeltaWedge g)) C.allWeightK C.allWeightE a n N
  (B.mul B).sub (G.mul G)

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)

theorem AmbientFormOperator.op_pow (T : C.AmbientFormOperator) (n : ℕ) :
    (T.pow n).op s p hp = (T.op s p hp)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T.op s p hp * (T.pow n).op s p hp = _
    rw [ih,pow_succ']

theorem AmbientFormOperator.op_geometric (T : C.AmbientFormOperator) (N : ℕ) :
    (T.geometric N).op s p hp = finiteNeumann (T.op s p hp) N := by
  induction N with
  | zero => simp only [AmbientFormOperator.geometric,AmbientFormOperator.zero,finiteNeumann,
      Finset.range_zero,Finset.sum_empty]
  | succ n ih =>
    change 1+T.op s p hp * (T.geometric n).op s p hp = _
    rw [ih,finiteNeumann_succ]

theorem correctionRemainderPolynomial_op (w k e : C.AmbientFormOperator) (a : ℝ) (n m : ℕ) :
    (C.correctionRemainderPolynomial w k e a n m).op s p hp =
      differentialRemainder (fun _ => 1+((a/n:ℝ):ℂ) • w.op s p hp*k.op s p hp)
        (fun j => (((a/n:ℝ):ℂ) • w.op s p hp) *
          (e.op s p hp-((j:ℂ)*((a/n:ℝ):ℂ)) • (w.op s p hp*k.op s p hp+k.op s p hp*w.op s p hp))) m :=
  eq_differentialRemainder (1+((a/n:ℝ):ℂ) • w.op s p hp*k.op s p hp)
    (fun j => (((a/n:ℝ):ℂ) • w.op s p hp) *
      (e.op s p hp-((j:ℂ)*((a/n:ℝ):ℂ)) • (w.op s p hp*k.op s p hp+k.op s p hp*w.op s p hp)))
    (fun m => (C.correctionRemainderPolynomial w k e a n m).op s p hp) rfl
    (fun j => congrArg (fun z => (C.correctionStepPolynomial w k a n).op s p hp *
          (C.correctionRemainderPolynomial w k e a n j).op s p hp +
        (((a/n:ℝ):ℂ) • w.op s p hp) *
          (e.op s p hp-((j:ℂ)*((a/n:ℝ):ℂ)) • (w.op s p hp*k.op s p hp+k.op s p hp*w.op s p hp))*z)
      (AmbientFormOperator.op_pow C hp (C.correctionStepPolynomial w k a n) j)) m

theorem correctedTPolynomial_op (w k e : C.AmbientFormOperator) (a : ℝ) (n N : ℕ) :
    (C.correctedTPolynomial w k e a n N).op s p hp =
      (finiteNeumann (-(((a/n:ℝ):ℂ) • w.op s p hp*k.op s p hp)) N)^n *
        (C.correctionRemainderPolynomial w k e a n n).op s p hp := by
  let T := (w.smul (-((a/n:ℝ):ℂ))).mul k
  have h : ((T.geometric N).pow n).op s p hp =
      (finiteNeumann (-(((a/n:ℝ):ℂ) • w.op s p hp*k.op s p hp)) N)^n :=
    (AmbientFormOperator.op_pow C hp (T.geometric N) n).trans
      (congrArg (fun z => z^n) ((AmbientFormOperator.op_geometric C hp T N).trans
        (congrArg (fun z => finiteNeumann z N)
          (neg_smul_comp_eq ((a/n:ℝ):ℂ) (w.op s p hp) (k.op s p hp)))))
  exact congrArg (fun z => z*(C.correctionRemainderPolynomial w k e a n n).op s p hp) h

theorem correctedTPolynomial_remainder (a : ℝ) (n : ℕ)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp s p*C.KOp (s := s) hp‖ < 1) :
    (C.correctionRemainderPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n n).op s p hp =
      differentialRemainder (fun _ => (C.deRhamCorrectionAmbientStep (t := s) hp (a/n) hA).val)
        (C.correctionStepAmbientB (t := s) hp a n) n := by
  have hS : 1+((a/n:ℝ):ℂ) • C.rhoWedgeOp s p*C.KOp (s := s) hp =
      (C.deRhamCorrectionAmbientStep (t := s) hp (a/n) hA).val :=
    (differentialStepUnit_val _ _ hA).symm
  have hB : (fun j : ℕ => (((a/n:ℝ):ℂ) • C.rhoWedgeOp s p) *
      (C.EOp (s := s) hp-((j:ℂ)*((a/n:ℝ):ℂ)) • (C.rhoWedgeOp s p*C.KOp (s := s) hp+
        C.KOp (s := s) hp*C.rhoWedgeOp s p))) = C.correctionStepAmbientB (t := s) hp a n := by
    funext j
    have hc : (j:ℂ)*((a/n:ℝ):ℂ) = (((j:ℝ)*(a/n):ℝ):ℂ) := by
      simp only [Complex.ofReal_mul,Complex.ofReal_natCast]
    exact congrArg (fun c : ℂ => (((a/n:ℝ):ℂ) • C.rhoWedgeOp s p) *
      (C.EOp (s := s) hp-c • (C.rhoWedgeOp s p*C.KOp (s := s) hp+C.KOp (s := s) hp*C.rhoWedgeOp s p))) hc
  exact (C.correctionRemainderPolynomial_op hp C.allWeightWedge C.allWeightK C.allWeightE a n n).trans
    (congrArg₂ (fun S B => differentialRemainder (fun _ : ℕ => S) B n) hS hB)

theorem correctedTPolynomial_group (a : ℝ) (n N : ℕ) (g : Q) :
    (C.correctedTPolynomial (C.allWeightWedge.add (C.allWeightDeltaWedge g))
      C.allWeightK C.allWeightE a n N).op s p hp =
      C.chartConjugation g ((C.correctedTPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n N).op s p hp) :=
  (C.correctedTPolynomial_op hp (C.allWeightWedge.add (C.allWeightDeltaWedge g)) C.allWeightK C.allWeightE
    a n N).trans
    ((correctedT_conj (C.chartConjugation (s := s) (p := p) g) (C.rhoWedgeOp s p)
      (C.rhoWedgeOp s p+C.deltaWedgeOp g) (C.KOp (s := s) hp) (C.EOp (s := s) hp) ((a/n:ℝ):ℂ) n N
      (fun m => (C.correctionRemainderPolynomial C.allWeightWedge C.allWeightK C.allWeightE a n m).op s p hp)
      (fun m => (C.correctionRemainderPolynomial (C.allWeightWedge.add (C.allWeightDeltaWedge g))
        C.allWeightK C.allWeightE a n m).op s p hp)
      (fun m => C.correctionRemainderPolynomial_op hp C.allWeightWedge C.allWeightK C.allWeightE a n m)
      (fun m => C.correctionRemainderPolynomial_op hp (C.allWeightWedge.add (C.allWeightDeltaWedge g))
        C.allWeightK C.allWeightE a n m)
      (C.chartConjugation_W g) (C.chartConjugation_K hp g) (C.chartConjugation_E hp g)).trans
      (congrArg (C.chartConjugation g)
        (C.correctedTPolynomial_op hp C.allWeightWedge C.allWeightK C.allWeightE a n N).symm))

end Bost.Lafforgue.Chart
