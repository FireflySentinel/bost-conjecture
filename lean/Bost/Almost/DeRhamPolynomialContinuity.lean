module

public import Bost.Almost.DeRhamAmbientPolynomial

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)

theorem correctedTPolynomial_continuous {Z : Type*} [TopologicalSpace Z]
    (w : Z → C.AmbientFormOperator) (k e : C.AmbientFormOperator) (a : Z → ℝ) (n N : ℕ)
    (hw : Continuous fun z => (w z).op s p hp) (ha : Continuous a) :
    Continuous fun z => (C.correctedTPolynomial (w z) k e (a z) n N).op s p hp := by
  let δ (z : Z) := ((a z/(n:ℝ):ℝ):ℂ)
  let S (z : Z) := C.correctionStepPolynomial (w z) k (a z) n
  let b (j : ℕ) (z : Z) := ((δ z) • (w z).op s p hp)*((e.op s p hp)-
    ((j:ℂ)*δ z) • ((w z).op s p hp*k.op s p hp+k.op s p hp*(w z).op s p hp))
  have hδ : Continuous δ := Complex.continuous_ofReal.comp (ha.div_const _)
  have hk : Continuous fun _ : Z => k.op s p hp := continuous_const
  have he : Continuous fun _ : Z => e.op s p hp := continuous_const
  have hS : Continuous fun z => (S z).op s p hp :=
    continuous_const.add ((hδ.smul hw).mul hk)
  have hb (j : ℕ) : Continuous (b j) :=
    ((hδ.smul hw).mul (he.sub ((continuous_const.mul hδ).smul ((hw.mul hk).add (hk.mul hw)))))
  have hR (m : ℕ) : Continuous fun z => (C.correctionRemainderPolynomial (w z) k e (a z) n m).op s p hp := by
    induction m with
    | zero => exact continuous_const
    | succ m ih =>
      refine ((hS.mul ih).add ((hb m).mul (hS.pow m))).congr (fun z => ?_)
      change (S z).op s p hp*(C.correctionRemainderPolynomial (w z) k e (a z) n m).op s p hp+
        b m z*((S z).op s p hp)^m =
        (S z).op s p hp*(C.correctionRemainderPolynomial (w z) k e (a z) n m).op s p hp+
          b m z*((S z).pow m).op s p hp
      rw [AmbientFormOperator.op_pow]
  let X (z : Z) := -((δ z) • (w z).op s p hp*k.op s p hp)
  have hX : Continuous X := ((hδ.smul hw).mul hk).neg
  have hP : Continuous fun z => finiteNeumann (X z) N := by
    unfold finiteNeumann
    exact continuous_finsetSum _ fun i _ => hX.pow i
  refine ((hP.pow n).mul (hR n)).congr fun z => ?_
  exact (C.correctedTPolynomial_op hp (w z) k e (a z) n N).symm

theorem differentialGroupFirstPolynomial_continuous [IsTopologicalGroup Q] (n N : ℕ) :
    Continuous fun z : ℝ × Q => (C.differentialGroupFirstPolynomial z.1 n N z.2).op s p hp := by
  have h0 : Continuous fun _ : ℝ × Q => C.rhoWedgeOp s p := continuous_const
  have hw : Continuous fun z : ℝ × Q => (C.allWeightWedge.add (C.allWeightDeltaWedge z.2)).op s p hp :=
    h0.add (C.deltaWedgeOp_continuous.comp continuous_snd)
  exact (C.correctedTPolynomial_continuous hp _ _ _ Prod.fst n N hw continuous_fst).sub
    (C.correctedTPolynomial_continuous hp _ _ _ Prod.fst n N h0 continuous_fst)

theorem differentialGroupSecondPolynomial_continuous [IsTopologicalGroup Q] (n N : ℕ) :
    Continuous fun z : ℝ × Q => (C.differentialGroupSecondPolynomial z.1 n N z.2).op s p hp := by
  have h0 : Continuous fun _ : ℝ × Q => C.rhoWedgeOp s p := continuous_const
  have hw : Continuous fun z : ℝ × Q => (C.allWeightWedge.add (C.allWeightDeltaWedge z.2)).op s p hp :=
    h0.add (C.deltaWedgeOp_continuous.comp continuous_snd)
  have h₁ := C.correctedTPolynomial_continuous hp (fun _ : ℝ × Q => C.allWeightWedge) C.allWeightK C.allWeightE
    Prod.fst n N h0 continuous_fst
  have h₂ := C.correctedTPolynomial_continuous hp
    (fun z : ℝ × Q => C.allWeightWedge.add (C.allWeightDeltaWedge z.2)) C.allWeightK C.allWeightE
    Prod.fst n N hw continuous_fst
  exact (h₁.mul h₁).sub (h₂.mul h₂)

end Bost.Lafforgue.Chart
