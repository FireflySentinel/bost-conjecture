module

public import Bost.Lafforgue.Poincare.EquivariantWedge

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem scalarMul_graph {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : V → ℝ)
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hMb : ∀ x, |m x| ≤ B) (hDm : ∀ x, ‖(fderiv ℝ m x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ D)
    (x : C.wLp s p × C.wLp s p) (hx : x ∈ C.Edom s p) :
    (C.scalarMulOp m hm.continuous hB hMb x.1,
      C.scalarMulOp m hm.continuous hB hMb x.2 + C.wedgeMulOp (fderiv ℝ m) (hm.continuous_fderiv (by simp)) hD hDm x.1) ∈ C.Edom s p := by
  let M : C.wLp s p →L[ℂ] C.wLp s p := C.scalarMulOp m hm.continuous hB hMb
  let W : C.wLp s p →L[ℂ] C.wLp s p := C.wedgeMulOp (fderiv ℝ m) (hm.continuous_fderiv (by simp)) hD hDm
  let F : C.wLp s p × C.wLp s p →L[ℂ] C.wLp s p × C.wLp s p :=
    (M.comp (ContinuousLinearMap.fst ℂ _ _)).prod (M.comp (ContinuousLinearMap.snd ℂ _ _) + W.comp (ContinuousLinearMap.fst ℂ _ _))
  have he : C.Edom s p ≤ (C.Edom s p).comap F.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro y ⟨ω,hω,h1,h2⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_ofPred.2 ?_))
      let η := TForm.smulFun m ω
      have hη : η.IsTest := by
        intro k
        refine ⟨hm.smul (hω k).1,(hω k).2.mono fun z hz => ?_⟩
        intro hz'
        apply hz
        change m z • ω k z = 0
        rw [hz']; exact smul_zero (A := Alt V k) (m z)
      have hωc := C.pt_continuous_frmT ω fun k => (hω k).1.continuous
      have hωdc := C.pt_continuous_frmT ω.d (fun k => ((GraphCutoff.isTest_d hω) k).1.continuous)
      refine ⟨η,hη,?_ ,?_⟩
      · change (M y.1 : C.Amb) = C.ambOf (C.frmT η)
        rw [C.scalarMulOp_ambOf m hm.continuous hB hMb y.1 hωc h1]
        exact congrArg C.ambOf (funext fun z => (C.frmT_smulFun m ω z).symm)
      · change ((M y.2 + W y.1 : C.wLp s p) : C.Amb) = C.ambOf (C.frmT η.d)
        rw [Submodule.coe_add,C.scalarMulOp_ambOf m hm.continuous hB hMb y.2 hωdc h2]
        have hw := C.wedgeMulOp_ambOf (fderiv ℝ m) (hm.continuous_fderiv (by simp)) hD hDm y.1 hωc h1
        change (W y.1 : C.Amb) = _ at hw
        have hsm : Continuous (fun z => (m z : ℂ) • C.frmT ω.d z) := (Complex.continuous_ofReal.comp hm.continuous).smul hωdc
        rw [hw,← C.pt_ambOf_add hsm.aestronglyMeasurable
          (C.wedgeRaw_continuous (hm.continuous_fderiv (by simp)) hωc).aestronglyMeasurable]
        congr 1
        funext z
        change (m z : ℂ) • C.frmT ω.d z + C.frmT (TForm.wedge (fderiv ℝ m) (C.unfrm (C.frmT ω))) z = C.frmT η.d z
        rw [C.unfrm_frmT,← C.frmT_smulFun]
        calc C.frmT (TForm.smulFun m ω.d) z + C.frmT (TForm.wedge (fderiv ℝ m) ω) z =
            C.frmT (TForm.smulFun m ω.d + TForm.wedge (fderiv ℝ m) ω) z := congrFun (C.pt_frmT_add _ _).symm z
          _ = C.frmT η.d z := by dsimp [η]; rw [d_smulFun _ _ (hm.differentiable (by simp)) (fun k => (hω k).1.differentiable (by simp))]
    · exact (C.testGraph s p).isClosed_topologicalClosure.preimage F.continuous
  exact he hx

noncomputable def hatScalarMulOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : V → ℝ) (hm : Continuous m)
    {B : ℝ} (hB : 0 ≤ B) (hMb : ∀ x, |m x| ≤ B) : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (ContinuousLinearMap.id ℂ ℂ).prodMap (C.scalarMulOp m hm hB hMb)

noncomputable def hatMultiplierDefect {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (m : V → ℝ)
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hMb : ∀ x, |m x| ≤ B) (hDm : ∀ x, ‖(fderiv ℝ m x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ D) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p)).comp
    ((C.wedgeMulOp (fderiv ℝ m) (hm.continuous_fderiv (by simp)) hD hDm).comp (ContinuousLinearMap.snd ℂ _ _) +
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (C.oneW hz - C.scalarMulOp m hm.continuous hB hMb (C.oneW hz))).comp (ContinuousLinearMap.fst ℂ _ _))

theorem hatScalarMul_graph {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (m : V → ℝ)
    (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hMb : ∀ x, |m x| ≤ B) (hDm : ∀ x, ‖(fderiv ℝ m x).comp ((C.frame x).symm : V →L[ℝ] V)‖ ≤ D)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx : x ∈ C.Ehat s p) :
    (C.hatScalarMulOp m hm.continuous hB hMb x.1,
      C.hatScalarMulOp m hm.continuous hB hMb x.2 + C.hatMultiplierDefect hz m hm hB hD hMb hDm x.1) ∈ C.Ehat s p := by
  let M : C.wLp s p →L[ℂ] C.wLp s p := C.scalarMulOp m hm.continuous hB hMb
  let W : C.wLp s p →L[ℂ] C.wLp s p := C.wedgeMulOp (fderiv ℝ m) (hm.continuous_fderiv (by simp)) hD hDm
  have h := (C.mem_Ehat_iff hz x).1 hx
  apply (C.mem_Ehat_iff hz _).2
  refine ⟨by simpa [hatScalarMulOp,hatMultiplierDefect] using h.1,?_⟩
  have h' := C.scalarMul_graph m hm hB hD hMb hDm _ h.2
  change (M x.1.2, M x.2.2 + (W x.1.2 + x.1.1 • (C.oneW hz-M (C.oneW hz))) - x.1.1 • C.oneW hz) ∈ C.Edom s p
  have he : M x.2.2 + (W x.1.2 + x.1.1 • (C.oneW hz-M (C.oneW hz))) - x.1.1 • C.oneW hz =
      M (x.2.2-x.1.1 • C.oneW hz) + W x.1.2 := by rw [map_sub,map_smul,smul_sub]; abel
  rw [he]
  exact h'

end Chart

end Bost.Lafforgue
