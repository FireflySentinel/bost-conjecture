module

public import Bost.Lafforgue.Poincare.EquivariantWeightGeo
public import Bost.Lafforgue.Poincare.TransposeActions

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def hatActOp (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) := (ContinuousLinearMap.id ℂ ℂ).prodMap (C.actOp s p hs g)

theorem hatActOp_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q) (x : ℂ × C.wLp s p) :
    C.hatActOp s p hs g x = (x.1, C.actOp s p hs g x.2) := rfl

theorem hatActOp_inv {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q) (x : ℂ × C.wLp s p) :
    C.hatActOp s p hs g (C.hatActOp s p hs g⁻¹ x) = x := by
  rw [C.hatActOp_apply, C.hatActOp_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  change C.actAmb g (C.actAmb g⁻¹ (x.2 : C.Amb)) = (x.2 : C.Amb)
  rw [C.pt_actAmb_mul, mul_inv_cancel, C.pt_actAmb_one]

theorem actAmb_oneAmb (g : Q) : C.actAmb g C.oneAmb = C.oneAmb := by
  unfold oneAmb
  have h := C.continuous_frmT (fun k => (GraphCutoff.smooth_constForm (V := V) 1 k).continuous)
  rw [C.actAmb_ambOf_eq g h.aestronglyMeasurable]
  simp only [actRaw, C.unfrm_frmT, TForm.act_constForm]

theorem actOp_mem_Edom {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q)
    (x : C.wLp s p × C.wLp s p) (hx : x ∈ C.Edom s p) :
    (C.actOp s p hs g x.1, C.actOp s p hs g x.2) ∈ C.Edom s p := by
  let T : (C.wLp s p × C.wLp s p) →L[ℂ] (C.wLp s p × C.wLp s p) :=
    (C.actOp s p hs g).prodMap (C.actOp s p hs g)
  have hle : C.Edom s p ≤ (C.Edom s p).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro y ⟨ω,hω,h1,h2⟩
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_ofPred.2 ?_))
      refine ⟨TForm.act g ω, C.pt_isTest_act g ω hω, ?_, ?_⟩
      · change C.actAmb g (y.1 : C.Amb) = _
        rw [h1, C.pt_actAmb_ambOf_frmT g ω hω]
      · change C.actAmb g (y.2 : C.Amb) = _
        rw [h2, C.pt_actAmb_ambOf_frmT g ω.d (GraphCutoff.isTest_d hω), C.act_d g ω (fun k => (hω k).1)]
    · exact (C.testGraph s p).isClosed_topologicalClosure.preimage T.continuous
  exact hle hx

theorem augment_action_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (A : X →L[ℂ] X) (e : X) (ha : A e = e)
    (hD : ∀ z ∈ D, (A z.1,A z.2) ∈ D) (x : (ℂ × X) × (ℂ × X))
    (hx : x.2.1 = 0 ∧ (x.1.2,x.2.2 - x.1.1 • e) ∈ D) :
    x.2.1 = 0 ∧ (A x.1.2,A x.2.2 - x.1.1 • e) ∈ D := by
  refine ⟨hx.1,?_⟩
  have h := hD (x.1.2,x.2.2-x.1.1 • e) hx.2
  change (A x.1.2, A (x.2.2 - x.1.1 • e)) ∈ D at h
  rw [map_sub, map_smul, ha] at h
  exact h

theorem hatActOp_mem_Ehat {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx : x ∈ C.Ehat s p) :
    (C.hatActOp s p hz.2.2.1.le g x.1, C.hatActOp s p hz.2.2.1.le g x.2) ∈ C.Ehat s p := by
  let A := C.actOp s p hz.2.2.1.le g
  have ha : A (C.oneW hz) = C.oneW hz := Subtype.ext (C.actAmb_oneAmb g)
  have hb := augment_action_aux (C.Edom s p) A (C.oneW hz) ha (C.actOp_mem_Edom hz.2.2.1.le g) x ((C.mem_Ehat_iff hz x).1 hx)
  exact (C.mem_Ehat_iff hz _).2 hb

noncomputable def hatResidualOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (C.hatActOp s p hz.2.2.1.le g).comp ((C.Jop s p).comp (C.hatActOp s p hz.2.2.1.le g⁻¹)) - C.Jop s p

theorem Jop_ignore_scalar {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (x : ℂ × C.wLp s p) :
    C.Jop s p x = C.Jop s p (0,x.2) := by
  have h1 := C.Jop_apply hz x
  have h2 := C.Jop_apply hz (0,x.2)
  have he : C.JAmb (x.1,(x.2 : C.Amb)) = C.JAmb (0,(x.2 : C.Amb)) := by
    simp only [JAmb, C.Jraw_eq]
  exact Prod.ext (h1.1.trans ((congrArg Prod.fst he).trans h2.1.symm))
    (Subtype.ext (h1.2.trans ((congrArg Prod.snd he).trans h2.2.symm)))

theorem hatResidual_snd {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) (x : ℂ × C.wLp s p) :
    (C.hatResidualOp hz g x).2 = C.JresidualOp hz g x.2 := by
  change C.actOp s p hz.2.2.1.le g (C.Jop s p (x.1,C.actOp s p hz.2.2.1.le g⁻¹ x.2)).2 - (C.Jop s p x).2 = _
  have h1 := C.Jop_ignore_scalar hz (x.1,C.actOp s p hz.2.2.1.le g⁻¹ x.2)
  have h2 := C.Jop_ignore_scalar hz x
  exact congrArg₂ (· - ·) (congrArg (fun u : ℂ × C.wLp s p => C.actOp s p hz.2.2.1.le g u.2) h1) (congrArg Prod.snd h2)

theorem compact_of_snd_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (F : X →L[ℂ] (ℂ × Y)) (G : X →L[ℂ] Y)
    (hG : IsCompactOperator G) (hFG : ∀ x, (F x).2 = G x) : IsCompactOperator F := by
  let F₁ : X →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ Y).comp F
  let I₁ : ℂ →L[ℂ] (ℂ × Y) := ContinuousLinearMap.inl ℂ ℂ Y
  let I₂ : Y →L[ℂ] (ℂ × Y) := ContinuousLinearMap.inr ℂ ℂ Y
  have h1 : IsCompactOperator F₁ := isCompactOperator_of_locallyCompactSpace_dom F₁
  have he : F = I₁.comp F₁ + I₂.comp G := by
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (by simp [I₁,I₂,F₁]) (by simpa [I₁,I₂,F₁] using hFG x)
  rw [he]
  exact (h1.clm_comp I₁).add (hG.clm_comp I₂)

theorem hatResidualOp_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    IsCompactOperator (C.hatResidualOp hz g) := by
  let G := (C.JresidualOp hz g).comp (ContinuousLinearMap.snd ℂ ℂ (C.wLp s p))
  exact compact_of_snd_aux (C.hatResidualOp hz g) G ((C.JresidualOp_compact hz g).comp_clm _) (C.hatResidual_snd hz g)

theorem residual_chain_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ (X × X)) (A Ai J : X →L[ℂ] X) (hA : ∀ x, A (Ai x) = x)
    (hD : ∀ x ∈ D, (A x.1,A x.2) ∈ D) (hDi : ∀ x ∈ D, (Ai x.1,Ai x.2) ∈ D)
    (hJ : ∀ x ∈ D, (J x.1,x.1-J x.2) ∈ D) (x : X × X) (hx : x ∈ D) :
    ((A (J (Ai x.1)) - J x.1), -(A (J (Ai x.2)) - J x.2)) ∈ D := by
  have h1 := hDi x hx
  have h2 := hJ _ h1
  have h3 := hD _ h2
  change (A (J (Ai x.1)), A (Ai x.1 - J (Ai x.2))) ∈ D at h3
  rw [map_sub, hA] at h3
  have h4 := D.sub_mem h3 (hJ x hx)
  have he : ((A (J (Ai x.1)), x.1 - A (J (Ai x.2))) - (J x.1,x.1 - J x.2)) =
      (A (J (Ai x.1)) - J x.1,-(A (J (Ai x.2)) - J x.2)) := by
    apply Prod.ext
    · rfl
    · change x.1 - A (J (Ai x.2)) - (x.1 - J x.2) = -(A (J (Ai x.2)) - J x.2)
      abel
  rw [← he]
  exact h4

theorem hatResidual_mem_Ehat {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx : x ∈ C.Ehat s p) :
    (C.hatResidualOp hz g x.1, -C.hatResidualOp hz g x.2) ∈ C.Ehat s p :=
  residual_chain_aux (C.Ehat s p) (C.hatActOp s p hz.2.2.1.le g) (C.hatActOp s p hz.2.2.1.le g⁻¹) (C.Jop s p)
    (C.hatActOp_inv hz.2.2.1.le g) (C.hatActOp_mem_Ehat hz g) (C.hatActOp_mem_Ehat hz g⁻¹) (C.Jop_mem_Ehat hz) x hx

theorem compact_prodMap_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A B : X →L[ℂ] X) (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    IsCompactOperator (A.prodMap B) := by
  let A₀ := (ContinuousLinearMap.inl ℂ X X).comp (A.comp (ContinuousLinearMap.fst ℂ X X))
  let B₀ := (ContinuousLinearMap.inr ℂ X X).comp (B.comp (ContinuousLinearMap.snd ℂ X X))
  have hA₀ : IsCompactOperator A₀ := (hA.comp_clm (ContinuousLinearMap.fst ℂ X X)).clm_comp (ContinuousLinearMap.inl ℂ X X)
  have hB₀ : IsCompactOperator B₀ := (hB.comp_clm (ContinuousLinearMap.snd ℂ X X)).clm_comp (ContinuousLinearMap.inr ℂ X X)
  have he : A.prodMap B = A₀ + B₀ := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · change A x.1 = A x.1 + 0
      rw [add_zero]
    · change B x.2 = 0 + B x.2
      rw [zero_add]
  rw [he]
  exact hA₀.add hB₀

noncomputable def hatResidualGraphOp {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    C.Ehat s p →L[ℂ] C.Ehat s p :=
  (((C.hatResidualOp hz g).prodMap (-C.hatResidualOp hz g)).comp (C.Ehat s p).subtypeL).codRestrict
    (C.Ehat s p) (fun x => C.hatResidual_mem_Ehat hz g x x.2)

theorem hatResidualGraphOp_compact {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q) :
    IsCompactOperator (C.hatResidualGraphOp hz g) := by
  let F := C.hatResidualOp hz g
  have hF := C.hatResidualOp_compact hz g
  have hprod := compact_prodMap_aux F (-F) hF hF.neg
  exact (hprod.comp_clm (C.Ehat s p).subtypeL).codRestrict
    (fun x => C.hatResidual_mem_Ehat hz g x x.2) (C.isClosed_Ehat hz)

end Chart

end Bost.Lafforgue
