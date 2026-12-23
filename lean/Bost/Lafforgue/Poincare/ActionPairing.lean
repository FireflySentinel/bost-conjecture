module

public import Bost.Lafforgue.Poincare.Compact

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem pt_isTest_act (g : Q) (ω : TForm V) (hω : ω.IsTest) : (TForm.act g ω).IsTest := by
  intro k
  refine ⟨?_, ?_⟩
  · have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun A : V => ω k (g⁻¹ • A) :=
      (hω k).1.comp (C.contDiff_smul g⁻¹)
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun A : V => fderiv ℝ (fun B : V => g⁻¹ • B) A :=
      (C.contDiff_smul g⁻¹).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
    exact CartanCalc.contDiff_cclm h1 h2
  · refine HasCompactSupport.intro (IsCompact.image (hω k).2 (C.contDiff_smul g).continuous)
      fun A hA => ?_
    have h : g⁻¹ • A ∉ tsupport (ω k) := fun h => hA ⟨g⁻¹ • A, h, smul_inv_smul g A⟩
    simp only [TForm.act, TForm.pullback, image_eq_zero_of_notMem_tsupport h]
    exact pt_zero_comp _

theorem pt_actAmb_ambOf_frmT (g : Q) (ω : TForm V) (hω : ω.IsTest) :
    C.actAmb g (C.ambOf (C.frmT ω)) = C.ambOf (C.frmT (TForm.act g ω)) := by
  have hm : AEStronglyMeasurable (C.frmT ω) C.vol :=
    (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  rw [actAmb]
  refine C.pt_ambOf_congr (C.pt_aesm_actRaw g (C.ambOf (C.frmT ω)).aestronglyMeasurable) ?_
  filter_upwards [C.pt_actRaw_congr g (C.pt_coe_ambOf hm)] with A hA
  rw [hA, actRaw, C.unfrm_frmT]

omit [MeasurableSpace V] [BorelSpace V] in
include C in
theorem pt_act_mul (g h : Q) (ω : TForm V) :
    TForm.act g (TForm.act h ω) = TForm.act (g * h) ω := by
  funext k A
  simp only [TForm.act, TForm.pullback]
  have e : (fun B : V => (g * h)⁻¹ • B) = (fun B : V => h⁻¹ • B) ∘ fun B => g⁻¹ • B := by
    funext B
    simp only [Function.comp_apply, mul_inv_rev, mul_smul]
  rw [e, fderiv_comp A (C.differentiable_act _ _) (C.differentiable_act _ A), mul_inv_rev,
    mul_smul, CartanCalc.cclm_comp]

omit [MeasurableSpace V] [BorelSpace V] in
theorem pt_actRaw_mul (g h : Q) (f : V → Lam V) :
    C.actRaw g (C.actRaw h f) = C.actRaw (g * h) f := by
  simp only [actRaw, C.unfrm_frmT, C.pt_act_mul]

theorem pt_actAmb_mul (g h : Q) (u : C.Amb) :
    C.actAmb g (C.actAmb h u) = C.actAmb (g * h) u := by
  change C.ambOf (C.actRaw g (C.actAmb h u : V → Lam V)) =
    C.ambOf (C.actRaw (g * h) (u : V → Lam V))
  refine C.pt_ambOf_congr (C.pt_aesm_actRaw g (C.actAmb h u).aestronglyMeasurable) ?_
  filter_upwards [C.pt_actRaw_congr g (C.pt_coe_actAmb h u)] with A hA
  rw [hA, C.pt_actRaw_mul]

omit [MeasurableSpace V] [BorelSpace V] [TopologicalSpace Q] in
theorem pt_act_one (ω : TForm V) : TForm.act (1 : Q) ω = ω := by
  funext k A
  simp only [TForm.act, TForm.pullback, inv_one, one_smul, fderiv_fun_id, CartanCalc.cclm_id]

theorem pt_actAmb_one (u : C.Amb) : C.actAmb 1 u = u := by
  rw [actAmb, actRaw, pt_act_one, C.frmT_unfrm, C.pt_ambOf_coe]

theorem pt_pairing_actAmb (g : Q) (u v : C.Amb) :
    C.pairing ((C.actAmb g u : C.Amb) : V → Lam V) (C.actAmb g v) =
      C.pairing (u : V → Lam V) v := by
  simp only [pairing]
  have h1 : ∫ z, Lam.bil V (((C.actAmb g u : C.Amb) : V → Lam V) z)
      (((C.actAmb g v : C.Amb) : V → Lam V) z) ∂C.vol =
      ∫ z, Lam.bil V ((u : V → Lam V) (g⁻¹ • z)) ((v : V → Lam V) (g⁻¹ • z)) ∂C.vol := by
    refine integral_congr_ae ?_
    filter_upwards [C.pt_coe_actAmb g u, C.pt_coe_actAmb g v] with z hu hv
    rw [hu, hv, C.pt_actRaw_eq, C.pt_actRaw_eq, pt_bil_trL _ (C.pt_norm_L g z)]
  rw [h1]
  have hme : MeasurableEmbedding (fun A : V => g⁻¹ • A) := (C.smulMeasEquiv g⁻¹).measurableEmbedding
  exact (C.measurePreserving_smul g⁻¹).integral_comp hme
    (fun y => Lam.bil V ((u : V → Lam V) y) ((v : V → Lam V) y))

end Chart

end Bost.Lafforgue
