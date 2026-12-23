module

public import Bost.Almost.FormTranspose
public import Bost.Almost.DualRegularizer
public import Bost.Lafforgue.Poincare.EquivariantCommonRegularizer

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞)

local notation "B" => C.formBilinear (s := s) (p := p) (q := q)

theorem formTranspose_test_of_integral (T : C.wLp s p →L[ℂ] C.wLp s p) (y : C.wLp (-s) q)
    {u : V → Lam V} (hu : C.IsTestF u)
    (h : ∀ x : C.wLp s p, ∫ v, Lam.bil V (u v) (x.val v) ∂C.vol = B y (T x)) :
    ((C.formTranspose hp1 hpt T y : C.wLp (-s) q) : C.Amb) = C.ambOf u := by
  obtain ⟨ω,hω,he⟩ := hu
  have huM : C.ambOf u ∈ C.wLp (-s) q := by
    rw [he]
    exact C.pt_test_mem ω hω (-s) q
  let z : C.wLp (-s) q := ⟨C.ambOf u,huM⟩
  have hz : (z : C.Amb) = C.ambOf u := rfl
  have hzT : z = C.formTranspose hp1 hpt T y := by
    apply C.formPair_unique hp1 hpt
    intro x
    rw [C.formTranspose_pair,C.formBilinear_apply]
    have huS := ((C.isTestF_iff_contDiff_hasCompactSupport u).1 ⟨ω,hω,he⟩).1.continuous
    have hzv := C.pt_coe_ambOf huS.aestronglyMeasurable
    rw [← hz] at hzv
    rw [integral_congr_ae (hzv.mono fun v hv => congrArg (fun w : Lam V => Lam.bil V w (x.val v)) hv)]
    exact h x
  exact (congrArg Subtype.val hzT).symm.trans hz

theorem formTranspose_cutConv_test {m : V → ℝ} (hm : Continuous m) {R : ℝ}
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    (P : C.wLp s p →L[ℂ] C.wLp s p)
    (hP : ∀ f, ((P f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw m φ (f : C.Amb))
    (hq : q ≠ ∞) (y : C.wLp (-s) q) :
    ∃ ω : TForm V, ω.IsTest ∧ ((C.formTranspose hp1 hpt P y : C.wLp (-s) q) : C.Amb) = C.ambOf (C.frmT ω) := by
  let b : V → Lam V := y.val
  have hb : LocallyIntegrable b C.vol := C.locallyIntegrable_of_memLp_wt Fact.out hq y.2
  let u := C.cutConvDualRaw m φ b
  have hu : C.IsTestF u := (C.isTestF_iff_contDiff_hasCompactSupport u).2
    ⟨C.cutConvDualRaw_smooth_locallyIntegrable hm φ (hb.mono_measure C.volume_le_vol),C.cutConvDualRaw_compactSupport hm0 φ b⟩
  obtain ⟨ω,hω,he⟩ := hu
  refine ⟨ω,hω,(C.formTranspose_test_of_integral hp1 hpt P y ⟨ω,hω,he⟩ (fun x => ?_)).trans (congrArg C.ambOf he)⟩
  rw [C.formBilinear_apply]
  have h := C.cutConv_pairing_dual_locallyIntegrable hm hm0 φ hb (C.locallyIntegrable_of_memLp_wt Fact.out hpt x.2)
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hP x] with v hv
  rw [hv]

theorem formTranspose_cutConvWedge_test {m : V → ℝ} (hm : Continuous m) {R : ℝ}
    (hm0 : ∀ x, R < ‖x‖ → m x = 0) (φ : ContDiffBump (0:V))
    {β : V → V →L[ℝ] ℝ} (hβ : Continuous β)
    (W : C.wLp s p →L[ℂ] C.wLp s p)
    (hW : ∀ f, ((W f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.wedgeRaw β (C.cutConvRaw m φ (f : C.Amb)))
    (hq : q ≠ ∞) (y : C.wLp (-s) q) :
    ∃ ω : TForm V, ω.IsTest ∧ ((C.formTranspose hp1 hpt W y : C.wLp (-s) q) : C.Amb) = C.ambOf (C.frmT ω) := by
  let b : V → Lam V := fun x => Lam.bilTranspose (C.wedgeField β x) (y.val x)
  have hi := C.locallyIntegrable_of_memLp_wt Fact.out hq y.2
  have hT : Continuous fun x : V => Lam.bilTranspose (V := V) (C.wedgeField β x) :=
    (Lam.bilTransposeCLM (V := V)).continuous.comp (C.wedgeField_continuous hβ)
  let : FiniteDimensional ℂ (Lam V) := inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V+1) => Fib V k))
  let : ProperSpace (Lam V) := FiniteDimensional.proper ℂ _
  have hb : LocallyIntegrable b C.vol := locallyIntegrable_apply_field hT hi
  let u := C.cutConvDualRaw m φ b
  have hu : C.IsTestF u := (C.isTestF_iff_contDiff_hasCompactSupport u).2
    ⟨C.cutConvDualRaw_smooth_locallyIntegrable hm φ (hb.mono_measure C.volume_le_vol),C.cutConvDualRaw_compactSupport hm0 φ b⟩
  obtain ⟨ω,hω,he⟩ := hu
  refine ⟨ω,hω,(C.formTranspose_test_of_integral hp1 hpt W y ⟨ω,hω,he⟩ (fun x => ?_)).trans (congrArg C.ambOf he)⟩
  rw [C.formBilinear_apply]
  have h := C.cutConv_pairing_dual_locallyIntegrable hm hm0 φ hb (C.locallyIntegrable_of_memLp_wt Fact.out hpt x.2)
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hW x] with v hv
  change Lam.bil V (Lam.bilTranspose (C.wedgeField β v) (y.val v)) (C.cutConvRaw m φ x.val v) = _
  rw [Lam.bilTranspose_apply,C.wedgeField_apply,← hv]

end Bost.Lafforgue.Chart
