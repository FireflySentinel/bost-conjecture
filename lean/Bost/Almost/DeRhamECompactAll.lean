module

public import Bost.Almost.DeRhamLocalCompactAll
public import Bost.Lafforgue.Poincare.EquivariantConvFiniteInput

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : C.region s p)

theorem localEcutOp_agrees (R U : ℝ) (hU : 0 < U) (hRU : R+1 ≤ U) (f : C.wLp s p) (x : V) (hx : ‖x‖ ≤ R) :
    C.localEcutOp hs U hU f x = C.Eraw (f : C.Amb) x := by
  change ballExtendOp U hU (C.localEop hs U f) x = _
  rw [ballExtendOp_apply,C.localEop_apply,ballCut_eq_one (show ‖x‖ ≤ U-1 by linarith),
    Complex.ofReal_one,one_smul,ballRetract_apply_inside hU x (by linarith)]

theorem EOp_local_compact_region (R : ℝ) :
    IsCompactOperator ((C.restrictWOp R).comp (C.EOp (s := s) hs.2.1)) := by
  let U := max 1 (R+1)
  have hU : 0 < U := zero_lt_one.trans_le (le_max_left _ _)
  let T := (C.boundedWOp hs).comp (C.localEcutOp hs U hU)
  have hc : IsCompactOperator T := (C.localEcutOp_compact hs U hU).clm_comp (C.boundedWOp hs)
  have he : (C.restrictWOp R).comp (C.EOp hs.2.1) = (C.restrictWOp R).comp T := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    apply AEEqFun.ext
    have h₄ : ((T f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.localEcutOp hs U hU f :=
      (by rw [show (T f : C.Amb) = C.ambOf (C.localEcutOp hs U hU f) from C.boundedWOp_amb hs _]; exact C.pt_coe_ambOf (C.localEcutOp hs U hU f).continuous.aestronglyMeasurable)
    filter_upwards [C.restrictWOp_coe R (C.EOp hs.2.1 f), C.EOp_coe hs.2.1 f,
      C.restrictWOp_coe R (T f),h₄] with x h₁ h₂ h₃ h₄
    by_cases hx : ‖x‖ ≤ R
    · exact (h₁.trans (restrictRaw_in _ hx)).trans (h₂.trans ((C.localEcutOp_agrees hs R U hU (le_max_right _ _) f x hx).symm.trans
        (h₄.symm.trans ((restrictRaw_in _ hx).symm.trans h₃.symm))))
    · exact (h₁.trans (restrictRaw_out _ (lt_of_not_ge hx))).trans (h₃.trans (restrictRaw_out _ (lt_of_not_ge hx))).symm
  exact he.symm ▸ hc.clm_comp (C.restrictWOp R)

theorem EOp_local_compact_all (hp₁ : 1 < p) (hp : p ≠ ∞) (R : ℝ) :
    IsCompactOperator ((C.restrictWOp R).comp (C.EOp (s := s) hp)) := by
  let T := C.exists_larger_region hp₁ hp
  let t := T.choose
  have ht := T.choose_spec
  let Rr := C.Eraw_propagation
  let r := Rr.choose
  have hr := Rr.choose_spec
  exact C.crossRestrict_compact_transfer R r (C.EOp (s := s) hp) (C.EOp (s := t) hp) C.Eraw
    (C.EOp_coe hp) (C.EOp_coe hp) (fun _ _ h => C.Eraw_congr_ae h)
    (C.raw_local_restrict hr (fun _ _ hf hg => Eventually.of_forall (congrFun (C.Eraw_add s p Fact.out hf hg))) R)
    (C.EOp_local_compact_region ht R)

theorem EOp_input_compact_all (hp₁ : 1 < p) (hp : p ≠ ∞) (R : ℝ) :
    IsCompactOperator ((C.EOp (s := s) hp).comp (C.restrictWOp R)) := by
  let Rr := C.Eraw_propagation
  let r := Rr.choose
  have hr := Rr.choose_spec
  exact C.restrictInput_factor hr (fun _ _ h => C.Eraw_congr_ae h) (C.EOp (s := s) hp)
    (C.EOp_coe hp) R (C.EOp_local_compact_all hp₁ hp _)

end Bost.Lafforgue.Chart
