module

public import Bost.Almost.DeRhamLocalChain
public import Bost.Lafforgue.Poincare.EquivariantJLocal
public import Bost.Lafforgue.Poincare.EquivariantNearCutoff

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem restrictRaw_crossWeight_bound (s t R : ℝ) (f : V → Lam V) (x : V) :
    ‖wt t x • restrictRaw R f x‖ ≤ Real.exp (|s-t| * max 0 R)*‖wt s x • f x‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [restrictRaw_in _ hx,norm_smul,norm_smul,wt,wt,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h := (mul_le_mul_of_nonneg_right (le_abs_self (s-t)) (norm_nonneg x)).trans
      (mul_le_mul_of_nonneg_left (hx.trans (le_max_right 0 R)) (abs_nonneg (s-t)))
    linarith
  · rw [restrictRaw_out _ (lt_of_not_ge hx),smul_zero,norm_zero]
    positivity

theorem restrictRaw_crossWeight_mem {s t : ℝ} {p : ℝ≥0∞} (R : ℝ) {f : V → Lam V}
    (hf : MemLp (fun x => wt s x • f x) p C.vol) :
    MemLp (fun x => wt t x • restrictRaw R f x) p C.vol := by
  have hm : AEStronglyMeasurable (restrictRaw R f) C.vol :=
    (C.aesm_of_memLp_wt hf).indicator (measurableSet_closedBall (x := (0:V)) (ε := R))
  exact hf.of_le_mul ((pt_continuous_wt t).aestronglyMeasurable.smul hm)
    (Eventually.of_forall (restrictRaw_crossWeight_bound s t R f))

variable {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem restrictWLin_cross_mem (R : ℝ) (f : C.wLp s p) :
    (C.restrictWLin R f).val ∈ C.wLp t p := by
  apply (C.pt_mem_wLp_iff _).mpr
  exact (C.restrictRaw_crossWeight_mem (t := t) R f.2).ae_eq
    ((C.restrictWLin_coe R f).symm.mono (fun x hx => congrArg (fun u : Lam V => wt t x • u) hx))

def submoduleRetarget {X : Type*} [AddCommGroup X] [Module ℂ X]
    (D E : Submodule ℂ X) (T : D →ₗ[ℂ] D) (h : ∀ f, (T f).val ∈ E) : D →ₗ[ℂ] E :=
  (D.subtype.comp T).codRestrict E h

theorem submoduleRetarget_val {X : Type*} [AddCommGroup X] [Module ℂ X]
    (D E : Submodule ℂ X) (T : D →ₗ[ℂ] D) (h : ∀ f, (T f).val ∈ E) (f : D) :
    (submoduleRetarget D E T h f).val = (T f).val := rfl

def crossRestrictLin (R : ℝ) : C.wLp s p →ₗ[ℂ] C.wLp t p :=
  submoduleRetarget (C.wLp s p) (C.wLp t p) (C.restrictWLin R) (C.restrictWLin_cross_mem R)

theorem crossRestrictLin_val (R : ℝ) (f : C.wLp s p) :
    (C.crossRestrictLin (t := t) R f).val = (C.restrictWLin R f).val :=
  submoduleRetarget_val (C.wLp s p) (C.wLp t p) (C.restrictWLin R) (C.restrictWLin_cross_mem R) f

theorem crossRestrictLin_coe (R : ℝ) (f : C.wLp s p) :
    ((C.crossRestrictLin (t := t) R f : C.Amb) : V → Lam V) =ᵐ[C.vol] restrictRaw R (f : C.Amb) :=
  by rw [C.crossRestrictLin_val]; exact C.restrictWLin_coe R f

def crossRestrict (R : ℝ) : C.wLp s p →L[ℂ] C.wLp t p :=
  (C.crossRestrictLin R).mkContinuous (Real.exp (|s-t| * max 0 R)) (fun f =>
    C.th_norm_le_of_ae f (C.crossRestrictLin R f) (Real.exp_pos _).le
      ((C.crossRestrictLin_coe R f).mono fun x hx => by rw [hx]; exact restrictRaw_crossWeight_bound s t R (f : C.Amb) x))

theorem crossRestrict_coe (R : ℝ) (f : C.wLp s p) :
    ((C.crossRestrict (t := t) R f : C.Amb) : V → Lam V) =ᵐ[C.vol] restrictRaw R (f : C.Amb) :=
  C.crossRestrictLin_coe R f

theorem restrictRaw_restrictRaw_ae (R : ℝ) {f g : V → Lam V}
    (h : g =ᵐ[C.vol] restrictRaw R f) : restrictRaw R g =ᵐ[C.vol] restrictRaw R f := by
  filter_upwards [h] with x hx
  by_cases hR : ‖x‖ ≤ R
  · rw [restrictRaw_in _ hR,hx]
  · rw [restrictRaw_out _ (lt_of_not_ge hR),restrictRaw_out _ (lt_of_not_ge hR)]

theorem crossRestrict_restrict (R : ℝ) (f : C.wLp s p) :
    C.crossRestrict (t := t) R (C.restrictWOp R f) = C.crossRestrict R f := by
  apply Subtype.ext
  apply AEEqFun.ext
  exact (C.crossRestrict_coe (t := t) R (C.restrictWOp R f)).trans
    ((C.restrictRaw_restrictRaw_ae R (C.restrictWOp_coe R f)).trans (C.crossRestrict_coe (t := t) R f).symm)

theorem compact_factor_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] X) (U : Y →L[ℂ] Y)
    (A : X →L[ℂ] Y) (B : Y →L[ℂ] X) (hU : IsCompactOperator U)
    (he : T = B.comp (U.comp A)) : IsCompactOperator T := he.symm ▸ ((hU.comp_clm A).clm_comp B)

theorem crossRestrict_compact_transfer (R r : ℝ)
    (T : C.wLp s p →L[ℂ] C.wLp s p) (U : C.wLp t p →L[ℂ] C.wLp t p)
    (raw : (V → Lam V) → V → Lam V)
    (hT : ∀ f, ((T f : C.Amb) : V → Lam V) =ᵐ[C.vol] raw (f : C.Amb))
    (hU : ∀ f, ((U f : C.Amb) : V → Lam V) =ᵐ[C.vol] raw (f : C.Amb))
    (hcongr : ∀ f g, f =ᵐ[C.vol] g → raw f = raw g)
    (hlocal : ∀ f : C.wLp s p, ∀ᵐ y ∂C.vol, ‖y‖ ≤ R → raw (f : C.Amb) y = raw (restrictRaw (R+|r|) (f : C.Amb)) y)
    (hc : IsCompactOperator ((C.restrictWOp R).comp U)) :
    IsCompactOperator ((C.restrictWOp R).comp T) := by
  let A := C.crossRestrict (s := s) (t := t) (p := p) (R+|r|)
  let B := C.crossRestrict (s := t) (t := s) (p := p) R
  have he : (C.restrictWOp R).comp T = B.comp (((C.restrictWOp R).comp U).comp A) := by
    apply ContinuousLinearMap.ext
    intro f
    change C.restrictWOp R (T f) = B (C.restrictWOp R (U (A f)))
    rw [C.crossRestrict_restrict]
    apply Subtype.ext
    apply AEEqFun.ext
    have h := hU (A f)
    have hU' : ((U (A f) : C.Amb) : V → Lam V) =ᵐ[C.vol] raw (restrictRaw (R+|r|) (f : C.Amb)) :=
      h.trans (Eventually.of_forall (congrFun (hcongr _ _ (C.crossRestrict_coe (t := t) (R+|r|) f))))
    have hLeft := C.restrictWOp_coe R (T f)
    have hRight := C.crossRestrict_coe (t := s) R (U (A f))
    filter_upwards [hLeft,hRight,hT f,hU',hlocal f] with y h₁ h₂ ht hu hl
    by_cases hy : ‖y‖ ≤ R
    · exact (h₁.trans (restrictRaw_in _ hy)).trans (ht.trans ((hl hy).trans (hu.symm.trans ((restrictRaw_in _ hy).symm.trans h₂.symm))))
    · exact (h₁.trans (restrictRaw_out _ (lt_of_not_ge hy))).trans (h₂.trans (restrictRaw_out _ (lt_of_not_ge hy))).symm
  exact compact_factor_aux _ _ A B hc he

end Bost.Lafforgue.Chart
