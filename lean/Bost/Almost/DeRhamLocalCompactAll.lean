module

public import Bost.Almost.DeRhamCrossRestriction
public import Bost.Almost.DeRhamCorrectedDifferential

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem raw_local_restrict {raw : (V → Lam V) → V → Lam V} {r : ℝ}
    (hprop : ∀ f y, (∀ z, C.dist y z ≤ r → f z = 0) → raw f y = 0)
    (hadd : ∀ f g : V → Lam V, MemLp (fun x => wt s x • f x) p C.vol →
      MemLp (fun x => wt s x • g x) p C.vol → raw (f+g) =ᵐ[C.vol] raw f+raw g)
    (R : ℝ) (f : C.wLp s p) :
    ∀ᵐ y ∂C.vol, ‖y‖ ≤ R → raw (f : C.Amb) y = raw (restrictRaw (R+|r|) (f : C.Amb)) y := by
  let g := restrictRaw (R+|r|) (f : C.Amb)
  let h := ((f : C.Amb) : V → Lam V)-g
  have hg := C.restrictRaw_mem (R+|r|) f.2
  have hh : MemLp (fun x => wt s x • h x) p C.vol := by
    convert f.2.sub hg using 1
    funext x
    exact smul_sub _ _ _
  have he : h+g = ((f : C.Amb) : V → Lam V) := sub_add_cancel _ _
  have ha := hadd h g hh hg
  rw [he] at ha
  filter_upwards [ha] with y hy hyR
  have hz : raw h y = 0 := by
    apply hprop
    intro z hz
    have hd := C.dist_triangle 0 y z
    rw [C.dist_zero_left,C.dist_zero_left] at hd
    have hzr : ‖z‖ ≤ R+|r| := by linarith [le_abs_self r]
    change (f : C.Amb) z - restrictRaw (R+|r|) (f : C.Amb) z = 0
    rw [restrictRaw_in _ hzr,sub_self]
  rw [hy,Pi.add_apply,hz,zero_add]

omit [MeasurableSpace V] [BorelSpace V] in
theorem raw_input_supported {raw : (V → Lam V) → V → Lam V} {r : ℝ}
    (hprop : ∀ f y, (∀ z, C.dist y z ≤ r → f z = 0) → raw f y = 0)
    (R : ℝ) (f : V → Lam V) :
    restrictRaw (R+|r|) (raw (restrictRaw R f)) = raw (restrictRaw R f) := by
  funext y
  by_cases h : ‖y‖ ≤ R+|r|
  · exact restrictRaw_in _ h
  · rw [restrictRaw_out _ (lt_of_not_ge h)]
    symm
    apply hprop
    intro z hz
    apply restrictRaw_out
    have hd := C.dist_triangle 0 z y
    rw [C.dist_zero_left,C.dist_zero_left,C.dist_comm z y] at hd
    linarith [le_abs_self r]

theorem restrictRaw_congr_ae (R : ℝ) {f g : V → Lam V} (h : f =ᵐ[C.vol] g) :
    restrictRaw R f =ᵐ[C.vol] restrictRaw R g := by
  filter_upwards [h] with x hx
  by_cases hR : ‖x‖ ≤ R
  · rw [restrictRaw_in _ hR,restrictRaw_in _ hR,hx]
  · rw [restrictRaw_out _ (lt_of_not_ge hR),restrictRaw_out _ (lt_of_not_ge hR)]

theorem restrictInput_eq {raw : (V → Lam V) → V → Lam V} {r : ℝ}
    (hprop : ∀ f y, (∀ z, C.dist y z ≤ r → f z = 0) → raw f y = 0)
    (hcongr : ∀ f g, f =ᵐ[C.vol] g → raw f = raw g)
    (T : C.wLp s p →L[ℂ] C.wLp s p)
    (hT : ∀ f, ((T f : C.Amb) : V → Lam V) =ᵐ[C.vol] raw (f : C.Amb)) (R : ℝ) (f : C.wLp s p) :
    T (C.restrictWOp R f) = C.restrictWOp (R+|r|) (T (C.restrictWOp R f)) := by
  let u := C.restrictWOp R f
  have hu : ((T u : C.Amb) : V → Lam V) =ᵐ[C.vol] raw (restrictRaw R (f : C.Amb)) :=
    (hT u).trans (Eventually.of_forall (congrFun (hcongr _ _ (C.restrictWOp_coe R f))))
  have h := C.raw_input_supported hprop R (f : C.Amb)
  have hco := C.restrictRaw_congr_ae (R+|r|) hu
  apply Subtype.ext
  apply AEEqFun.ext
  exact hu.trans ((C.restrictWOp_coe (R+|r|) (T u)).trans (hco.trans (Eventually.of_forall (congrFun h)))).symm

theorem restrictInput_factor_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T A B : X →L[ℂ] X) (h : ∀ x, T (A x) = B (T (A x)))
    (hc : IsCompactOperator (B.comp T)) : IsCompactOperator (T.comp A) := by
  have he : T.comp A = (B.comp T).comp A := ContinuousLinearMap.ext h
  exact he.symm ▸ hc.comp_clm A

theorem restrictInput_factor {raw : (V → Lam V) → V → Lam V} {r : ℝ}
    (hprop : ∀ f y, (∀ z, C.dist y z ≤ r → f z = 0) → raw f y = 0)
    (hcongr : ∀ f g, f =ᵐ[C.vol] g → raw f = raw g)
    (T : C.wLp s p →L[ℂ] C.wLp s p)
    (hT : ∀ f, ((T f : C.Amb) : V → Lam V) =ᵐ[C.vol] raw (f : C.Amb)) (R : ℝ)
    (hc : IsCompactOperator ((C.restrictWOp (R+|r|)).comp T)) :
    IsCompactOperator (T.comp (C.restrictWOp R)) :=
  restrictInput_factor_aux T (C.restrictWOp R) (C.restrictWOp (R+|r|)) (C.restrictInput_eq hprop hcongr T hT R) hc

theorem KOp_local_compact_all (hp₁ : 1 < p) (hp : p ≠ ∞) (R : ℝ) :
    IsCompactOperator ((C.restrictWOp R).comp (C.KOp (s := s) hp)) := by
  let T := C.exists_larger_region hp₁ hp
  let t := T.choose
  have ht := T.choose_spec
  let Rr := C.Kraw_propagation
  let r := Rr.choose
  have hr := Rr.choose_spec
  exact C.crossRestrict_compact_transfer R r (C.KOp (s := s) hp) (C.KOp (s := t) hp) C.Kraw
    (C.KOp_coe hp) (C.KOp_coe hp) (fun _ _ h => C.Kraw_congr_ae h)
    (C.raw_local_restrict hr (fun _ _ hf hg => C.Kraw_add s p Fact.out hf hg) R)
    (C.KOp_local_compact ht R)

theorem KOp_input_compact_all (hp₁ : 1 < p) (hp : p ≠ ∞) (R : ℝ) :
    IsCompactOperator ((C.KOp (s := s) hp).comp (C.restrictWOp R)) := by
  let Rr := C.Kraw_propagation
  let r := Rr.choose
  have hr := Rr.choose_spec
  exact C.restrictInput_factor hr (fun _ _ h => C.Kraw_congr_ae h) (C.KOp (s := s) hp)
    (C.KOp_coe hp) R (C.KOp_local_compact_all hp₁ hp _)

end Bost.Lafforgue.Chart
