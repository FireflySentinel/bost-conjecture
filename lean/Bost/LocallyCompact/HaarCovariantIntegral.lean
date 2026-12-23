module

public import Bost.An.Ops.State
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section
open Function Filter MeasureTheory Topology

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops Gr

variable {H : Type*} [Group H] {M A : Type*} [MeasurableSpace M]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {μ : Measure M}

theorem partial_segment_integral (W : M → A →L[ℝ] A) {f : M → (ℤ → ℝ) → Gr A}
    (hf : ∀ g, GCD 1 (f g)) {v : ℤ → ℝ} {i : ℤ} (hi : i ≤ 0) {I : Finset ℤ}
    {B : ℝ} (hb : v 0 < B) {q : (ℤ → ℝ) → A}
    (hq : ∀ᶠ t in 𝓝 (v i), (∫ g, W g (segInt B (f g) (update v i t) I) ∂μ) = q (update v i t))
    (hm : ∀ᶠ t in 𝓝 (v i), AEStronglyMeasurable (fun g => W g (segInt B (f g) (update v i t) I)) μ)
    (h₀ : Integrable (fun g => W g (segInt B (f g) v I)) μ)
    (hm' : AEStronglyMeasurable (fun g => W g (pd i (fun z => segInt B (f g) z I) v)) μ)
    (hdom : ∃ m : M → ℝ, Integrable m μ ∧
      ∀ᶠ t in 𝓝 (v i), ∀ g, ‖W g (pd i (fun z => segInt B (f g) z I) (update v i t))‖ ≤ m g) :
    Integrable (fun g => W g (pd i (fun z => segInt B (f g) z I) v)) μ ∧
      (∫ g, W g (pd i (fun z => segInt B (f g) z I) v) ∂μ) = pd i q v := by
  obtain ⟨m,hm₀,hm₁⟩ := hdom
  let F := fun t g => W g (segInt B (f g) (update v i t) I)
  let F' := fun t g => W g (pd i (fun z => segInt B (f g) z I) (update v i t))
  have hc : Continuous (fun t => update v i t 0) := by
    by_cases hi' : 0 = i <;> simp [hi'] <;> fun_prop
  have hB : ∀ᶠ t in 𝓝 (v i), update v i t 0 < B :=
    (isOpen_lt hc continuous_const).eventually_mem (by simpa using hb)
  let U := {t : ℝ | (∀ g, ‖F' t g‖ ≤ m g) ∧ update v i t 0 < B}
  have hU : U ∈ 𝓝 (v i) := hm₁.and hB
  have hdiff (g : M) (t : ℝ) (ht : t ∈ U) : HasDerivAt (F · g) (F' t g) t := by
    have hd := segInt_deriv (hf g) (update v i t) ht.2.le I hi
    simp only [update_idem,update_self] at hd
    exact (W g).hasFDerivAt.comp_hasDerivAt t hd
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hU hm
    (by simpa only [F,update_eq_self] using h₀) (by simpa only [F',update_eq_self] using hm')
    (ae_of_all _ fun g t ht => ht.1 g) hm₀ (ae_of_all _ hdiff)
  have hd := (h.2.congr_of_eventuallyEq (hq.mono fun _ he => he.symm)).deriv
  exact ⟨by simpa only [F',update_eq_self] using h.1,by simpa only [F',update_eq_self,pd] using hd.symm⟩

theorem cov_segment_integral (C : Conn H) (x : History H) (g : M → H)
    (W : M → A →L[ℝ] A) {f : M → (ℤ → ℝ) → Gr A} (hf : ∀ t, GCD 1 (f t))
    {v : ℤ → ℝ} (hv : Ordered v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    {B : ℝ} (hb : v 0 < B) {q : (ℤ → ℝ) → Gr A}
    (hint : ∀ z, Ordered z → z 0 < B → ∀ J ⊆ I,
      Integrable (fun t => W t (segInt B (f t) z J)) μ)
    (hrep : ∀ z, Ordered z → z 0 < B → ∀ J ⊆ I,
      (∫ t, W t (segInt B (f t) z J) ∂μ) = q z J)
    (hder : ∀ i ∈ I, AEStronglyMeasurable (fun t => W t (pd i (fun z => segInt B (f t) z (I.erase i)) v)) μ)
    (hdom : ∀ i ∈ I, ∃ m : M → ℝ, Integrable m μ ∧ ∀ᶠ s in 𝓝 (v i), ∀ t,
      ‖W t (pd i (fun z => segInt B (f t) z (I.erase i)) (update v i s))‖ ≤ m t) :
    Integrable (fun t => W t (cov (C.liftForm A (x.extend (g t)) 0) (segInt B (f t)) v I)) μ ∧
      (∫ t, W t (cov (C.liftForm A (x.extend (g t)) 0) (segInt B (f t)) v I) ∂μ) =
        cov (C.liftForm A x.b 0) q v I := by
  have hpd (i : ℤ) (hi : i ∈ I) :
      Integrable (fun t => W t (pd i (fun z => segInt B (f t) z (I.erase i)) v)) μ ∧
        (∫ t, W t (pd i (fun z => segInt B (f t) z (I.erase i)) v) ∂μ) =
          pd i (fun z => q z (I.erase i)) v := by
    have hc : Continuous (fun s => update v i s 0) := by
      by_cases he : 0 = i <;> simp [he] <;> fun_prop
    have hB : ∀ᶠ s in 𝓝 (v i), update v i s 0 < B :=
      (isOpen_lt hc continuous_const).eventually_mem (by simpa using hb)
    have hgood := (hv.perturb i (hI i hi)).and hB
    exact partial_segment_integral W hf (hI i hi) hb
      (hgood.mono fun s hs => hrep _ hs.1 hs.2 _ (Finset.erase_subset _ _))
      (hgood.mono fun s hs => (hint _ hs.1 hs.2 _ (Finset.erase_subset _ _)).aestronglyMeasurable)
      (hint v hv hb _ (Finset.erase_subset _ _)) (hder i hi) (hdom i hi)
  let ε := fun i => ((-1 : ℤ)^(I.filter (· < i)).card : ℤ)
  let a := fun i => C.endpoint x.b v 0 i
  let u := fun i t => W t (pd i (fun z => segInt B (f t) z (I.erase i)) v)
  let b := fun i t => W t (segInt B (f t) v (I.erase i))
  have ha (t : M) (i : ℤ) : C.endpoint (x.extend (g t)) v 0 i = C.endpoint x.b v 0 i := by
    simp only [Conn.endpoint,Conn.theta,hv.coeff]
  have hrow (t : M) : W t (cov (C.liftForm A (x.extend (g t)) 0) (segInt B (f t)) v I) =
      (∑ i ∈ I, (ε i : ℝ) • u i t) + ∑ i ∈ I, (ε i : ℝ) • (a i • b i t) := by
    simp only [cov,Gr.add_apply,d_apply,Conn.liftForm,Conn.form,mapHom_oneForm,
      oneForm_mul_apply,map_add,map_sum,map_zsmul,← Algebra.smul_def,map_smul,ha,a,b,u,ε,
      Int.cast_smul_eq_zsmul]
  have htarget : cov (C.liftForm A x.b 0) q v I =
      (∑ i ∈ I, (ε i : ℝ) • pd i (fun z => q z (I.erase i)) v) +
        ∑ i ∈ I, (ε i : ℝ) • (a i • q v (I.erase i)) := by
    simp only [cov,Gr.add_apply,d_apply,Conn.liftForm,Conn.form,mapHom_oneForm,
      oneForm_mul_apply,← Algebra.smul_def,a,ε,Int.cast_smul_eq_zsmul]
  have hu (i : ℤ) (hi : i ∈ I) : Integrable (fun t => (ε i : ℝ) • u i t) μ :=
    (hpd i hi).1.smul (ε i : ℝ)
  have hc (i : ℤ) (_ : i ∈ I) : Integrable (fun t => (ε i : ℝ) • (a i • b i t)) μ :=
    ((hint v hv hb _ (Finset.erase_subset i I)).smul (a i)).smul (ε i : ℝ)
  simp_rw [hrow]
  refine ⟨(integrable_finsetSum I hu).add (integrable_finsetSum I hc), ?_⟩
  rw [integral_add (integrable_finsetSum I hu) (integrable_finsetSum I hc),
    integral_finsetSum I hu,integral_finsetSum I hc,htarget]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_smul, (hpd i hi).2]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul,integral_smul, hrep v hv hb _ (Finset.erase_subset i I)]

end Bost.LocallyCompact
