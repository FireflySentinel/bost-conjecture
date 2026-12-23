module

public import Bost.LocallyCompact.CosetReducedCutLabels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace Bost.LocallyCompact.Timeline

def cylinderPrimitive (φ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in -s..0, φ t

@[simp] theorem cylinderPrimitive_zero (φ : ℝ → ℝ) : cylinderPrimitive φ 0 = 0 := by
  simp [cylinderPrimitive]

theorem hasDerivAt_cylinderPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) (s : ℝ) :
    HasDerivAt (cylinderPrimitive φ) (φ (-s)) s := by
  have h := intervalIntegral.integral_hasDerivAt_left (hφ.intervalIntegrable (-s) 0)
    hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  unfold cylinderPrimitive
  simpa only [Function.comp_def,neg_mul_neg,one_mul,mul_one] using h.comp s (hasDerivAt_id' s).neg

theorem deriv_cylinderPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) :
    deriv (cylinderPrimitive φ) = fun s => φ (-s) :=
  funext fun s => (hasDerivAt_cylinderPrimitive hφ s).deriv

theorem contDiff_cylinderPrimitive {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (cylinderPrimitive φ) :=
  contDiff_infty_iff_deriv.mpr ⟨fun s => (hasDerivAt_cylinderPrimitive hφ.continuous s).differentiableAt,
    by rw [deriv_cylinderPrimitive hφ.continuous]; exact hφ.comp contDiff_id.neg⟩

theorem support_deriv_cylinderPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0) :
    Function.support (deriv (cylinderPrimitive φ)) ⊆ Ioo 0 1 := by
  rw [deriv_cylinderPrimitive hφ]
  intro s h
  have h' := hs (show -s ∈ Function.support φ from h)
  exact ⟨by linarith [h'.2],by linarith [h'.1]⟩

theorem cylinderPrimitive_of_old {φ : ℝ → ℝ} (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0)
    {s : ℝ} (h : 1 ≤ s) : cylinderPrimitive φ s = ∫ t, φ t :=
  intervalIntegral.integral_eq_integral_of_support_subset fun t ht =>
    ⟨lt_of_le_of_lt (by linarith) (hs ht).1,(hs ht).2.le⟩

private theorem setIntegral_ge_zero {φ : ℝ → ℝ} (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0) :
    ∫ t in Ici (0:ℝ), φ t = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ ht => Function.notMem_support.mp fun h =>
    (not_lt_of_ge ht) (hs h).2

theorem cylinderPrimitive_eq_setIntegral {φ : ℝ → ℝ} (hi : Integrable φ)
    (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0) (u : ℝ) :
    cylinderPrimitive φ (-u) = ∫ t in Ici u, φ t := by
  rw [cylinderPrimitive,neg_neg,
    ← intervalIntegral.integral_Ici_sub_Ici' (a := u) (b := 0) hi.integrableOn hi.integrableOn,
    setIntegral_ge_zero hs,sub_zero]

variable {X : Type*} [DecidableEq X]

def labelTest (a x : X) : ℝ := if x = a then 1 else 0

omit [DecidableEq X] in
theorem sample_eq_initial (x : X) (cs : List (ℝ × X)) (s : ℝ)
    (hs : ∀ c ∈ cs, s < c.1) : (⟨x,cs⟩ : Timeline X).sample s = x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simpa only [sample,List.foldl_cons,ite_eq_right (hs c List.mem_cons_self).not_ge] using
      ih x (fun c hc => hs c (List.mem_cons_of_mem _ hc))

omit [DecidableEq X] in
theorem sample_eq_cut (x : X) (cs : List (ℝ × X)) (s : ℝ) (n : ℕ) (hn : n < cs.length)
    (hleft : cs[n].1 ≤ s) (hright : ∀ j (hj : j < cs.length), n < j → s < cs[j].1) :
    (⟨x,cs⟩ : Timeline X).sample s = cs[n].2 := by
  induction cs generalizing x n with
  | nil => simp at hn
  | cons c cs ih =>
    cases n with
    | zero =>
      simp only [List.getElem_cons_zero] at hleft ⊢
      have h : ∀ d ∈ cs, s < d.1 := by
        intro d hd
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
        exact hright (j+1) (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj) (by omega)
      simpa only [sample,List.foldl_cons,ite_eq_left hleft] using sample_eq_initial c.2 cs s h
    | succ n =>
      have hn' : n < cs.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn
      simp only [sample,List.foldl_cons,List.getElem_cons_succ]
      exact ih (if c.1 ≤ s then c.2 else x) n hn' hleft
        (fun j hj hij => hright (j+1) (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj) (by omega))

theorem labelTest_sample (a x : X) (cs : List (ℝ × X)) (s : ℝ)
    (hcs : cs.Pairwise fun c d => c.1 ≤ d.1) :
    labelTest a ((⟨x,cs⟩ : Timeline X).sample s) = labelTest a x +
      ((cutLabels x cs).map (fun c => if c.1 ≤ s then labelTest a c.2.2-labelTest a c.2.1 else 0)).sum := by
  induction cs generalizing x with
  | nil => simp [sample,cutLabels]
  | cons c cs ih =>
    rcases c with ⟨t,y⟩
    obtain ⟨ht,htail⟩ := List.pairwise_cons.mp hcs
    by_cases hs : t ≤ s
    · simp only [sample,List.foldl_cons,ite_eq_left hs,cutLabels,List.map_cons,List.sum_cons]
      change labelTest a ((⟨y,cs⟩ : Timeline X).sample s) = _
      rw [ih y htail]
      abel
    · have htail' : ∀ c ∈ cs, s < c.1 := fun c hc => (lt_of_not_ge hs).trans_le (ht c hc)
      have hz : ((cutLabels y cs).map
        (fun c => if c.1 ≤ s then labelTest a c.2.2-labelTest a c.2.1 else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro b hb
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
        have hm : (c.1,c.2.2) ∈ cs := by
          rw [← cutLabels_forgetBefore y cs]
          exact List.mem_map.mpr ⟨c,hc,rfl⟩
        exact ite_eq_right (htail' _ hm).not_ge
      rw [sample_eq_initial x _ _ (fun c hc => by
        rcases List.mem_cons.mp hc with rfl|hc
        · exact lt_of_not_ge hs
        · exact htail' c hc)]
      simp only [cutLabels,List.map_cons,List.sum_cons,ite_eq_right hs,hz,add_zero]

private theorem cutTest_indicator (φ : ℝ → ℝ) (a : X) (c : ℝ × X × X) :
    (fun s => φ s * (if c.1 ≤ s then labelTest a c.2.2-labelTest a c.2.1 else 0)) =
      (Ici c.1).indicator (fun s => φ s * (labelTest a c.2.2-labelTest a c.2.1)) := by
  funext s
  by_cases h : c.1 ≤ s <;> simp [Set.indicator,h]

private theorem integrable_cutTest_term {φ : ℝ → ℝ} (hi : Integrable φ) (a : X) (c : ℝ × X × X) :
    Integrable (fun s => φ s * (if c.1 ≤ s then labelTest a c.2.2-labelTest a c.2.1 else 0)) := by
  rw [cutTest_indicator]
  exact (hi.mul_const _).indicator measurableSet_Ici

private theorem integrable_cutTest {φ : ℝ → ℝ} (hi : Integrable φ) (a : X) (l : List (ℝ × X × X)) :
    Integrable (fun s => φ s * (l.map (fun c => if c.1 ≤ s then labelTest a c.2.2-labelTest a c.2.1 else 0)).sum) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simpa only [List.map_cons,List.sum_cons,mul_add,Pi.add_apply] using (integrable_cutTest_term hi a c).fun_add ih

private theorem integral_cutTest {φ : ℝ → ℝ} (hi : Integrable φ) (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0)
    (a : X) (l : List (ℝ × X × X)) :
    (∫ s, φ s * (l.map (fun c => if c.1 ≤ s then labelTest a c.2.2-labelTest a c.2.1 else 0)).sum) =
      (l.map (fun c => cylinderPrimitive φ (-c.1)*(labelTest a c.2.2-labelTest a c.2.1))).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [integral_add (integrable_cutTest_term hi a c) (integrable_cutTest hi a l),cutTest_indicator,
      integral_indicator measurableSet_Ici,integral_mul_const,← cylinderPrimitive_eq_setIntegral hi hs,ih]

theorem pathCylinder_eq_cutLabels {φ : ℝ → ℝ} (hi : Integrable φ)
    (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0) (a : X) (p : Timeline X)
    (hp : p.cuts.Pairwise fun c d => c.1 ≤ d.1) :
    pathCylinder φ a p = (∫ t, φ t)*labelTest a p.initial +
      ((cutLabels p.initial p.cuts).map (fun c => cylinderPrimitive φ (-c.1) *
        (labelTest a c.2.2-labelTest a c.2.1))).sum := by
  change (∫ s, φ s*labelTest a (p.sample s)) = _
  have he (s : ℝ) := labelTest_sample a p.initial p.cuts s hp
  simp_rw [he,mul_add]
  rw [integral_add (hi.mul_const _) (integrable_cutTest hi a _),integral_mul_const,integral_cutTest hi hs]

end Bost.LocallyCompact.Timeline
