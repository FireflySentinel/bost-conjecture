import Bost.An.Ops.History
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Termwise covariant differentiation in one row -/

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable [CompleteSpace A]

def Normal (w : H → A) (F : H → (ℤ → ℝ) → Gr A) (v : ℤ → ℝ)
    (i : ℤ) (I : Finset ℤ) : Prop :=
  ∃ M : H → ℝ, Summable M ∧ ∀ᶠ t in 𝓝 (v i), ∀ g,
    ‖w g * pd i (fun x => F g x I) (update v i t)‖ ≤ M g

omit [Group H] in
theorem pd_series {w : H → A} {f : H → (ℤ → ℝ) → Gr A}
    (hf : ∀ g, GCD 1 (f g)) {v : ℤ → ℝ} {i : ℤ} (hi : i ≤ 0) {I : Finset ℤ}
    {B : ℝ} (hb : v 0 < B) {r : (ℤ → ℝ) → A}
    (hs : ∀ᶠ t in 𝓝 (v i), HasSum (fun g => w g * segInt B (f g) (update v i t) I)
      (r (update v i t)))
    (hn : Normal w (fun g => segInt B (f g)) v i I) :
    HasSum (fun g => w g * pd i (fun x => segInt B (f g) x I) v) (pd i r v) := by
  obtain ⟨M,hM,hm⟩ := hn
  let G := fun g t => w g * segInt B (f g) (update v i t) I
  let G' := fun g t => w g * pd i (fun x => segInt B (f g) x I) (update v i t)
  have hc : Continuous (fun t => update v i t 0) := by
    by_cases hi' : 0 = i <;> simp [hi'] <;> fun_prop
  have hB : ∀ᶠ t in 𝓝 (v i), update v i t 0 < B :=
    (isOpen_lt hc continuous_const).eventually_mem (by simpa using hb)
  obtain ⟨a,b,hy,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hm.and hB)
  have hd (g : H) (y : ℝ) (h : y ∈ Set.Ioo a b) : HasDerivAt (G g) (G' g y) y := by
    have hd := (segInt_deriv (hf g) (update v i y) (hsub h).2.le I hi).const_mul (w g)
    simpa [G,G'] using hd
  have he := hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo hd
    (fun g y hy => (hsub hy).1 g) hy hs.self_of_nhds.summable hy
  have he' : HasDerivAt (fun t => r (update v i t)) (∑' g, G' g (v i)) (v i) :=
    he.congr_of_eventuallyEq (hs.mono fun _ h => h.tsum_eq.symm)
  have hsu : Summable (fun g => G' g (v i)) := .of_norm_bounded hM hm.self_of_nhds
  unfold pd
  rw [he'.deriv]
  simpa only [G',update_eq_self,pd] using hsu.hasSum

set_option maxHeartbeats 600000 in
theorem cov_series (C : Conn H) (x : History H) {w : H → A}
    {f : H → (ℤ → ℝ) → Gr A} (hf : ∀ g, GCD 1 (f g)) {v : ℤ → ℝ}
    (hv : Ordered v) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    {B : ℝ} (hb : v 0 < B) {r : (ℤ → ℝ) → Gr A}
    (hs : ∀ z, Ordered z → z 0 < B → ∀ J ⊆ I,
      HasSum (fun g => w g * segInt B (f g) z J) (r z J))
    (hn : ∀ i ∈ I, Normal w (fun g => segInt B (f g)) v i (I.erase i)) :
    HasSum (fun g => w g * cov (C.liftForm A (x.extend g) 0) (segInt B (f g)) v I)
      (cov (C.liftForm A x.b 0) r v I) := by
  have hp (i : ℤ) (hi : i ∈ I) :
      HasSum (fun g => w g * pd i (fun z => segInt B (f g) z (I.erase i)) v)
        (pd i (fun z => r z (I.erase i)) v) := by
    apply pd_series hf (hI i hi) hb _ (hn i hi)
    have hc : Continuous (fun t => update v i t 0) := by
      by_cases hi' : 0 = i <;> simp [hi'] <;> fun_prop
    have hB : ∀ᶠ t in 𝓝 (v i), update v i t 0 < B :=
      (isOpen_lt hc continuous_const).eventually_mem (by simpa using hb)
    filter_upwards [hv.perturb i (hI i hi),hB] with t ht ht'
    exact hs _ ht ht' _ (Finset.erase_subset _ _)
  simp only [cov,Gr.add_apply,d_apply,Conn.liftForm,hv.form]
  simp only [Conn.form,mapHom_oneForm,
    oneForm_mul_apply,mul_add,Finset.mul_sum,mul_smul_comm]
  apply HasSum.add
  · exact hasSum_sum fun i hi => (hp i hi).const_smul _
  · apply hasSum_sum
    intro i hi
    have he := (hs v hv hb _ (Finset.erase_subset i I)).mul_left
      (algebraMap ℝ A (C.endpoint x.b v 0 i))
    simp_rw [← mul_assoc,show ∀ g, algebraMap ℝ A (C.endpoint x.b v 0 i) * w g = w g * algebraMap ℝ A (C.endpoint x.b v 0 i) from fun g => Algebra.commutes _ _] at he
    simp_rw [← mul_assoc]
    exact he.const_smul _
end Bost.An.Ops
