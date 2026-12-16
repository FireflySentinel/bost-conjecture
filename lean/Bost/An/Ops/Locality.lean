import Bost.An.Ops.Itinerary

/-! # Locality of the connection on the open simplex of cuts -/

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {b b' : ℤ → H} {v : ℤ → ℝ}

structure OpenCuts (v : ℤ → ℝ) : Prop where
  strict : StrictMono v
  past : ∃ j, v j < v 0 - 1

namespace OpenCuts
variable (h : OpenCuts v)
include h

theorem before {l : ℤ} (hl : 0 ≤ l) : Before v l := by
  constructor
  · intro i _
    exact h.strict (show i-1+l < i+l by omega)
  obtain ⟨j,hj⟩ := h.past
  have hneg := h.strict.lt_iff_lt.mp (show v j < v 0 by linarith)
  refine ⟨j-l,by omega,?_⟩
  simp only [comp_apply,Reidx.shift_apply,sub_add_cancel,zero_add]
  linarith [h.strict.monotone hl]

theorem perturb (i : ℤ) : ∀ᶠ t in 𝓝 (v i), OpenCuts (update v i t) := by
  obtain ⟨j,hj⟩ := h.past
  have hc (k : ℤ) : Continuous (fun t => update v i t k) := by
    by_cases hk : k = i <;> simp [hk] <;> fun_prop
  have hp : ∀ᶠ t in 𝓝 (v i), update v i t j < update v i t 0 - 1 :=
    (isOpen_lt (hc j) ((hc 0).sub continuous_const)).eventually_mem (by simpa using hj)
  filter_upwards [hp,Ioo_mem_nhds (h.strict (by omega : i-1 < i))
    (h.strict (by omega : i < i+1))] with t ht hi
  refine ⟨?_,j,ht⟩
  intro a b hab
  by_cases ha : a = i
  · subst a
    rw [update_self,update_of_ne hab.ne']
    exact hi.2.trans_le (h.strict.monotone (by omega))
  by_cases hb : b = i
  · subst b
    rw [update_self,update_of_ne ha]
    exact (h.strict.monotone (by omega : a ≤ i-1)).trans_lt hi.1
  rw [update_of_ne ha,update_of_ne hb]
  exact h.strict hab

variable (C : Conn H) (hb : Tame b) (hb' : Tame b') {m : ℤ}
    (he : ∀ i ≤ m, b i = b' i)
include hb hb' he

theorem coeff {s : ℝ} (hs : s ∈ Set.Icc (v 0) (v m)) (i : ℤ) :
    C.a v b s i = C.a v b' s i := by
  obtain ⟨j,hj⟩ := h.past
  have hl : v j ≤ s - 7/8 := by linarith [hs.1]
  have hu : s - 1/8 ≤ v m := by linarith [hs.2]
  by_cases hi : v i ∈ Set.Ioo (s - 7/8) (s - 1/8)
  · exact C.loc v v b b' s j m hb hb' h.strict.monotone h.strict.monotone hl hl hu hu
      (fun _ _ _ => rfl) (fun k _ hk => he k hk) i
      (h.strict.lt_iff_lt.mp (hl.trans_lt hi.1)) (h.strict.lt_iff_lt.mp (hi.2.trans_le hu))
  rw [C.window v b s i hb h.strict.monotone hi,C.window v b' s i hb' h.strict.monotone hi]

theorem form {l : ℤ} (hl : 0 ≤ l) (hm : l ≤ m) : C.form b l v = C.form b' l v := by
  have ha := funext (h.coeff C hb hb' he (s := v l)
    ⟨h.strict.monotone hl,h.strict.monotone hm⟩)
  unfold Conn.form
  congr 1
  funext i
  simp only [Conn.endpoint,Conn.theta,ha]

theorem omega {l : ℤ} (hl : 0 ≤ l) (hm : l ≤ m) : C.omega b l v = C.omega b' l v := by
  ext I
  rw [Conn.omega,Conn.omega,d_apply,d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply EventuallyEq.deriv_eq
  filter_upwards [h.perturb i] with t ht
  rw [ht.form C hb hb' he hl hm]

theorem logZ {l r : ℤ} (hl : 0 ≤ l) (hr : l ≤ r) (hm : r ≤ m) :
    C.logZ b l r v = C.logZ b' l r v := by
  unfold Conn.logZ
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (h.strict.monotone hr)]
  intro s hs
  have ha := funext (h.coeff C hb hb' he (s := s)
    ⟨(h.strict.monotone hl).trans hs.1,hs.2.trans (h.strict.monotone hm)⟩)
  simp only [Conn.theta,ha]

theorem y {l r : ℤ} (hl : 0 ≤ l) (hr : l ≤ r) (hm : r ≤ m) :
    C.y b l r v = C.y b' l r v := by
  rw [C.y_eq hb,C.y_eq hb',h.form C hb hb' he (hl.trans hr) hm,
    h.form C hb hb' he hl (hr.trans hm)]
  congr 1
  ext I
  rw [d_apply,d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply EventuallyEq.deriv_eq
  filter_upwards [h.perturb i] with t ht
  rw [ht.logZ C hb hb' he hl hr hm]

end OpenCuts
end Bost.An.Ops
