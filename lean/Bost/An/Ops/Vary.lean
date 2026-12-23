module

public import Bost.An.Ops.ChartNode
public import Bost.An.Ops.ChartRun

@[expose] public section

noncomputable section
open Function Filter Topology
namespace Bost.An.Rows.Chart
variable {H : Type} [Group H] (x : Chart H) (t : Fin x.m → ℝ)
  {i : ℤ} {m : ℕ}

def omitMark (i : ℤ) : Chart H :=
  {x with J := x.J.erase (i+x.m)
          sub := mem_choices.mpr ((Finset.erase_subset _ _).trans (mem_choices.mp x.sub))}

omit [Group H] in
theorem mark_omit (i : ℤ) : (x.omitMark i).mark = x.mark.erase i := by
  ext j
  simp only [mark,omitMark,Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨k,⟨hn,hk⟩,he⟩
    exact ⟨by omega,k,hk,he⟩
  rintro ⟨hn,k,hk,he⟩
  exact ⟨k,⟨by omega,hk⟩,he⟩

def vary (i : ℤ) (r : ℝ) (k : Fin x.m) :=
  if pos k = i+x.m then r + time t x.m else t k

omit [Group H] in
theorem vary_time (i : ℤ) (r : ℝ) (j : ℤ) (hj : 0 < j) (hb : j ≤ x.m) :
    time (x.vary t i r) j = if j = i+x.m then r + time t x.m else time t j := by
  let k : Fin x.m := ⟨(j-1).toNat,by omega⟩
  have e : pos k = j := by simp [pos,k]; omega
  rw [← e,time_pos,time_pos,vary]

omit [Group H] in
theorem vary_self (i : ℤ) (hi : i < 0) : x.vary t i (x.v t i) = t := by
  funext k
  unfold vary
  split_ifs with h
  · have hp : 0 < pos k := by unfold pos; omega
    rw [v_recent _ _ hi.le (by omega),← h,time_pos,sub_add_cancel]
  rfl

omit [Group H] in
theorem mark_pos (hi : i ∈ x.mark) : 0 < i+x.m := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  have := (Finset.mem_Ioo.mp (mem_choices.mp x.sub hk)).1
  omega

omit [Group H] in
theorem v_vary (hi : i ∈ x.mark) (r : ℝ) :
    x.v (x.vary t i r) = update (x.v t) i r := by
  have hn := x.old i hi
  have hp := x.mark_pos hi
  have he : time (x.vary t i r) x.m = time t x.m := by
    rw [vary_time _ _ _ _ _ (by omega) le_rfl,ite_eq_right (by omega)]
  funext j
  by_cases h : j = i
  · subst j
    rw [update_self,v_recent _ _ hn.le hp,vary_time _ _ _ _ _ hp (by omega),
      ite_eq_left rfl,he,add_sub_cancel_right]
  rw [update_of_ne h]
  by_cases ha : 0 ≤ j
  · rw [v_tail _ _ ha,v_tail _ _ ha]
  by_cases hb : j+x.m ≤ 0
  · rw [v_past _ _ (by omega) hb,v_past _ _ (by omega) hb]
  rw [v_recent _ _ (by omega) (by omega),v_recent _ t (by omega) (by omega),
    vary_time _ _ _ _ _ (by omega) (by omega),ite_eq_right (by omega),he]

omit [Group H] in
theorem clock_vary (hi : i ∈ x.mark) (r : ℝ) (u : Fin m → ℝ) :
    x.clock (x.vary t i r) u = update (x.clock t u) i r := by
  have hn := x.old i hi
  funext j
  by_cases hj : j = i
  · subst j; rw [clock_old _ _ _ hn.le,v_vary _ _ hi,update_self,update_self]
  simp only [clock,v_vary _ _ hi,update_of_ne hj]

omit [Group H] in
theorem vary_cont (i : ℤ) : Continuous (x.vary t i) := by
  refine continuous_pi fun k => ?_
  by_cases h : pos k = i+x.m <;> simp only [vary,h,ite_true,ite_false] <;> fun_prop

omit [Group H] in
theorem vary_interior (ht : Interior t) (hi : i ∈ x.mark) :
    ∀ᶠ r in 𝓝 (x.v t i), Interior (x.vary t i r) := by
  have hn := x.old i hi
  have hc (k) := continuous_apply k |>.comp (x.vary_cont t i)
  have h₁ : ∀ᶠ r in 𝓝 (x.v t i), ∀ k, 0 < x.vary t i r k :=
    eventually_all.mpr fun k => (isOpen_lt continuous_const (hc k)).eventually_mem
      (by simpa [Function.comp_def,vary_self _ _ i hn] using ht.2.2 k)
  have h₂ : ∀ᶠ r in 𝓝 (x.v t i), StrictMono (x.vary t i r) := by
    change ∀ᶠ r in _, ∀ ⦃j k⦄, j < k → x.vary t i r j < x.vary t i r k
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : j < k
    · filter_upwards [(isOpen_lt (hc j) (hc k)).eventually_mem
        (by simpa [Function.comp_def,vary_self _ _ i hn] using ht.2.1 h)] with r hr
      exact fun _ => hr
    exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [h₁,h₂] with r hr hs
  refine ⟨⟨hs.monotone,fun k => ⟨(hr k).le,?_⟩⟩,hs,hr⟩
  have hp := x.mark_pos hi
  let l : Fin x.m := ⟨x.m-1,by omega⟩
  have he : pos l = x.m := by change ((x.m-1:ℕ):ℤ)+1 = _; omega
  refine (hs.monotone (show k ≤ l by change k.val ≤ x.m-1; omega)).trans ?_
  rw [vary,ite_eq_right (by omega)]
  exact (ht.1.2 l).2

end Bost.An.Rows.Chart
