module

public import Bost.An.Conn.Trace

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Bost.An.Cn.Par
open Var
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {b : ℤ → H} {v : Path} {n : ℕ}

def labels (p : Par L f) (n : ℕ) (b : ℤ → H) (v : Path) (T : Finset H) :=
  ∀ l u o, o ∉ T → J p.cF (p.endE n) b l v u o = 0

def trCol (p : Par L f) (n : ℕ) (b : ℤ → H) (v : Path) (T : Finset H) (s₀ c : ℝ) (i : ℤ)
    (z : (Bool × T) × ℝ) :=
  c * (if s₀-1 ≤ v i then p.slope n b v i z.1.1 z.1.2 z.2 else 0)

namespace Adm
theorem slope_out (hn : p.Adm n) (hb : Tame b) (v : Path) (i : ℤ) (q : Bool) (o : H)
    (u : ℝ) (hu : u ∉ Icc (v i-1) (v i+1)) : p.slope n b v i q o u = 0 := by
  have h : 1/4 < |u-v i| := by
    by_contra! he
    rw [abs_le] at he
    exact hu ⟨by linarith [he.1],by linarith [he.2]⟩
  have hc : Continuous (fun t : ℝ => |t-v i|) := by fun_prop
  have he : p.valJ n b v i q o =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with t ht
    exact hn.valJ_out hb i q o ht
  exact he.deriv_eq.trans (deriv_const _ _)

theorem slope_norm (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) {T : Finset H}
    (ht : p.labels n b v T) (i : ℤ) (u : ℝ) (q : Bool) :
    ∑ o : T, p.slope n b v i q o u ^ 2 ≤ p.pointC := by
  let l := none :: trList i q
  have hl : l.length ≤ 3 := by cases q <;> simp [l,trList]
  have he := hn.point_bound hb hv (u+1/2) l l hl hl
  rw [point_eq,add_sub_cancel_right] at he
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans he)
  change _ = ∑ᶠ o : H, p.slope n b v i q o u * p.slope n b v i q o u
  rw [finsum_eq_sum_of_support_subset _ (s := T)]
  · rw [Finset.sum_coe_sort T (fun o => p.slope n b v i q o u ^ 2)]
    simp only [sq]
  · intro o ho
    by_contra h
    exact ho (mul_eq_zero_of_left (ht l u o h) _)

variable [MeasurableSpace H] [MeasurableSingletonClass H]

theorem trCol_norm (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) {T : Finset H}
    (ht : p.labels n b v T) (s₀ c : ℝ) (i : ℤ) :
    MemLp (p.trCol n b v T s₀ c i) 2 (Sheet.vol (Bool × T)) ∧
    ∫ z, p.trCol n b v T s₀ c i z ^ 2 ∂Sheet.vol (Bool × T) ≤ 4*c^2*p.pointC := by
  have hm (o : Bool × T) : Measurable fun x => p.trCol n b v T s₀ c i (o,x) := by
    unfold trCol
    split
    · exact measurable_const.mul (hn.slope_cont hb v i o.1 o.2).measurable
    · exact measurable_const
  have hs (u : ℝ) (hu : u ∉ Icc (v i-1) (v i+1)) (o : Bool × T) :
      p.trCol n b v T s₀ c i (o,u) = 0 := by
    simp [trCol,hn.slope_out hb v i o.1 o.2 u hu]
  have hh (u : ℝ) : ∑ o : Bool × T, p.trCol n b v T s₀ c i (o,u)^2 ≤ c^2*(p.pointC+p.pointC) := by
    by_cases h : s₀-1 ≤ v i
    · simp only [Fintype.sum_prod_type,Fintype.sum_bool,trCol,ite_eq_left h,mul_pow,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (hn.slope_norm hb hv ht i u true)
        (hn.slope_norm hb hv ht i u false)) (sq_nonneg _)
    · simp only [trCol,ite_eq_right h,mul_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
      exact mul_nonneg (sq_nonneg _) (add_nonneg p.pointC_nonneg p.pointC_nonneg)
  obtain ⟨ha,he⟩ := Sheet.interval hm (by linarith) hs hh
  exact ⟨ha,he.trans (le_of_eq (by ring))⟩

end Adm
end Bost.An.Cn.Par
