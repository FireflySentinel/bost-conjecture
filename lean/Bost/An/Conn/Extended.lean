import Bost.An.Conn.RawContraction

/-! # Components of the curvature with a cut or time as first argument -/
open MeasureTheory Filter
noncomputable section
namespace Bost.An.Cn
open Var
variable {H : Type} [Group H] {b : ℤ → H} {v : Var.Path}
  {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

theorem M_jump (A : Conn H) (v : Var.Path) (b : ℤ → H) (s : ℝ) (i j : ℤ)
    (hi : b i = b (i+1)) : A.M v b s i j = 0 := by
  have he (t : ℝ) : A.a (Function.update v i t) b s j = A.a v b s j :=
    A.irrel _ _ _ _ _ fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
  simp [Conn.M,Conn.pd,he, A.jump _ b s i hi]

def cutSet (hb : Tame b) : Finset ℤ :=
  Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)

omit [Group H] in
theorem cutSet_mem (hb : Tame b) (i : ℤ) (hi : b i ≠ b (i+1)) : i ∈ cutSet hb := by
  simp [cutSet,hi]

namespace Par

def first (p : Par L f) (n : ℕ) (hb : Tame b) (a : Axis) (j : ℤ) : Field :=
  match a with
  | none => rawB L p.R (p.dl n 0) b (cutSet hb) j
  | some i => fun v s => rawM L p.R (p.dl n 0) v b s i j

def extM (p : Par L f) (n : ℕ) (hb : Tame b) (a : Axis) (j : ℤ) (v : Var.Path) (s : ℝ) :=
  n * p.first n hb a j v s + n * p.many n b [a] [some j] v s -
  (n:ℝ)^(9/8:ℝ) * ptCurv p.cF (p.E n (p.lev n)) b a (some j) v s

namespace Adm
theorem extM_some (hn : p.Adm n) (hb : Tame b) (i j : ℤ) (v : Var.Path) (s : ℝ) :
    hn.conn.M v b s i j = p.extM n hb (some i) j v s := by
  rw [hn.M hb,coM,ite_eq_left hb,extM,first,many,cenM_eq p.cF hb (hn.E_smooth _)]
  congr 3
  exact Finset.sum_congr rfl fun k _ => layM_eq _ _ hb (hn.E_smooth k) _ _ _ _ _

theorem extM_none (hn : p.Adm n) (hb : Tame b) (j : ℤ) (v : Var.Path) (s : ℝ) :
    hn.conn.beta v b s j = p.extM n hb none j v s := by
  let T := cutSet hb
  have hT := cutSet_mem hb
  rw [Conn.beta,finsum_eq_sum_of_support_subset _ (s := T)]
  · simp only [hn.M hb,coM,hb,ite_true,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [rawM_sum,Finset.sum_comm,cenM_sum p.cF hb (hn.E_smooth _) v s j T hT]
    have he (k : ℕ) := layM_sum (p.chan k).toSmoothField (p.chan k).K hb (hn.E_smooth k)
      (p.dl n (k+1)) j v s T hT
    simp_rw [he,Finset.sum_neg_distrib]
    unfold extM first many T
    ring
  · exact fun i hi => hT i fun h => hi (M_jump _ _ _ _ _ _ h)

theorem dl0_small (hn : p.Adm n) : p.dl n 0 ≤ 1 := by linarith [hn.dl_le (Nat.zero_le _), f.δs_le]

theorem first_deriv (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ)
    (a c : Axis) (j : ℤ) :
    BoundD a v s (p.first n hb c j) (36*rawD (p.dl n 0)) := by
  cases c with
  | none => exact rawB_deriv L _ (hn.dl_pos _) hn.dl0_small hb hv (cutSet_mem hb) a s j
  | some i => exact rawM_deriv L _ (hn.dl_pos _) hn.dl0_small v b a s i j

end Adm
end Par
end Bost.An.Cn
