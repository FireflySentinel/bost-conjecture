import Bost.An.Conn.ScaleRep
import Bost.An.Conn.Bounded

/-! # Point evaluation at the terminal scale by integration of the next derivative -/
open MeasureTheory Filter Set Topology
noncomputable section
namespace Bost.An.Cn.Par
open Var
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {b : ℤ → H} {v : Path} {n : ℕ} {s₀ s u : ℝ}

def endE (p : Par L f) (n : ℕ) := p.E n (p.lev n)

def trList (i : ℤ) (q : Bool) : List Axis := if q then [none,some i] else [some i]

def valJ (p : Par L f) (n : ℕ) (b : ℤ → H) (v : Path) (i : ℤ) (q : Bool) (o : H) (u : ℝ) :=
  J p.cF (p.endE n) b (trList i q) v u o

def slope (p : Par L f) (n : ℕ) (b : ℤ → H) (v : Path) (i : ℤ) (q : Bool) (o : H) (u : ℝ) :=
  J p.cF (p.endE n) b (none :: trList i q) v u o

namespace Adm

theorem score_zero (p : Par L f) (n : ℕ) (b : ℤ → H) (v : Path) (i : ℤ) (o : H) (u : ℝ)
    (h : score L (rad p.R f.J f.J) (avg (p.endE n) v b u) o ≤ 1/2) :
    dY p.cF (p.endE n) v b i u o = 0 := by
  let P := avg (p.endE n) v b u
  have hc := ((Sm_score (L := L) (r := rad p.R f.J f.J) o).line P (jmp b i)).continuous
  have hh : (fun t : ℝ => p.cf.Y (P + t • jmp b i) o) =ᶠ[𝓝 0] fun _ => 0 := by
    have h₀ : score L (rad p.R f.J f.J) (P + (0:ℝ) • jmp b i) o < 0.58 := by
      simp only [zero_smul,add_zero,P]; linarith
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with t ht
    exact Classical.byContradiction fun he => (not_lt.mpr (le_of_lt ht)) (p.cf.supp _ o he)
  change deriv (p.endE n) (u - v i) * deriv (fun t : ℝ => p.cf.Y (P + t • jmp b i) o) 0 = 0
  rw [hh.deriv_eq,deriv_const,mul_zero]

theorem valJ_out (hn : p.Adm n) (hb : Tame b) (i : ℤ) (q : Bool) (o : H)
    (h : 1/4 < |u-v i|) : p.valJ n b v i q o u = 0 := by
  have he : (fun t => dY p.cF (p.endE n) v b i t o) =ᶠ[𝓝 u] fun _ => 0 := by
    have hc : Continuous (fun t : ℝ => |t-v i|) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with t ht
    have hl : 2*p.dl n (p.lev n) < |t-v i| := by
      change (1:ℝ)/4 < |t-v i| at ht
      linarith [hn.dl_le (le_refl (p.lev n)),f.δs_le]
    simp [endE,dY,hn.E_deriv_out _ hl]
  cases q
  · rw [valJ,trList,ite_eq_right (by decide),endE,J_cut _ hb (hn.E_smooth _)]
    exact he.self_of_nhds
  · rw [valJ,trList,ite_eq_left rfl,endE,J_time_cut _ hb (hn.E_smooth _)]
    exact he.deriv_eq.trans (deriv_const _ _)

theorem slope_cont (hn : p.Adm n) (hb : Tame b) (v : Path) (i : ℤ) (q : Bool) (o : H) :
    Continuous (p.slope n b v i q o) :=
  (J_smooth p.cF hb (hn.E_smooth (p.lev n)) (none :: trList i q)
    (w := fun _ : ℝ => v) (fun _ => contDiff_const) contDiff_id o).continuous

def traceI (s₀ s : ℝ) := Ioc (s₀-2) (s-1/2)

theorem trace_eq (hn : p.Adm n) (hb : Tame b) (v : Path) (i : ℤ) (q : Bool) (o : H)
    (hs : s ∈ Icc s₀ (s₀+9)) :
    (∫ u in traceI s₀ s, (if s₀-1 ≤ v i then p.slope n b v i q o u else 0)) =
      p.valJ n b v i q o (s-1/2) := by
  by_cases h : s₀-1 ≤ v i
  · simp only [ite_eq_left h,traceI]
    rw [← intervalIntegral.integral_of_le (by linarith [hs.1] : s₀-2 ≤ s-1/2)]
    have he (t : ℝ) : HasDerivAt (p.valJ n b v i q o) (p.slope n b v i q o t) t :=
      J_has _ hb (hn.E_smooth (p.lev n)) _ none _ _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
      ((hn.slope_cont hb v i q o).intervalIntegrable _ _),
      hn.valJ_out (u := s₀-2) hb i q o (by rw [lt_abs]; right; linarith),sub_zero]
  · simp only [ite_eq_right h,integral_zero]
    exact (hn.valJ_out hb i q o (by rw [lt_abs]; left; linarith [hs.1])).symm

end Adm
end Bost.An.Cn.Par
