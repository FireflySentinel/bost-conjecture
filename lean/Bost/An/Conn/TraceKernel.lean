import Bost.An.Conn.TraceColumn

/-! # Finite-rank kernel for the terminal evaluation -/
open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn.Par
open Var
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {b : ℤ → H} {v : Path} {n : ℕ} {s₀ s : ℝ}

def trSize (p : Par L f) : ℝ := 1 + (ballF L (4*rad p.R f.J f.J)).card

namespace Adm
open Classical in
def active (p : Par L f) (n : ℕ) (b : ℤ → H) (v : Path) (T : Finset H) (s : ℝ) : Finset T :=
  Finset.univ.filter fun o => 1/2 < score L (rad p.R f.J f.J) (p.tP n v b s) o

theorem active_le (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (T : Finset H) (s : ℝ) :
    ((active p n b v T s).card:ℝ) ≤ p.trSize := by
  obtain ⟨S,hS,hc⟩ := centres_card p.rad_pos (hn.tP_prob hb hv s)
  have hh : (active p n b v T s).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    intro o ho
    exact (hS _).mpr (Finset.mem_filter.mp ho).2
  exact le_trans (by exact_mod_cast hh.trans hc) (le_add_of_nonneg_left zero_le_one)

def cross {T : Type} (o : T) : (Bool × T) × (Bool × T) := ((true,o),(false,o))

open Classical in
def trKer {T : Type} (A : Finset T) (s₀ w s : ℝ)
    (z : ((Bool × T) × ℝ) × ((Bool × T) × ℝ)) :=
  if (z.1.1,z.2.1) ∈ A.image cross then
    (traceI s₀ s ×ˢ traceI s₀ s).indicator (fun _ : ℝ × ℝ => w) (z.1.2,z.2.2)
  else 0

section
variable {T : Type} [Fintype T]

theorem sum_diag (A : Finset T) (g : (Bool × T) × (Bool × T) → ℝ)
    (h : ∀ o, (∀ q ∈ A, cross q ≠ o) → g o = 0) :
    ∑ o, g o = ∑ q ∈ A, g (cross q) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (A.image cross)),Finset.sum_image]
  · intro x _ y _ he
    exact congrArg (fun z : (Bool × T) × (Bool × T) => z.1.2) he
  · exact fun o _ ho => h o (fun q hq he => ho (Finset.mem_image.mpr ⟨q,hq,he⟩))

omit [Fintype T] in
theorem trace_ker_eq (A : Finset T) (s₀ w s : ℝ) (o : T) (ho : o ∈ A) (x : ℝ × ℝ) :
    trKer A s₀ w s (Sheet.emb (cross o) x) =
      (traceI s₀ s ×ˢ traceI s₀ s).indicator (fun _ : ℝ × ℝ => w) x := by
  classical
  unfold trKer
  exact ite_eq_left (Finset.mem_image.mpr ⟨o,ho,rfl⟩)

omit [Fintype T] in
theorem trace_ker_out (A : Finset T) (s₀ w s : ℝ) (o : (Bool × T) × (Bool × T))
    (ho : ∀ q ∈ A, cross q ≠ o) (x : ℝ × ℝ) : trKer A s₀ w s (Sheet.emb o x) = 0 := by
  classical
  unfold trKer
  refine ite_eq_right fun h => ?_
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
  exact ho q hq he

variable [MeasurableSpace T] [MeasurableSingletonClass T]

theorem trKer_norm (A : Finset T) (w : ℝ) (hs : s ∈ Icc s₀ (s₀+9)) :
    MemLp (trKer A s₀ w s) 2 ((Sheet.vol (Bool × T)).prod (Sheet.vol (Bool × T))) ∧
    ∫ z, trKer A s₀ w s z ^ 2 ∂(Sheet.vol (Bool × T)).prod (Sheet.vol (Bool × T)) ≤
      (A.card:ℝ)*w^2*121 := by
  let U := traceI s₀ s ×ˢ traceI s₀ s
  have hm : MeasurableSet U := measurableSet_Ioc.prod measurableSet_Ioc
  have hf : volume U ≠ ⊤ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  have hi : Integrable (U.indicator (fun _ => (A.card:ℝ)*w^2)) :=
    (integrableOn_const hf).integrable_indicator hm
  have hk (o : (Bool × T) × (Bool × T)) :
      Measurable fun x => trKer A s₀ w s (Sheet.emb o x) := by
    classical
    by_cases h : ∃ q ∈ A, cross q = o
    · obtain ⟨q,hq,rfl⟩ := h
      simp_rw [trace_ker_eq A _ _ _ q hq]
      exact measurable_const.indicator hm
    · push Not at h
      simp_rw [trace_ker_out A _ _ _ o h]
      exact measurable_const
  have he (x : ℝ × ℝ) : ∑ o, trKer A s₀ w s (Sheet.emb o x)^2 ≤
      U.indicator (fun _ => (A.card:ℝ)*w^2) x := by
    rw [sum_diag A _ (fun o ho => by rw [trace_ker_out A _ _ _ o ho]; norm_num)]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      unfold U at hx
      simp only [Finset.sum_congr rfl (fun o ho => congrArg (· ^ 2) (trace_ker_eq A s₀ w s o ho x)),
        indicator_of_mem hx,Finset.sum_const,nsmul_eq_mul]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact le_of_eq (Finset.sum_eq_zero fun o ho => by
        rw [trace_ker_eq A _ _ _ o ho,indicator_of_notMem hx]; norm_num)
  rw [Sheet.vol_prod]
  obtain ⟨ha,hb⟩ := Sheet.norm Sheet.em (g := trKer A s₀ w s) hk hi he
  refine ⟨ha,hb.trans ?_⟩
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : s₀-2 ≤ s-1/2 := by linarith [hs.1]
  unfold U traceI
  rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Ioc_of_le ht]
  nlinarith [hs.2]

end
end Adm
end Bost.An.Cn.Par
