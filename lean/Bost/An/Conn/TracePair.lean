module

public import Bost.An.Conn.TraceKernel

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn.Par.Adm
open Var
variable {H : Type} [Group H] {L : WordLen H} {f : Fix} {p : Par L f}
  {b : ℤ → H} {v : Path} {n : ℕ} {s₀ s : ℝ} {T : Finset H}

def entry (p : Par L f) (n : ℕ) (b : ℤ → H) (v : Path) (s : ℝ) (i j : ℤ) (o : H) :=
  p.valJ n b v i true o (s-1/2) * p.valJ n b v j false o (s-1/2)

theorem entry_sum (hn : p.Adm n) (hb : Tame b) (_ht : p.labels n b v T) (s : ℝ) (i j : ℤ) :
    ∑ o ∈ active p n b v T s, entry p n b v s i j o =
      ∑ o ∈ T, entry p n b v s i j o := by
  rw [← Finset.sum_coe_sort T (entry p n b v s i j)]
  refine Finset.sum_subset (Finset.subset_univ _) fun o ho h => ?_
  have he : score L (rad p.R f.J f.J) (p.tP n v b s) o ≤ 1/2 :=
    not_lt.mp (fun h' => h (Finset.mem_filter.mpr ⟨ho,h'⟩))
  rw [tP,ite_eq_left hb] at he
  unfold entry valJ trList
  simp only [Bool.false_eq_true,ite_false,endE,J_cut _ hb (hn.E_smooth _)]
  exact mul_eq_zero_of_right _ (score_zero p n b v j o _ he)

theorem cenM_sum (hn : p.Adm n) (hb : Tame b) (ht : p.labels n b v T) (s : ℝ) (i j : ℤ) :
    cenM p.cF (p.endE n) v b s i j =
    (∑ o ∈ T, entry p n b v s i j o) - ∑ o ∈ T, entry p n b v s j i o := by
  have e (k : ℤ) (o : H) :
      tdY p.cF (p.endE n) v b k (s-1/2) o = p.valJ n b v k true o (s-1/2) ∧
      dY p.cF (p.endE n) v b k (s-1/2) o = p.valJ n b v k false o (s-1/2) := by
    simp [valJ,trList,endE,J_time_cut _ hb (hn.E_smooth _),J_cut _ hb (hn.E_smooth _)]
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (finsum_eq_sum_of_support_subset _ (s := T) ?_)
  · unfold cenM
    refine finsum_congr (fun o => ?_)
    rw [(e i o).1,(e j o).1,(e i o).2,(e j o).2]; rfl
  · intro o ho
    by_contra h
    exact ho (by simp only [entry,valJ,ht _ _ _ h,zero_mul,sub_zero])

variable [MeasurableSpace H] [MeasurableSingletonClass H]

theorem trPair (hn : p.Adm n) (hb : Tame b) (ht : p.labels n b v T) (hs : s ∈ Icc s₀ (s₀+9))
    (c w : ℝ) (hx : ∀ i, MemLp (p.trCol n b v T s₀ c i) 2 (Sheet.vol (Bool × T))) (i j : ℤ) :
    (∫ z, trKer (active p n b v T s) s₀ w s z *
      (p.trCol n b v T s₀ c i z.1 * p.trCol n b v T s₀ c j z.2)
      ∂(Sheet.vol (Bool × T)).prod (Sheet.vol (Bool × T))) =
    w*c^2 * ∑ o ∈ T, entry p n b v s i j o := by
  let A := active p n b v T s
  let g := fun z => trKer A s₀ w s z *
    (p.trCol n b v T s₀ c i z.1 * p.trCol n b v T s₀ c j z.2)
  have hi : Integrable g ((Sheet.vol (Bool × T)).prod (Sheet.vol (Bool × T))) :=
    (trKer_norm A w hs).1.integrable_mul (memLp_tensor (hx i) (hx j))
  change (∫ z, g z ∂_) = _
  rw [Sheet.vol_prod,Measure.sum_fintype] at hi ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi),
    ← hn.entry_sum hb ht s i j,Finset.mul_sum]
  refine (sum_diag A _ ?_).trans (Finset.sum_congr rfl ?_)
  · intro o ho
    rw [(Sheet.em o).integral_map]
    simp [g,trace_ker_out A s₀ w s o ho]
  · intro o ho
    rw [(Sheet.em (cross o)).integral_map]
    unfold g
    simp_rw [trace_ker_eq A s₀ w s o ho]
    simp_rw [← Set.indicator_mul_left _ _ (fun x => p.trCol n b v T s₀ c i
      (Sheet.emb (cross o) x).1 * p.trCol n b v T s₀ c j (Sheet.emb (cross o) x).2)]
    rw [integral_indicator (show MeasurableSet (traceI s₀ s ×ˢ traceI s₀ s) from measurableSet_Ioc.prod measurableSet_Ioc),integral_const_mul,
      Measure.volume_eq_prod]
    let X := fun (k : ℤ) (q : Bool) (u : ℝ) => if s₀-1 ≤ v k then p.slope n b v k q o u else 0
    change w * (∫ z : ℝ × ℝ in traceI s₀ s ×ˢ traceI s₀ s,
      (c * X i true z.1) * (c * X j false z.2) ∂volume.prod volume) = _
    rw [setIntegral_prod_mul (fun u => c * X i true u) (fun u => c * X j false u),
      integral_const_mul,integral_const_mul]
    unfold X
    rw [hn.trace_eq hb v i true o hs,hn.trace_eq hb v j false o hs]
    unfold entry
    ring

end Bost.An.Cn.Par.Adm
