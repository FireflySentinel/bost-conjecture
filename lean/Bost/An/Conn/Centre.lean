import Bost.An.Conn.Differential

/-! # Terminal connection and curvature -/
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ} (F : SmoothField H)

/-- The same finite set of labels works for all times, all cuts and their derivatives. -/
theorem Y_labels (hb : Tame b) : ∃ T : Finset F.Lab, ∀ o ∉ T,
    ∀ (E : ℝ → ℝ) (v : ℤ → ℝ) (u : ℝ) (i : ℤ),
    F.Y (avg E v b u) o = 0 ∧ tY F E v b u o = 0 ∧
    dY F E v b i u o = 0 ∧ tdY F E v b i u o = 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_letters hb
  obtain ⟨T, hT⟩ := F.finite_supp S
  refine ⟨T, fun o ho E v u i => ?_⟩
  have hy (u : ℝ) := hT _ (avg_support hb hS E v u) o ho
  have hd (u : ℝ) : dY F E v b i u o = 0 := by
    have he (t : ℝ) : F.Y (avg E v b u + t • jmp b i) o = 0 :=
      hT _ (Finsupp.support_add.trans (Finset.union_subset (avg_support hb hS E v u)
        (Finsupp.support_smul.trans (jmp_support hS i)))) o ho
    simp [dY_eq, Dd, he]
  exact ⟨hy u, by simp [tY, hy], hd u, by simp [tdY, hd]⟩

theorem cen_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hb : Tame b) (hE : ContDiff ℝ ∞ E) {w : X → ℤ → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i) {s : X → ℝ} (hs : ContDiff ℝ ∞ s)
    (i : ℤ) : ContDiff ℝ ∞ fun x => cen F E (w x) b (s x) i := by
  obtain ⟨T, hT⟩ := Y_labels F hb
  have he (x : X) : cen F E (w x) b (s x) i =
      ∑ o ∈ T, tY F E (w x) b (s x-1/2) o * dY F E (w x) b i (s x-1/2) o := by
    apply finsum_eq_sum_of_support_subset
    intro o ho
    by_contra h
    exact ho (mul_eq_zero_of_left (hT o h E (w x) _ i).2.1 _)
  simp_rw [he]
  exact ContDiff.sum fun o _ => (tY_smooth F hb hE hw (hs.sub contDiff_const) o).mul
    (dY_smooth F hb hE hw (hs.sub contDiff_const) i o)

theorem cen_curvature (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (s : ℝ) (i j : ℤ) :
    Conn.pd (fun w => cen F E w b s j) i v - Conn.pd (fun w => cen F E w b s i) j v =
      cenM F E v b s i j := by
  obtain ⟨T, hT⟩ := Y_labels F hb
  let u := s - 1/2
  let a := fun (o : F.Lab) (w : ℤ → ℝ) => tY F E w b u o
  let d := fun (k : ℤ) (o : F.Lab) (w : ℤ → ℝ) => dY F E w b k u o
  have ha (o : F.Lab) : Gr.CD 1 (a o) := fun S w =>
    (tY_smooth F hb hE (Gr.contDiff_updateFinset_apply S w) (contDiff_const (c := u)) o).of_le (by simp)
  have hd (k : ℤ) (o : F.Lab) : Gr.CD 1 (d k o) := fun S w =>
    (dY_smooth F hb hE (Gr.contDiff_updateFinset_apply S w) (contDiff_const (c := u)) k o).of_le (by simp)
  have he (k : ℤ) (w : ℤ → ℝ) : cen F E w b s k = ∑ o ∈ T, a o w * d k o w := by
    apply finsum_eq_sum_of_support_subset
    intro o ho
    by_contra h
    exact ho (mul_eq_zero_of_left (hT o h E w u k).2.1 _)
  have hp (m k : ℤ) : Conn.pd (fun w => cen F E w b s k) m v =
      ∑ o ∈ T, (tdY F E v b m u o * d k o v + a o v * Gr.pd m (d k o) v) := by
    simp_rw [he]
    change Gr.pd m (fun w => ∑ o ∈ T, a o w * d k o w) v = _
    rw [Gr.pd_sum (f := fun o w => a o w * d k o w) (fun o _ => (ha o).mul (hd k o))]
    exact Finset.sum_congr rfl fun o _ => by
      rw [Gr.pd_mul (ha o) (hd k o), show Gr.pd m (a o) v = _ from tY_pd F hb hE v m u o]
  rw [hp, hp, ← Finset.sum_sub_distrib, cenM, finsum_eq_sum_of_support_subset (s := T)]
  · exact Finset.sum_congr rfl fun o _ => by
      rw [show Gr.pd i (d j o) v = Gr.pd j (d i o) v from dY_pd_symm F hb hE v i j u o,
        add_sub_add_right_eq_sub]
  · intro o ho
    by_contra h
    exact ho (by simp only [(hT o h E v (s-1/2) i).2.2.2, (hT o h E v (s-1/2) j).2.2.2,
      zero_mul, sub_zero])

theorem cen_face (hb : Tame b) (E : ℝ → ℝ) (v : ℤ → ℝ) (s : ℝ) (k : ℤ) (c : H) :
    cen F E (insV k v) (insB k c b) s (k-1) + cen F E (insV k v) (insB k c b) s k =
    cen F E v b s (k-1) := by
  obtain ⟨T, hT⟩ := Y_labels F hb
  have hfin (i : ℤ) : (Function.support fun o =>
      tY F E v b (s-1/2) o * dY F E (insV k v) (insB k c b) i (s-1/2) o).Finite := by
    refine T.finite_toSet.subset fun o ho => ?_
    by_contra h
    exact ho (mul_eq_zero_of_left (hT o h E v _ i).2.1 _)
  have ht (u : ℝ) (o : F.Lab) : tY F E (insV k v) (insB k c b) u o = tY F E v b u o := by
    simp only [tY, avg_ins hb]
  simp only [cen, ht]
  rw [← finsum_add_distrib (hfin _) (hfin _)]
  exact finsum_congr fun o => by rw [← mul_add, dY_add_face F hb]

end Bost.An.Cn
