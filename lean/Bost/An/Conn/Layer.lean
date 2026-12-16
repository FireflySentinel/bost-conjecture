import Bost.An.Conn.Integration

/-! # The smooth layers of the connection -/
open scoped ContDiff
open MeasureTheory
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  (F : SmoothField H) (K : F.Lab → F.Lab → ℝ)

theorem pair_fin {Λ : Type} (k : Λ → Λ → ℝ) (a b : Λ → ℝ) (T : Finset Λ)
    (ha : ∀ i ∉ T, a i = 0) (hb : ∀ i ∉ T, b i = 0) :
    pair k a b = ∑ i ∈ T, ∑ j ∈ T, k i j * a i * b j := by
  unfold pair
  rw [finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun i _ => finsum_eq_sum_of_support_subset _ fun j hj => ?_
    by_contra h
    exact hj (by simp [hb j h])
  · intro i hi
    by_contra h
    exact hi (by simp [ha i h])

def layF (E : ℝ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) (v : ℤ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pair K (dY F E v b i (s+p.1)) (F.Y (avg E v b (s+p.2)))

def layD (E : ℝ → ℝ) (b : ℤ → H) (s : ℝ) (i j : ℤ) (v : ℤ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pair K (dY F E v b i (s+p.1)) (dY F E v b j (s+p.2))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem layF_smooth (hb : Tame b) (hE : ContDiff ℝ ∞ E)
    {w : X → ℤ → ℝ} (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i)
    {s : X → ℝ} (hs : ContDiff ℝ ∞ s) (i : ℤ) {p : X → ℝ × ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ fun x => layF F K E b (s x) i (w x) (p x) := by
  obtain ⟨T, hT⟩ := Y_labels F hb
  have he (x : X) := pair_fin K (dY F E (w x) b i (s x + (p x).1))
    (F.Y (avg E (w x) b (s x + (p x).2))) T (fun o ho => (hT o ho _ _ _ _).2.2.1)
    (fun o ho => (hT o ho _ _ _ i).1)
  simp only [layF, he]
  exact ContDiff.sum fun o _ => ContDiff.sum fun z _ =>
    (contDiff_const.mul (dY_smooth F hb hE hw (hs.add hp.fst) i o)).mul
      (Y_smooth F hb hE hw (hs.add hp.snd) z)

theorem lay_smooth [ProperSpace X] (hb : Tame b) (hE : ContDiff ℝ ∞ E) (d : ℝ)
    {w : X → ℤ → ℝ} (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i)
    {s : X → ℝ} (hs : ContDiff ℝ ∞ s) (i : ℤ) :
    ContDiff ℝ ∞ fun x => lay F K E d (w x) b (s x) i := by
  have h := layF_smooth F K hb hE (w := fun z : X × (ℝ × ℝ) => w z.1)
    (fun i => (hw i).comp contDiff_fst) (hs.comp contDiff_fst) i contDiff_snd
  exact contDiff_const.mul (kernel_smooth_integral d h)

theorem layD_cont (hb : Tame b) (hE : ContDiff ℝ ∞ E) (s : ℝ) (i j : ℤ) (v : ℤ → ℝ) :
    Continuous (layD F K E b s i j v) := by
  obtain ⟨T,hT⟩ := Y_labels F hb
  have he (p : ℝ × ℝ) := pair_fin K (dY F E v b i (s+p.1)) (dY F E v b j (s+p.2)) T
    (fun o ho => (hT o ho _ _ _ _).2.2.1) (fun o ho => (hT o ho _ _ _ _).2.2.1)
  unfold layD
  simp_rw [he]
  have hw : ∀ i, ContDiff ℝ ∞ fun _ : ℝ × ℝ => v i := fun _ => contDiff_const
  exact continuous_finsetSum _ fun o _ => continuous_finsetSum _ fun z _ =>
    (continuous_const.mul (dY_smooth F hb hE (w := fun _ => v) hw
      (contDiff_const.add contDiff_fst) i o).continuous).mul
        (dY_smooth F hb hE (w := fun _ => v) hw (contDiff_const.add contDiff_snd) j z).continuous

theorem layM_skew (hb : Tame b) (hK : ∀ x y, K x y = K y x)
    (E : ℝ → ℝ) (d : ℝ) (v : ℤ → ℝ) (s : ℝ) (i j : ℤ) :
    layM F K E d v b s j i = -layM F K E d v b s i j := by
  obtain ⟨T,hT⟩ := Y_labels F hb
  have he (p : ℝ × ℝ) : layD F K E b s j i v p.swap = layD F K E b s i j v p := by
    unfold layD
    rw [pair_fin K _ _ T (fun o ho => (hT o ho _ _ _ _).2.2.1)
        (fun o ho => (hT o ho _ _ _ _).2.2.1),
      pair_fin K _ _ T (fun o ho => (hT o ho _ _ _ _).2.2.1)
        (fun o ho => (hT o ho _ _ _ _).2.2.1), Finset.sum_comm]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun z _ => by
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hK z o]; ring
  change (∫ p, kernel d p * layD F K E b s j i v p) = -(∫ p, kernel d p * layD F K E b s i j v p)
  rw [Measure.volume_eq_prod, ← integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun p => kernel d p * layD F K E b s j i v p), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [he, kernel, kernel, Prod.fst_swap, Prod.snd_swap, ← neg_sub p.2 p.1, U_odd]
  ring

end Bost.An.Cn

namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  (F : SmoothField H) (K : F.Lab → F.Lab → ℝ)

theorem layF_pd (hb : Tame b) (hE : ContDiff ℝ ∞ E) (v : ℤ → ℝ) (s : ℝ) (i j : ℤ)
    (p : ℝ × ℝ) : Gr.pd i (fun w => layF F K E b s j w p) v -
      Gr.pd j (fun w => layF F K E b s i w p) v =
      layD F K E b s j i v p - layD F K E b s i j v p := by
  obtain ⟨T,hT⟩ := Y_labels F hb
  let a := fun (k : ℤ) (o : F.Lab) (w : ℤ → ℝ) => dY F E w b k (s+p.1) o
  let y := fun (o : F.Lab) (w : ℤ → ℝ) => F.Y (avg E w b (s+p.2)) o
  let g := fun (k : ℤ) (o z : F.Lab) (w : ℤ → ℝ) => K o z * a k o w * y z w
  have ha (k : ℤ) (o : F.Lab) : Gr.CD 1 (a k o) := fun S w =>
    (dY_smooth F hb hE (Gr.contDiff_updateFinset_apply S w) contDiff_const k o).of_le (by simp)
  have hy (o : F.Lab) : Gr.CD 1 (y o) := fun S w =>
    (Y_smooth F hb hE (Gr.contDiff_updateFinset_apply S w) contDiff_const o).of_le (by simp)
  have hg (k : ℤ) (o z : F.Lab) : Gr.CD 1 (g k o z) :=
    ((Gr.CD.const _).mul (ha k o)).mul (hy z)
  have hf (k : ℤ) (w : ℤ → ℝ) : layF F K E b s k w p = ∑ o ∈ T, ∑ z ∈ T, g k o z w :=
    pair_fin K _ _ T (fun o ho => (hT o ho E w (s+p.1) k).2.2.1)
      (fun z hz => (hT z hz E w (s+p.2) k).1)
  have hp (m k : ℤ) : Gr.pd m (fun w => layF F K E b s k w p) v =
      ∑ o ∈ T, ∑ z ∈ T, Gr.pd m (g k o z) v := by
    simp_rw [hf]
    rw [Gr.pd_sum (f := fun o w => ∑ z ∈ T, g k o z w)
      (fun o _ => Gr.CD.sum fun z _ => hg k o z)]
    exact Finset.sum_congr rfl fun o _ => Gr.pd_sum (fun z _ => hg k o z) m v
  have hd (k m : ℤ) : layD F K E b s k m v p =
      ∑ o ∈ T, ∑ z ∈ T, K o z * a k o v * Gr.pd m (y z) v := by
    have he (z : F.Lab) : Gr.pd m (y z) v = dY F E v b m (s+p.2) z :=
      (dY_deriv F hb hE v m _ z).deriv
    simp_rw [he]
    exact pair_fin K _ _ T (fun o ho => (hT o ho E v (s+p.1) k).2.2.1)
      (fun z hz => (hT z hz E v (s+p.2) m).2.2.1)
  rw [hp, hp, hd, hd, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold g
  rw [Gr.pd_mul ((Gr.CD.const _).mul (ha j o)) (hy z),
    Gr.pd_mul ((Gr.CD.const _).mul (ha i o)) (hy z),
    Gr.pd_mul (Gr.CD.const _) (ha j o), Gr.pd_mul (Gr.CD.const _) (ha i o),
    Gr.pd_const, Gr.pd_const, show Gr.pd i (a j o) v = Gr.pd j (a i o) v from
      dY_pd_symm F hb hE v i j (s+p.1) o]
  ring

theorem lay_curvature (hb : Tame b) (hE : ContDiff ℝ ∞ E) (hK : ∀ x y, K x y = K y x)
    (d : ℝ) (v : ℤ → ℝ) (s : ℝ) (i j : ℤ) :
    Conn.pd (fun w => lay F K E d w b s j) i v - Conn.pd (fun w => lay F K E d w b s i) j v =
      layM F K E d v b s i j := by
  let D := fun i j p => Gr.pd i (fun w => layF F K E b s j w p) v
  have hp (m k : ℤ) : Conn.pd (fun w => lay F K E d w b s k) m v =
      -(1/2) * ∫ p, kernel d p * D m k p ∧ Integrable (fun p => kernel d p * D m k p) := by
    have h := kernel_pd (G := layF F K E b s k) d v m (layF_smooth F K hb hE
      (w := fun z : ℝ × (ℝ × ℝ) => Function.update v m z.1) (fun l => by
        by_cases hl : l = m
        · subst l; simp only [Function.update_self]; exact contDiff_fst
        · simp only [Function.update_of_ne hl]; exact contDiff_const)
      contDiff_const k contDiff_snd)
    refine ⟨?_, h.2⟩
    unfold Conn.pd lay
    rw [deriv_const_mul_field]
    exact congrArg (fun x : ℝ => -(1/2) * x) h.1
  rw [(hp i j).1, (hp j i).1, ← mul_sub, ← integral_sub (hp i j).2 (hp j i).2]
  have he (p : ℝ × ℝ) : kernel d p * D i j p - kernel d p * D j i p =
      kernel d p * layD F K E b s j i v p - kernel d p * layD F K E b s i j v p := by
    rw [← mul_sub, ← mul_sub, show D i j p - D j i p = _ from layF_pd F K hb hE v s i j p]
  simp_rw [he]
  rw [integral_sub (kernel_integrable d (layD_cont F K hb hE s j i v))
    (kernel_integrable d (layD_cont F K hb hE s i j v))]
  change -(1/2) * (layM F K E d v b s j i - layM F K E d v b s i j) = _
  rw [layM_skew F K hb hK E d v s i j]
  ring

end Bost.An.Cn
