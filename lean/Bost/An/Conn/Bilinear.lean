import Bost.An.Conn.Jet

/-! # Bilinear combinations of path derivatives -/
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ} {v : Path}
  {B d t : ℝ} {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}
  (F : SmoothField H) (K : F.Lab → F.Lab → ℝ)

theorem J_shift (hb : Tame b) (hc : ContDiff ℝ ∞ E) (l : List Axis) (a : Axis) (v : Path)
    (s w x : ℝ) (o : F.Lab) :
    HasDerivAt (fun y => J F E b l (V a v y) (U a s y+w) o)
      (J F E b (a::l) (V a v x) (U a s x+w) o) x := by
  cases a with
  | none =>
    have h : HasDerivAt (fun y => J F E b l v y o) (J F E b (none::l) v (x+w) o) (x+w) :=
      J_has F hb hc l none v (x+w) o
    have he := h.comp x ((hasDerivAt_id' x).add_const w)
    rw [mul_one] at he
    exact he
  | some i =>
    have h := J_has F hb hc l (some i) (Function.update v i x) (s+w) o
    simpa only [Has,V,U,base,Function.update_self,Function.update_idem] using h

def bil (E : ℝ → ℝ) (b : ℤ → H) (l m : List Axis) (v : Path) (s : ℝ) (z : ℝ × ℝ) :=
  pair K (J F E b l v (s+z.1)) (J F E b m v (s+z.2))

theorem bil_fin (hb : Tame b) (E : ℝ → ℝ) :
    ∃ S : Finset F.Lab, ∀ l m v s z, bil F K E b l m v s z =
      ∑ o ∈ S, ∑ q ∈ S, K o q * J F E b l v (s+z.1) o * J F E b m v (s+z.2) q := by
  obtain ⟨S,hS⟩ := J_labels F (E := E) hb
  exact ⟨S,fun l m v s z => pair_fin K _ _ S (hS l v _) (hS m v _)⟩

theorem bil_smooth (hb : Tame b) (hc : ContDiff ℝ ∞ E) (l m : List Axis)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {w : X → Path}
    {s : X → ℝ} {z : X → ℝ × ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i) (hs : ContDiff ℝ ∞ s)
    (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ fun x => bil F K E b l m (w x) (s x) (z x) := by
  obtain ⟨S,hS⟩ := bil_fin F K hb E
  simp_rw [hS]
  exact ContDiff.sum fun o _ => ContDiff.sum fun q _ =>
    (contDiff_const.mul (J_smooth F hb hc l hw (hs.add hz.fst) o)).mul
      (J_smooth F hb hc m hw (hs.add hz.snd) q)

theorem bil_shift (hb : Tame b) (hc : ContDiff ℝ ∞ E) (l m : List Axis) (a : Axis)
    (v : Path) (s x : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun y => bil F K E b l m (V a v y) (U a s y) z)
      (bil F K E b (a::l) m (V a v x) (U a s x) z +
       bil F K E b l (a::m) (V a v x) (U a s x) z) x := by
  obtain ⟨S,hS⟩ := bil_fin F K hb E
  simp_rw [hS]
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun o _ => ?_
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun q _ => ?_
  exact ((J_shift F hb hc l a v s z.1 x o).const_mul (K o q)).mul (J_shift F hb hc m a v s z.2 x q)

theorem bil_bound (hk : ∀ i j, |K i j| ≤ 1) (hb : Tame b) (hv : Monotone v)
    (hB : 0 ≤ B) (hF : Control 3 B F.Y) (hn : p.Adm n) (j : ℕ) (s : ℝ)
    (l m : List Axis) (hl : l.length ≤ 3) (hm : m.length ≤ 3) (z : ℝ × ℝ) :
    |bil F K (p.E n j) b l m v s z| ≤ (jetC * B)^2 * ((p.dl n j)⁻¹)^(l.length + m.length) := by
  obtain ⟨S,hS⟩ := J_labels F (E := p.E n j) hb
  have hc := zero_le_one.trans jetC_one
  have hd := hn.dl_pos j
  refine (pair_abs_fin hk (hS l v (s+z.1)) (hS m v (s+z.2))).trans ?_
  refine (mul_le_mul (J_bound F hb hv hB hF hn j _ l hl S) (J_bound F hb hv hB hF hn j _ m hm S)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

theorem bil_sum (hb : Tame b) (hc : ContDiff ℝ ∞ E) (v : Path) (s : ℝ) (z : ℝ × ℝ)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (m : List Axis) :
    ∑ i ∈ T, bil F K E b [some i] m v s z = -bil F K E b [none] m v s z := by
  obtain ⟨S,hS⟩ := bil_fin F K hb E
  simp_rw [hS]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ => by
    rw [← Finset.sum_mul,← Finset.mul_sum,J_sum F hb hc v _ _ T hT]; ring

end Bost.An.Cn.Var
