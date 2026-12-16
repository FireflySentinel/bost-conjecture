import Bost.An.Conn.Bilinear

/-! # Alternating lag form and its contractions -/
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ} {v : Path}
  {B d t : ℝ} {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}
  (F : SmoothField H) (K : F.Lab → F.Lab → ℝ)

def form (E : ℝ → ℝ) (b : ℤ → H) (d : ℝ) (l m : List Axis) (v : Path) (s : ℝ) :=
  ∫ z, kernel d z * bil F K E b l m v s z

theorem form_int (hb : Tame b) (hc : ContDiff ℝ ∞ E) (d : ℝ)
    (l m : List Axis) (v : Path) (s : ℝ) :
    Integrable (fun z => kernel d z * bil F K E b l m v s z) :=
  kernel_integrable d (bil_smooth F K hb hc l m (w := fun _ : ℝ × ℝ => v)
    (fun _ => contDiff_const) contDiff_const contDiff_id).continuous

theorem form_has (hb : Tame b) (hc : ContDiff ℝ ∞ E) (d : ℝ)
    (l m : List Axis) (a : Axis) (v : Path) (s : ℝ) :
    Has a (form F K E b d l m) v s
      (form F K E b d (a::l) m v s + form F K E b d l (a::m) v s) := by
  let G := fun l m (x : ℝ × ℝ × ℝ) => bil F K E b l m (V a v x.1) (U a s x.1) x.2
  have hg (l m : List Axis) : Continuous (G l m) :=
    (bil_smooth F K hb hc l m (w := fun x : ℝ × ℝ × ℝ => V a v x.1)
      (fun i => (V_smooth a v i).comp contDiff_fst)
      ((U_smooth a s).comp contDiff_fst) contDiff_snd).continuous
  have hh := kernel_deriv_integral d (hg l m) ((hg (a::l) m).add (hg l (a::m)))
    (bil_shift F K hb hc l m a v s) (base a v s)
  simp only [Pi.add_apply,G,V_base,U_base,mul_add] at hh
  rw [integral_add (form_int F K hb hc d (a::l) m v s) (form_int F K hb hc d l (a::m) v s)] at hh
  exact hh

theorem lay_eq (hb : Tame b) (hc : ContDiff ℝ ∞ E) (d : ℝ) (i : ℤ) (v : Path) (s : ℝ) :
    lay F K E d v b s i = -(1/2) * form F K E b d [some i] [] v s := by
  simp only [form,bil,J_cut F hb hc]
  rfl

theorem layM_eq (hb : Tame b) (hc : ContDiff ℝ ∞ E) (d : ℝ) (i j : ℤ) (v : Path) (s : ℝ) :
    layM F K E d v b s i j = form F K E b d [some i] [some j] v s := by
  simp only [form,bil,J_cut F hb hc]
  rfl

theorem layM_sum (hb : Tame b) (hc : ContDiff ℝ ∞ E) (d : ℝ) (j : ℤ) (v : Path) (s : ℝ)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) :
    ∑ i ∈ T, layM F K E d v b s i j = -form F K E b d [none] [some j] v s := by
  simp_rw [layM_eq F K hb hc,form]
  rw [← integral_finsetSum _ (fun i _ => form_int F K hb hc d [some i] [some j] v s),← integral_neg]
  simp_rw [← Finset.mul_sum,bil_sum F K hb hc v s _ T hT,mul_neg]

theorem kernel_box_bound {G : ℝ × ℝ → ℝ} (hd : 0 < d) (hi : Integrable fun z => kernel d z * G z)
    (hg : ∀ z, |G z| ≤ B) {a c : ℝ} (hac : a ≤ c)
    (hs : ∀ z : ℝ × ℝ, z.2 ∉ Icc a c → kernel d z * G z = 0)
    (l r : ℝ → ℝ) (hr : ∀ w, l w ≤ r w) {D : ℝ} (hw : ∀ w, r w - l w ≤ D)
    (ht : ∀ z : ℝ × ℝ, z.1 ∉ Icc (l z.2) (r z.2) → kernel d z * G z = 0) :
    |∫ z, kernel d z * G z| ≤ B * D * (c-a) := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  refine supp_integral_bound hac (fun w hu => integral_eq_zero_of_ae
    (Eventually.of_forall fun u => hs (u,w) hu)) ?_
  intro w _
  refine (supp_integral_bound (hr w) (fun u hu => ht (u,w) hu) ?_).trans
    (mul_le_mul_of_nonneg_left (hw w) ((abs_nonneg _).trans (hg (0,0))))
  intro u _
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hg _)
  simp only [kernel,abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (U_abs hd _)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_psi_le _)).trans (abs_psi_le _))

theorem form_bound (hk : ∀ i j, |K i j| ≤ 1) (hb : Tame b) (hv : Monotone v)
    (hB : 0 ≤ B) (hF : Control 3 B F.Y) (hn : p.Adm n) (j : ℕ) (hd : 0 < d) (s : ℝ)
    (l m : List Axis) (hl : l.length ≤ 3) (hm : m.length ≤ 3) :
    |form F K (p.E n j) b d l m v s| ≤ (jetC * B)^2 * ((p.dl n j)⁻¹)^(l.length+m.length) := by
  have hs (z : ℝ × ℝ) (h : z.2 ∉ Icc (-1) 0) : kernel d z = 0 := by
    apply kernel_zero
    intro he
    exact h ⟨by linarith [he.2.1],by linarith [he.2.2]⟩
  have ht (z : ℝ × ℝ) (h : z.1 ∉ Icc (-1) 0) : kernel d z = 0 := by
    apply kernel_zero
    intro he
    exact h ⟨by linarith [he.1.1],by linarith [he.1.2]⟩
  simpa only [form,sub_neg_eq_add,zero_add,mul_one] using kernel_box_bound hd
    (form_int F K hb (hn.E_smooth j) d l m v s) (bil_bound F K hk hb hv hB hF hn j s l m hl hm)
    (show (-1:ℝ) ≤ 0 by norm_num) (fun z hz => by rw [hs z hz,zero_mul])
    (fun _ => -1) (fun _ => 0) (fun _ => by norm_num) (D := 1) (fun _ => by norm_num)
    (fun z hz => by rw [ht z hz,zero_mul])

end Bost.An.Cn.Var
