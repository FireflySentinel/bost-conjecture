import Bost.An.Conn.VectorBound

/-! # Directional derivatives of the vector fields -/
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {E : ℝ → ℝ} {v : Path}
  {B d t : ℝ} {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}
  (F : SmoothField H)

def J (E : ℝ → ℝ) (b : ℤ → H) (l : List Axis) (v : Path) (u : ℝ) (o : F.Lab) :=
  jet l (fun v u => F.Y (avg E v b u) o) v u

theorem J_has (hb : Tame b) (hc : ContDiff ℝ ∞ E) (l : List Axis) (a : Axis) (v : Path)
    (u : ℝ) (o : F.Lab) :
    Has a (fun v u => J F E b l v u o) v u (J F E b (a::l) v u o) :=
  has_jet (Y_sm F o) hb hc l a v u

theorem J_cut (hb : Tame b) (hc : ContDiff ℝ ∞ E) (v : Path) (i : ℤ) (u : ℝ) :
    J F E b [some i] v u = dY F E v b i u := by
  funext o
  exact (dY_deriv F hb hc v i u o).deriv

theorem J_time (E : ℝ → ℝ) (b : ℤ → H) (v : Path) (u : ℝ) :
    J F E b [none] v u = tY F E v b u := rfl

theorem J_time_cut (hb : Tame b) (hc : ContDiff ℝ ∞ E) (v : Path) (i : ℤ) (u : ℝ) :
    J F E b [none,some i] v u = tdY F E v b i u := by
  funext o
  change deriv (fun t => J F E b [some i] v t o) u = _
  simp_rw [J_cut F hb hc]; rfl

theorem J_smooth (hb : Tame b) (hc : ContDiff ℝ ∞ E) (l : List Axis)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {w : X → Path} {u : X → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ fun x => w x i) (hu : ContDiff ℝ ∞ u)
    (o : F.Lab) : ContDiff ℝ ∞ fun x => J F E b l (w x) (u x) o := by
  induction l generalizing X with
  | nil => exact Y_smooth F hb hc hw hu o
  | cons a l ih =>
    let G := fun z : X × ℝ => J F E b l (V a (w z.1) z.2) (U a (u z.1) z.2) o
    have hG : ContDiff ℝ ∞ G := by
      apply ih
      · intro i
        cases a with
        | none => exact (hw i).comp contDiff_fst
        | some j =>
          by_cases h : i = j
          · subst j; simp only [V,Function.update_self]; exact contDiff_snd
          · simp only [V,Function.update_of_ne h]; exact (hw i).comp contDiff_fst
      · cases a
        · exact contDiff_snd
        · exact hu.comp contDiff_fst
    let q := fun x => base a (w x) (u x)
    have hq : ContDiff ℝ ∞ q := by cases a; exact hu; exact hw _
    have he (x : X) : J F E b (a::l) (w x) (u x) o = fderiv ℝ G (x,q x) (0,1) := by
      have hh : HasDerivAt (fun t : ℝ => ((x,t) : X × ℝ)) (0,1) (q x) :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      exact ((((hG.differentiable (by simp)) (x,q x)).hasFDerivAt).comp_hasDerivAt (q x) hh).deriv
    simp_rw [he]
    exact ((hG.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk hq)).clm_apply contDiff_const

theorem J_labels (hb : Tame b) : ∃ S : Finset F.Lab, ∀ l v u o, o ∉ S → J F E b l v u o = 0 := by
  obtain ⟨T,hT⟩ := Y_labels F hb
  refine ⟨T,fun l v u o ho => ?_⟩
  induction l generalizing v u with
  | nil => exact (hT o ho E v u 0).1
  | cons a l ih =>
    change deriv (fun t => J F E b l (V a v t) (U a u t) o) _ = _
    simp [ih]

theorem J_bound (hb : Tame b) (hv : Monotone v) (hB : 0 ≤ B) (hF : Control 3 B F.Y)
    (hn : p.Adm n) (j : ℕ) (u : ℝ) (l : List Axis) (hk : l.length ≤ 3) (S : Finset F.Lab) :
    ∑ o ∈ S, |J F (p.E n j) b l v u o| ≤ jetC * ((p.dl n j)⁻¹)^l.length * B := by
  cases j with
  | zero => exact vector_bound (hn.dl_pos _) hb hv heav_dist hB (Y_sm F) F.finite_supp hF u l hk S
  | succ j =>
    exact vector_bound (hn.dl_pos _) hb hv (cdf_dist' hn.dl_pos j) hB (Y_sm F)
      F.finite_supp hF u l hk S

theorem J_sum (hb : Tame b) (hc : ContDiff ℝ ∞ E) (v : Path) (u : ℝ) (o : F.Lab)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) :
    ∑ i ∈ T, J F E b [some i] v u o = -J F E b [none] v u o := by
  simp_rw [J_cut F hb hc,J_time]
  exact sum_dY F hb hc v u o T hT

theorem J_sum_time (hb : Tame b) (hc : ContDiff ℝ ∞ E) (v : Path) (u : ℝ) (o : F.Lab)
    (T : Finset ℤ) (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) :
    ∑ i ∈ T, J F E b [none,some i] v u o = -J F E b [none,none] v u o := by
  have hd := Has.sum (S := T) (a := none)
    (f := fun i v u => J F E b [some i] v u o) (fun i _ => J_has F hb hc [some i] none v u o)
  rw [← hd.eq]
  simp only [J_sum F hb hc _ _ _ T hT]
  exact deriv.neg (f := fun t => J F E b [none] v t o) (x := u)

end Bost.An.Cn.Var
