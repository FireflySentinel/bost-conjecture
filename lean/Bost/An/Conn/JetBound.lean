import Bost.An.Conn.Weights

/-! # Estimates for compositions in up to three directions -/
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H : Type} [Group H] {b : ℤ → H} {T : Finset ℤ} {E : ℝ → ℝ}
  {B d t : ℝ} {F G : (H →₀ ℝ) → ℝ} {v : Path}

theorem term_add (hF : Sm F) (hG : Sm G) (l : Blocks) (v : Path) (u : ℝ) :
    term E b T l (fun P => F P + G P) v u = term E b T l F v u + term E b T l G v u := by
  induction l generalizing F G with
  | nil => rfl
  | cons l ls ih =>
    rw [term,term,term,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Dd (jmp b i) (fun P => F P + G P) =
      fun P => Dd (jmp b i) F P + Dd (jmp b i) G P from funext (Dd_add hF hG _),
      ih (hF.Dd _) (hG.Dd _), mul_add]

theorem term_diff (hF : Sm F) (l : Blocks) (v : Path) (u : ℝ) (x y : H) :
    term E b T l (Dd (jump x y) F) v u =
      term E b T l (Dd (jump x 1) F) v u - term E b T l (Dd (jump y 1) F) v u := by
  have he : Dd (jump x 1) F = fun P => Dd (jump x y) F P + Dd (jump y 1) F P := by
    funext P
    rw [← Dd_add_dir hF]
    simp [jump]
  rw [he,term_add (hF.Dd _) (hF.Dd _),add_sub_cancel_right]

def order : Blocks → ℕ
  | [] => 0
  | l::ls => l.length + order ls

def coefC : ℝ := 1 + ∑ k ∈ Finset.range 4, 2 * Cmu k

theorem coefC_one : 1 ≤ coefC :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (Cmu_nonneg k))

theorem coefC_le {k : ℕ} (hk : k ≤ 3) : 2 * Cmu k ≤ coefC := by
  unfold coefC
  exact (Finset.single_le_sum (f := fun i => 2 * Cmu i)
    (fun i _ => mul_nonneg (by norm_num) (Cmu_nonneg _))
    (Finset.mem_range.mpr (show k < 4 by omega))).trans (le_add_of_nonneg_left zero_le_one)

theorem term_bound (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (hB : 0 ≤ B) (hF : Sm F) (u : ℝ)
    (l : Blocks) (hl : order l ≤ 3) {n : ℕ} (hn : l.length ≤ n) (hf : Db n B (fun _ => 1) F) :
    |term (cv d E) b T l F v u| ≤ coefC ^ l.length * (d⁻¹) ^ order l * B := by
  induction l generalizing F n with
  | nil =>
    simpa only [term,order,List.length_nil,pow_zero,one_mul,mul_one] using
      hf.zero _ (avg_prob hb (hE.cv hd) hv u)
  | cons l ls ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hn
      rw [order] at hl
      let φ := fun h => term (cv d E) b T ls (Dd (jump h 1) F) v u
      have hp (h : H) : |φ h| ≤ coefC ^ ls.length * (d⁻¹) ^ order ls * B :=
        ih (hF.Dd _) (by omega) hn (hf.2 h 1)
      have he (i : ℤ) : term (cv d E) b T ls (Dd (jmp b i) F) v u = φ (b i) - φ (b (i+1)) :=
        term_diff hF _ _ _ _ _
      rw [term,List.length_cons,order]
      simp_rw [he]
      have hc : 0 ≤ coefC := zero_le_one.trans coefC_one
      refine (coeff_weight_le hd hb hv hE hT hp l u).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (coefC_le (show l.length ≤ 3 by omega)) (by positivity : 0 ≤ (d⁻¹)^l.length))
        (by positivity : 0 ≤ coefC ^ ls.length * (d⁻¹) ^ order ls * B)).trans ?_
      rw [pow_succ,pow_add]
      exact le_of_eq (by ring)

theorem expand_size (l : List Axis) (hl : l.length ≤ 3) :
    (expand l).length ≤ 5 ∧ ∀ m ∈ expand l, order m = l.length ∧ m.length ≤ l.length := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ <;> simp [expand,insertD,order] at hl ⊢
  all_goals grind [order]

theorem sum_bound {α : Type} (l : List α) (f : α → ℝ) (h : ∀ i ∈ l, |f i| ≤ B) :
    |(l.map f).sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    exact (abs_add_le _ _).trans ((add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))).trans
      (le_of_eq (by ring)))

def jetC := 5 * coefC ^ 3
theorem jetC_one : 1 ≤ jetC :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ coefC_one)

theorem jet_bound (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hB : 0 ≤ B) (hF : Sm F) (hf : Db 3 B (fun _ => 1) F) (u : ℝ)
    (l : List Axis) (hl : l.length ≤ 3) :
    |jet l (fun v u => F (avg (cv d E) v b u)) v u| ≤ jetC * (d⁻¹) ^ l.length * B := by
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have hT : ∀ m, b m ≠ b (m+1) → m ∈ T := fun m hm => by simp [T,hm]
  rw [jet_eq hF hb (cv_smooth hd hE.locInt) hT]
  obtain ⟨hs,he⟩ := expand_size l hl
  have hc := zero_le_one.trans coefC_one
  refine (sum_bound _ _ (B := coefC ^ 3 * (d⁻¹) ^ l.length * B) ?_).trans ?_
  · intro m hm
    obtain ⟨ho,hk⟩ := he m hm
    refine (term_bound hd hb hv hE hT hB hF u m (by omega) (hk.trans hl) hf).trans ?_
    rw [ho]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ coefC_one (hk.trans hl)) (by positivity)) hB
  · exact (mul_le_mul_of_nonneg_right (show ((expand l).length : ℝ) ≤ 5 by exact_mod_cast hs)
      (by positivity : 0 ≤ coefC ^ 3 * (d⁻¹) ^ l.length * B)).trans (le_of_eq (by unfold jetC; ring))

end Bost.An.Cn.Var
