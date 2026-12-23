module

public import Bost.An.Conn.VectorBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace Bost.An.Cn.Var

variable {H Λ : Type*} [Group H] {b : ℤ → H} {T : Finset ℤ} {E : ℝ → ℝ}
  {B d t : ℝ} {F : (H →₀ ℝ) → ℝ} {Y : (H →₀ ℝ) → Λ → ℝ} {v : Path}

def coefCN (n : ℕ) : ℝ := 1+∑ k ∈ Finset.range (n+1), 2*Cmu k

theorem coefCN_one (n : ℕ) : 1 ≤ coefCN n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (Cmu_nonneg k))

theorem coefCN_le {n k : ℕ} (hk : k ≤ n) : 2*Cmu k ≤ coefCN n := by
  unfold coefCN
  exact (Finset.single_le_sum (f := fun i => 2*Cmu i)
    (fun i _ => mul_nonneg (by norm_num) (Cmu_nonneg _))
    (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)

theorem term_bound_general (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) (hB : 0 ≤ B) (hF : Sm F) (u : ℝ)
    (l : Blocks) {q : ℕ} (hl : order l ≤ q) {n : ℕ} (hn : l.length ≤ n) (hf : Db n B (fun _ => 1) F) :
    |term (cv d E) b T l F v u| ≤ coefCN q ^ l.length * (d⁻¹) ^ order l * B := by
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
      have hp (h : H) : |φ h| ≤ coefCN q ^ ls.length * (d⁻¹) ^ order ls * B :=
        ih (hF.Dd _) (by omega) hn (hf.2 h 1)
      have he (i : ℤ) : term (cv d E) b T ls (Dd (jmp b i) F) v u = φ (b i) - φ (b (i+1)) :=
        term_diff hF _ _ _ _ _
      rw [term,List.length_cons,order]
      simp_rw [he]
      have hc : 0 ≤ coefCN q := zero_le_one.trans (coefCN_one q)
      refine (coeff_weight_le hd hb hv hE hT hp l u).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (coefCN_le (show l.length ≤ q by omega)) (by positivity : 0 ≤ (d⁻¹)^l.length))
        (by positivity : 0 ≤ coefCN q ^ ls.length * (d⁻¹) ^ order ls * B)).trans ?_
      rw [pow_succ,pow_add]
      exact le_of_eq (by ring)

theorem insertD_length (a : Axis) (l : Blocks) : (insertD a l).length = l.length+1 := by
  induction l with
  | nil => rfl
  | cons l ls ih => simp [insertD,ih]

theorem insertD_order (a : Axis) (l m : Blocks) (hm : m ∈ insertD a l) :
    order m = order l+1 ∧ m.length ≤ l.length+1 := by
  induction l generalizing m with
  | nil => simp [insertD] at hm; subst m; simp [order]
  | cons l ls ih =>
    simp only [insertD,List.mem_cons,List.mem_map] at hm
    rcases hm with rfl|⟨k,hk,rfl⟩
    · simp [order]; omega
    · obtain ⟨h₁,h₂⟩ := ih k hk
      simp only [order,List.length_cons]
      omega

theorem expand_order_all (l : List Axis) : ∀ m ∈ expand l, order m = l.length ∧ m.length ≤ l.length := by
  induction l with
  | nil => intro m hm; simp [expand] at hm; subst m; simp [order]
  | cons a l ih =>
    intro m hm
    simp only [expand,List.mem_flatMap] at hm
    obtain ⟨k,hk,hm⟩ := hm
    obtain ⟨h₁,h₂⟩ := ih k hk
    obtain ⟨e₁,e₂⟩ := insertD_order a k m hm
    simp only [List.length_cons]
    omega

theorem expand_length_all (l : List Axis) : (expand l).length ≤ l.length.factorial := by
  induction l with
  | nil => simp [expand]
  | cons a l ih =>
    have hbound : ∀ L : List Blocks, (∀ m ∈ L, m.length ≤ l.length) →
        (L.flatMap (insertD a)).length ≤ L.length*(l.length+1) := by
      intro L h
      induction L with
      | nil => simp
      | cons m ms hms =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,insertD_length,Nat.add_mul,one_mul]
        have hm := h m (by simp)
        have ht := hms fun k hk => h k (by simp [hk])
        omega
    rw [expand,List.length_cons,Nat.factorial_succ]
    exact (hbound _ (fun m hm => (expand_order_all l m hm).2)).trans
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ ih)

def jetCN (n : ℕ) : ℝ := (n.factorial:ℝ)*coefCN n^n

theorem jetCN_one (n : ℕ) : 1 ≤ jetCN n :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ (coefCN_one n))

theorem jet_bound_general (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hB : 0 ≤ B) (hF : Sm F) {n : ℕ} (hf : Db n B (fun _ => 1) F) (u : ℝ)
    (l : List Axis) (hl : l.length ≤ n) :
    |jet l (fun v u => F (avg (cv d E) v b u)) v u| ≤ jetCN n * (d⁻¹) ^ l.length * B := by
  let T := hb.toFinset
  have hT : ∀ m, b m ≠ b (m+1) → m ∈ T := fun m hm => hb.mem_toFinset.mpr hm
  rw [jet_eq hF hb (cv_smooth hd hE.locInt) hT]
  refine (sum_bound _ _ (B := coefCN n ^ n * (d⁻¹) ^ l.length * B) ?_).trans ?_
  · intro m hm
    obtain ⟨ho,hk⟩ := expand_order_all l m hm
    refine (term_bound_general hd hb hv hE hT hB hF u m (ho ▸ hl) (hk.trans hl) hf).trans ?_
    rw [ho]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (coefCN_one n) (hk.trans hl)) (by positivity)) hB
  · have h := (expand_length_all l).trans (Nat.factorial_le hl)
    have hcoef : 0 ≤ coefCN n := zero_le_one.trans (coefCN_one n)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h : ((expand l).length:ℝ) ≤ n.factorial)
      (by positivity : 0 ≤ coefCN n ^ n * (d⁻¹) ^ l.length * B)).trans (le_of_eq (by unfold jetCN; ring))

theorem vector_bound_general (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hB : 0 ≤ B) (hY : ∀ o, Sm fun P => Y P o) (hfinite : LF fun o P => Y P o)
    {n : ℕ} (hy : Control n B Y) (u : ℝ) (l : List Axis) (hk : l.length ≤ n) (S : Finset Λ) :
    ∑ o ∈ S, |jet l (fun v u => Y (avg (cv d E) v b u) o) v u| ≤ jetCN n*(d⁻¹)^l.length*B := by
  let g := fun o => jet l (fun v u => Y (avg (cv d E) v b u) o) v u
  let c := fun o => if 0 ≤ g o then (1:ℝ) else -1
  have hc (o : Λ) : |c o| ≤ 1 := by unfold c; split <;> norm_num
  have he (o : Λ) : c o * g o = |g o| := by
    unfold c
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  have h := jet_bound_general hd hb hv hE hB (test_sm hY S c) (test_db hY hfinite hy S hc) u l hk
  rw [test_jet hY hb (cv_smooth hd hE.locInt)] at h
  change |∑ o ∈ S, c o * g o| ≤ _ at h
  simp_rw [he] at h
  exact (le_abs_self _).trans h

end Bost.An.Cn.Var
