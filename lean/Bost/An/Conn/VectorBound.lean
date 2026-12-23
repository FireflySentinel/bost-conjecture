module

public import Bost.An.Conn.JetBound

@[expose] public section

open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Bost.An.Cn.Var
variable {H Λ : Type*} [Group H] {b : ℤ → H} {E : ℝ → ℝ}
  {B d t : ℝ} {F : (H →₀ ℝ) → ℝ} {Y : (H →₀ ℝ) → Λ → ℝ} {v : Path}

omit [Group H] in
theorem has_jet (hF : Sm F) (hb : Tame b) (hc : ContDiff ℝ ∞ E)
    (l : List Axis) (a : Axis) (v : Path) (u : ℝ) :
    Has a (jet l (fun v u => F (avg E v b u))) v u
      (jet (a::l) (fun v u => F (avg E v b u)) v u) := by
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have hT : ∀ m, b m ≠ b (m+1) → m ∈ T := fun m hm => by simp [T,hm]
  rw [jet,jet_eq hF hb hc hT]
  have hd := Has.list (expand l) (f := fun m => term E b T m F)
    (term_deriv hF hb hc hT a v u)
  rw [hd.eq]
  exact hd

def test (S : Finset Λ) (c : Λ → ℝ) (Y : (H →₀ ℝ) → Λ → ℝ) (P : H →₀ ℝ) :=
  ∑ o ∈ S, c o * Y P o

omit [Group H] in
theorem test_sm (hY : ∀ o, Sm fun P => Y P o) (S : Finset Λ) (c : Λ → ℝ) :
    Sm (test S c Y) := Sm.sum (f := fun o P => c o * Y P o) fun o _ => (Sm.const _).mul (hY o)

omit [Group H] in
theorem test_Dd (hY : ∀ o, Sm fun P => Y P o) (S : Finset Λ) (c : Λ → ℝ) (J : H →₀ ℝ) :
    Dd J (test S c Y) = test S c (fun P o => Dd J (fun P => Y P o) P) := by
  funext P
  unfold test
  rw [Dd_sum (f := fun o P => c o * Y P o) (fun o _ => (Sm.const _).mul (hY o))]
  exact Finset.sum_congr rfl fun i _ => by rw [Dd_mul (Sm.const _) (hY i),Dd_const,zero_mul,zero_add]

def Control (n : ℕ) (B : ℝ) (Y : (H →₀ ℝ) → Λ → ℝ) :=
  ∀ P, IsProb P → ∀ js : List (H × H), js.length ≤ n →
    ∑ᶠ o, |dirD Y (js.map fun j => jump j.1 j.2) P o| ≤ B

omit [Group H] in
theorem test_db {n : ℕ} (hY : ∀ o, Sm fun P => Y P o) (hl : LF fun o P => Y P o)
    (hy : Control n B Y) (S : Finset Λ) {c : Λ → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    Db n B (fun _ => 1) (test S c Y) := by
  induction n generalizing Y with
  | zero | succ =>
    have hz (P : H →₀ ℝ) (hp : IsProb P) : |test S c Y P| ≤ B * 1 := by
      classical
      obtain ⟨T,hT⟩ := hl P.support
      have hm : ∑ᶠ o, |Y P o| ≤ B := hy P hp [] (Nat.zero_le _)
      rw [finsum_eq_sum_of_support_subset _ (s := S ∪ T)] at hm
      · rw [mul_one]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hm)
        refine (Finset.sum_le_sum (g := fun i => |Y P i|) (fun i _ => ?_)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => abs_nonneg _))
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hc _)
      · intro i hi
        refine Finset.mem_union_right _ (Classical.byContradiction fun h => hi ?_)
        simp [hT P le_rfl i h]
    first
    | exact hz
    | rename_i n ih
      refine ⟨hz,fun x y => ?_⟩
      rw [test_Dd hY]
      apply ih (fun o => (hY o).Dd _) (hl.Dd _)
      intro P hp js hj
      have hh := hy P hp (js ++ [(x,y)]) (by simp; omega)
      simpa only [List.map_append,List.map_cons,List.map_nil,dirD_append] using hh

omit [Group H] in
theorem test_jet (hY : ∀ o, Sm fun P => Y P o) (hb : Tame b) (hc : ContDiff ℝ ∞ E)
    (l : List Axis) (S : Finset Λ) (c : Λ → ℝ) :
    jet l (fun v u => test S c Y (avg E v b u)) =
      fun v u => ∑ o ∈ S, c o * jet l (fun v u => Y (avg E v b u) o) v u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [jet,ih]
    funext v u
    refine Has.eq (Has.sum (f := fun o v u => c o * jet l (fun v u => Y (avg E v b u) o) v u)
      (fun o _ => ?_))
    exact HasDerivAt.const_mul (c o) (has_jet (hY o) hb hc l a v u)

theorem vector_bound (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (hE : Dist E t)
    (hB : 0 ≤ B) (hY : ∀ o, Sm fun P => Y P o) (hl : LF fun o P => Y P o)
    (hy : Control 3 B Y) (u : ℝ) (l : List Axis) (hk : l.length ≤ 3) (S : Finset Λ) :
    ∑ o ∈ S, |jet l (fun v u => Y (avg (cv d E) v b u) o) v u| ≤ jetC * (d⁻¹)^l.length * B := by
  let g := fun o => jet l (fun v u => Y (avg (cv d E) v b u) o) v u
  let c := fun o => if 0 ≤ g o then (1:ℝ) else -1
  have hc (o : Λ) : |c o| ≤ 1 := by unfold c; split <;> norm_num
  have he (o : Λ) : c o * g o = |g o| := by
    unfold c
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  have h := jet_bound hd hb hv hE hB (test_sm hY S c) (test_db hY hl hy S hc) u l hk
  rw [test_jet hY hb (cv_smooth hd hE.locInt)] at h
  change |∑ o ∈ S, c o * g o| ≤ _ at h
  simp_rw [he] at h
  exact (le_abs_self _).trans h

end Bost.An.Cn.Var
