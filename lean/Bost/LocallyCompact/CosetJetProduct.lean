module

public import Bost.An.Conn.JetBound

@[expose] public section

noncomputable section
open scoped Pointwise

namespace Bost.LocallyCompact

open Bost.An

def derivativeSplits {A : Type*} : List A → List (List A × List A)
  | [] => [([],[])]
  | j::J => (derivativeSplits J).map (fun d => (j::d.1,d.2)) ++
      (derivativeSplits J).map (fun d => (d.1,j::d.2))

theorem length_derivativeSplits {A : Type*} (J : List A) : (derivativeSplits J).length = 2^J.length := by
  induction J with
  | nil => rfl
  | cons j J h => simp only [derivativeSplits,List.length_append,List.length_map,List.length_cons,h,pow_succ]; ring

theorem derivativeSplits_sublist {A : Type*} (J : List A) (d : List A × List A) (hd : d ∈ derivativeSplits J) :
    d.1.Sublist J ∧ d.2.Sublist J := by
  induction J generalizing d with
  | nil =>
    have h : d = ([],[]) := by simpa [derivativeSplits] using hd
    subst d
    exact ⟨List.Sublist.slnil,List.Sublist.slnil⟩
  | cons j J ih =>
    simp only [derivativeSplits,List.mem_append,List.mem_map] at hd
    rcases hd with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact ⟨(ih a ha).1.cons_cons j,(ih a ha).2.cons j⟩
    · exact ⟨(ih a ha).1.cons j,(ih a ha).2.cons_cons j⟩

variable {G : Type*} [Group G] {X Y : Type*}

omit [Group G] in
theorem dirD_congr_coord (f : (G →₀ ℝ) → X → ℝ) (g : (G →₀ ℝ) → Y → ℝ)
    (J : List (G →₀ ℝ)) (P : G →₀ ℝ) (i : X) (j : Y) (h : ∀ P, f P i = g P j) :
    dirD f J P i = dirD g J P j := by
  induction J generalizing P with
  | nil => exact h P
  | cons j J ih => simp only [dirD,ih]

omit [Group G] in
theorem lf_dirD (f : (G →₀ ℝ) → X → ℝ) (hf : LF fun i P => f P i) (J : List (G →₀ ℝ)) :
    LF fun i P => dirD f J P i := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact ih.Dd j

omit [Group G] in
theorem sm_dirD (f : (G →₀ ℝ) → X → ℝ) (hf : ∀ i, Sm (fun P => f P i))
    (J : List (G →₀ ℝ)) (i : X) : Sm (fun P => dirD f J P i) := by
  induction J with
  | nil => exact hf i
  | cons j J ih => exact ih.Dd j

private theorem deriv_list_sum {A : Type*} (S : List A) (f d : A → ℝ → ℝ)
    (hf : ∀ i ∈ S, HasDerivAt (f i) (d i 0) 0) :
    HasDerivAt (fun t => (S.map fun i => f i t).sum) ((S.map fun i => d i 0).sum) 0 := by
  induction S with
  | nil => simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  | cons i S ih =>
    exact (hf i (List.mem_cons_self ..)).add (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)))

omit [Group G] in
theorem dirD_mul_of_splits (f : (G →₀ ℝ) → X → ℝ) (g : (G →₀ ℝ) → Y → ℝ)
    (hf : ∀ i, Sm (fun P => f P i)) (hg : ∀ i, Sm (fun P => g P i))
    (J : List (G →₀ ℝ)) (P : G →₀ ℝ) (i : X) (j : Y) :
    dirD (fun P (a : X × Y) => f P a.1*g P a.2) J P (i,j) =
      ((derivativeSplits J).map fun d => dirD f d.1 P i * dirD g d.2 P j).sum := by
  induction J generalizing P with
  | nil => simp [dirD,derivativeSplits]
  | cons u J ih =>
    simp only [dirD,ih]
    have hterm (a : List (G →₀ ℝ) × List (G →₀ ℝ)) :
        HasDerivAt (fun t : ℝ => dirD f a.1 (P+t • u) i*dirD g a.2 (P+t • u) j)
          (dirD f (u::a.1) P i*dirD g a.2 P j+dirD f a.1 P i*dirD g (u::a.2) P j) 0 := by
      have hd := ((sm_dirD f hf a.1 i).hasDerivAt P u).mul ((sm_dirD g hg a.2 j).hasDerivAt P u)
      change HasDerivAt (fun t : ℝ => dirD f a.1 (P+t • u) i * dirD g a.2 (P+t • u) j) _ 0 at hd
      simpa only [dirD,Dd,zero_smul,add_zero] using hd
    have h := deriv_list_sum (derivativeSplits J) _
      (fun a _ => dirD f (u::a.1) P i*dirD g a.2 P j+dirD f a.1 P i*dirD g (u::a.2) P j)
      (fun a _ => hterm a)
    rw [h.deriv,derivativeSplits,List.map_append,List.sum_append,List.map_map,List.map_map]
    exact List.sum_map_add

omit [Group G] in
theorem abs_dirD_mul_le (f : (G →₀ ℝ) → X → ℝ) (g : (G →₀ ℝ) → Y → ℝ)
    (hf : ∀ i, Sm (fun P => f P i)) (hg : ∀ i, Sm (fun P => g P i))
    (J : List (G →₀ ℝ)) (P : G →₀ ℝ) (i : X) (j : Y) {A B : ℝ}
    (hA : 0 ≤ A)
    (ha : ∀ K : List (G →₀ ℝ), K.Sublist J → |dirD f K P i| ≤ A)
    (hb : ∀ K : List (G →₀ ℝ), K.Sublist J → |dirD g K P j| ≤ B*g P j) :
    |dirD (fun P (a : X × Y) => f P a.1*g P a.2) J P (i,j)| ≤ (2:ℝ)^J.length*A*B*g P j := by
  rw [dirD_mul_of_splits f g hf hg J P i j]
  have h (d : List (G →₀ ℝ) × List (G →₀ ℝ)) (hd : d ∈ derivativeSplits J) :
      |dirD f d.1 P i*dirD g d.2 P j| ≤ A*(B*g P j) := by
    obtain ⟨h₁,h₂⟩ := derivativeSplits_sublist J d hd
    rw [abs_mul]
    exact mul_le_mul (ha _ h₁) (hb _ h₂) (abs_nonneg _) hA
  have hsum := Cn.Var.sum_bound (derivativeSplits J) (fun d => dirD f d.1 P i*dirD g d.2 P j) h
  rw [length_derivativeSplits,Nat.cast_pow,Nat.cast_ofNat] at hsum
  exact hsum.trans_eq (by ring)

private theorem sum_abs_list_le {I : Type*} (T : Finset I) {D : Type*} (S : List D)
    (u : D → I → ℝ) {B : ℝ} (hB : ∀ a ∈ S, (∑ i ∈ T, |u a i|) ≤ B) :
    (∑ i ∈ T, |(S.map fun a => u a i).sum|) ≤ S.length*B := by
  induction S with
  | nil => simp
  | cons a S ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    refine (Finset.sum_le_sum (fun i _ => abs_add_le (u a i) _)).trans ?_
    rw [Finset.sum_add_distrib,add_mul,one_mul,add_comm]
    exact add_le_add (ih fun b hb => hB b (List.mem_cons_of_mem _ hb)) (hB a (List.mem_cons_self ..))

omit [Group G] in
theorem sum_abs_dirD_fiber_mul_le (f : (G →₀ ℝ) → X → ℝ) (g : (G →₀ ℝ) → X × Y → ℝ)
    (hf : ∀ i, Sm (fun P => f P i)) (hg : ∀ i, Sm (fun P => g P i))
    (J : List (G →₀ ℝ)) (P : G →₀ ℝ) (T : Finset X) (U : Finset Y) {A B : ℝ}
    (hB : 0 ≤ B) (h₀ : ∀ x, (∑ y ∈ U, g P (x,y)) ≤ 1)
    (ha : ∀ K : List (G →₀ ℝ), K.Sublist J → (∑ x ∈ T, |dirD f K P x|) ≤ A)
    (hb : ∀ K : List (G →₀ ℝ), K.Sublist J → ∀ xy, |dirD g K P xy| ≤ B*g P xy) :
    (∑ xy ∈ T.product U, |dirD (fun P (xy : X × Y) => f P xy.1*g P xy) J P xy|) ≤
      (2:ℝ)^J.length*A*B := by
  have hpoint (xy : X × Y) : dirD (fun P (xy : X × Y) => f P xy.1*g P xy) J P xy =
      ((derivativeSplits J).map fun d => dirD f d.1 P xy.1*dirD g d.2 P xy).sum :=
    (dirD_congr_coord _ _ J P xy (xy.1,xy) (fun _ => rfl)).trans
      (dirD_mul_of_splits f g hf hg J P xy.1 xy)
  simp_rw [hpoint]
  have hs := sum_abs_list_le (T.product U) (derivativeSplits J)
    (fun d xy => dirD f d.1 P xy.1*dirD g d.2 P xy) (B := A*B) ?_
  · rw [length_derivativeSplits,Nat.cast_pow,Nat.cast_ofNat] at hs
    exact hs.trans_eq (by ring)
  · intro d hd
    obtain ⟨h₁,h₂⟩ := derivativeSplits_sublist J d hd
    change (∑ i ∈ T ×ˢ U, |dirD f d.1 P i.1 * dirD g d.2 P i|) ≤ A * B
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum (g := fun x => |dirD f d.1 P x| * B) (fun x _ => ?_)).trans ?_
    · simp only [abs_mul]
      refine (Finset.sum_le_sum (g := fun y => (|dirD f d.1 P x| * B)*g P (x,y)) (fun y _ => ?_)).trans ?_
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb _ h₂ _) (abs_nonneg _)
      · rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hB) (h₀ x)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (ha _ h₁) hB

end Bost.LocallyCompact
