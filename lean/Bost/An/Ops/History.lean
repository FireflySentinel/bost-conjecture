import Bost.An.Ops.Paths

/-! # Absolute coordinates on histories -/

noncomputable section
open Function Filter Topology
namespace Bost.An.Ops
variable {H : Type} [Group H]

structure History (H : Type) where
  b : ℤ → H
  tame : Tame b
  tail : ∀ i, 0 ≤ i → b i = b 0

namespace History
variable (x : History H) (g : H)

def extend (i : ℤ) := if i ≤ 0 then x.b i else g

omit [Group H] in
theorem tame_extend : Tame (x.extend g) := by
  apply (x.tame.insert 0).subset
  intro i hi
  by_cases h : i = 0
  · exact Or.inl h
  right
  by_cases hi' : i < 0
  · simpa [extend,hi'.le,hi'] using hi
  · simp [extend,show ¬i ≤ 0 by omega,hi'] at hi

def next : History H where
  b i := x.extend g (i+1)
  tame := (x.tame_extend g).preimage (add_left_injective 1).injOn
  tail i hi := by simp [extend, show ¬ i+1 ≤ 0 by omega]

end History

structure Ordered (v : ℤ → ℝ) : Prop where
  inc : ∀ i, i ≤ 0 → v (i-1) < v i
  past : ∃ i, i ≤ 0 ∧ v i < v 0 - 1

namespace Ordered
variable {v : ℤ → ℝ} (h : Ordered v)
include h

theorem advance {t : ℝ} (ht : v 0 < t) :
    Ordered (update v 1 t ∘ Gr.Reidx.shift 1) := by
  constructor
  · intro i hi
    change update v 1 t (i-1+1) < update v 1 t (i+1)
    rw [sub_add_cancel, update_of_ne (by omega : i ≠ 1)]
    by_cases he : i = 0
    · simpa [he] using ht
    · rw [update_of_ne (by omega : i+1 ≠ 1)]
      simpa using h.inc (i+1) (by omega)
  · obtain ⟨j,hj,hv⟩ := h.past
    refine ⟨j-1,by omega,?_⟩
    change update v 1 t (j-1+1) < update v 1 t (0+1) - 1
    rw [sub_add_cancel,update_of_ne (by omega : j ≠ 1),zero_add,update_self]
    linarith

theorem mono : Monotone (fun i : ℤ => v (min i 0)) := by
  apply monotone_int_of_le_succ
  intro i
  by_cases h' : i < 0
  · rw [min_eq_left h'.le,min_eq_left (by omega : i+1 ≤ 0)]
    simpa using (h.inc (i+1) (by omega)).le
  · rw [min_eq_right (by omega : 0 ≤ i),min_eq_right (by omega : 0 ≤ i+1)]

theorem perturb (i : ℤ) (hi : i ≤ 0) :
    ∀ᶠ t in 𝓝 (v i), Ordered (update v i t) := by
  have hc (k : ℤ) : Continuous (fun t => update v i t k) := by
    by_cases hk : k = i <;> simp [hk] <;> fun_prop
  have hs (k : ℤ) (hk : k ≤ 0) :
      ∀ᶠ t in 𝓝 (v i), update v i t (k-1) < update v i t k :=
    (isOpen_lt (hc _) (hc _)).eventually_mem (by simpa using h.inc k hk)
  have hu : ∀ᶠ t in 𝓝 (v i), i+1 ≤ 0 → update v i t (i+1-1) < update v i t (i+1) := by
    by_cases hl : i+1 ≤ 0
    · exact (hs _ hl).mono fun _ h' _ => h'
    · simp [hl]
  obtain ⟨j,hj,hv⟩ := h.past
  have hp : ∀ᶠ t in 𝓝 (v i), update v i t j < update v i t 0 - 1 :=
    (isOpen_lt (hc j) ((hc 0).sub continuous_const)).eventually_mem (by simpa using hv)
  filter_upwards [hs _ hi,hu,hp] with t ht hu hp
  refine ⟨fun k hk => ?_,j,hj,hp⟩
  by_cases he : k = i
  · exact he.symm ▸ ht
  by_cases he' : k = i+1
  · subst k; exact hu hk
  rw [update_of_ne (by omega : k-1 ≠ i),update_of_ne he]
  exact h.inc _ hk

theorem coeff (C : Conn H) (x : History H) (g : H) (i : ℤ) :
    C.a v (x.extend g) (v 0) i = C.a v x.b (v 0) i := by
  let w := fun k : ℤ => v (min k 0)
  have hw : Monotone w := h.mono
  have hw0 : w 0 = v 0 := by simp [w]
  rw [C.irrel v w (x.extend g) _ i (by
    intro k hk
    by_cases hk' : k ≤ 0
    · simp [w,hk']
    · simp [History.extend,hk',show ¬ k+1 ≤ 0 by omega] at hk),
    C.irrel v w x.b _ i (by
      intro k hk
      by_cases hk' : k ≤ 0
      · simp [w,hk']
      · exact (hk ((x.tail k (by omega)).trans (x.tail (k+1) (by omega)).symm)).elim)]
  obtain ⟨j,hj,hv⟩ := h.past
  have hwj : w j ≤ v 0 - 7 / 8 := by simp only [w,min_eq_left hj]; linarith
  by_cases hi : w i ∈ Set.Ioo (v 0 - 7 / 8) (v 0 - 1 / 8)
  · have hji := lt_of_not_ge (fun h' : i ≤ j => hi.1.not_ge ((hw h').trans hwj))
    have hi0 : i < 0 := lt_of_not_ge fun h' => hi.2.not_ge (by linarith [hw h'])
    exact C.loc w w _ _ _ j 0 (x.tame_extend g) x.tame hw hw hwj hwj
      (by linarith) (by linarith) (fun _ _ _ => rfl)
      (fun k _ hk => by simp [History.extend,hk]) i hji hi0
  rw [C.window _ _ _ _ (x.tame_extend g) hw hi,C.window _ _ _ _ x.tame hw hi]

theorem form (C : Conn H) (x : History H) (g : H) :
    C.form (x.extend g) 0 v = C.form x.b 0 v := by
  have ha := funext (h.coeff C x g)
  unfold Conn.form
  congr 1
  funext i
  simp only [Conn.endpoint,Conn.theta,ha]

end Ordered
end Bost.An.Ops
