module

public import Bost.Index.RemaindersStokes
public import Bost.Index.ConcatBounds

@[expose] public section

noncomputable section
open MeasureTheory Function Set Filter Topology
open scoped Interval

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.Index.Concat

section Lifts

theorem degen_lifts_lt (k : ℤ) {I : Finset ℤ} (hi : ∀ i ∈ I, i < k) :
    (Reidx.degen k).lifts I = if k - 1 ∈ I then {I, insert k (I.erase (k - 1))} else {I} := by
  let π := Reidx.degen k
  have he (i : ℤ) (h : i < k) : π i = i := by simp [π, Reidx.degen_apply, h]
  have ha (K : Finset ℤ) (h : ∀ i ∈ K, i < k) : K.image π = K := by
    rw [Finset.image_congr (g := id) (fun i e => he i (h i e)), Finset.image_id]
  have hl : I ∈ π.lifts I := Reidx.mem_lifts.mpr ⟨rfl, ha I hi⟩
  have hp : π k = k - 1 := by simp [π, Reidx.degen_apply]
  have hn : k ∉ I := fun e => lt_irrefl _ (hi _ e)
  have hb : k - 1 ∈ I → insert k (I.erase (k - 1)) ∈ π.lifts I := by
    intro h
    rw [Reidx.mem_lifts, Finset.image_insert, ha _ (fun i e => hi _ (Finset.mem_of_mem_erase e)),
      hp, Finset.insert_erase h, Finset.card_insert_of_notMem (by simp [hn]),
      Finset.card_erase_of_mem h, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨k - 1, h⟩)]
    exact ⟨rfl, rfl⟩
  ext J
  change J ∈ π.lifts I ↔ _
  constructor
  · intro hj
    obtain ⟨hc, hm⟩ := Reidx.mem_lifts.mp hj
    have hj' (i : ℤ) (h : i ∈ J) : i ≤ k := by
      have h' : π i < k := hi _ (by rw [← hm]; exact Finset.mem_image_of_mem _ h)
      simp only [π, Reidx.degen_apply] at h'
      split at h' <;> omega
    by_cases h : k ∈ J
    · have hz : k - 1 ∈ I := by rw [← hm, ← hp]; exact Finset.mem_image_of_mem _ h
      simp only [hz, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      right
      have h0 : k - 1 ∉ J := by
        intro e
        have : k - 1 = k :=
          Reidx.injOn_of_mem_lifts hj e h ((he (k - 1) (by omega)).trans hp.symm)
        omega
      have e : insert (k - 1) (J.erase k) = I := by
        have ht (i : ℤ) (e : i ∈ J.erase k) : i < k := by
          obtain ⟨hne, hh⟩ := Finset.mem_erase.mp e
          have := hj' i hh
          omega
        rw [← ha _ ht, ← hp, ← Finset.image_insert, Finset.insert_erase h, hm]
      rw [← e, Finset.erase_insert (by simp [h0]), Finset.insert_erase h]
    have ht (i : ℤ) (e : i ∈ J) : i < k := by
      have := hj' i e
      have : i ≠ k := fun he => h (he ▸ e)
      omega
    rw [ha _ ht] at hm
    subst J
    split <;> simp
  split
  · rename_i h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hl
    exact hb h
  simpa using fun h : J = I => h.symm ▸ hl

theorem lifts_insert (π : Reidx) {j j' : ℤ} (hj : ∀ i, π i = j ↔ i = j') {K : Finset ℤ}
    (hK : j ∉ K) : π.lifts (insert j K) = (π.lifts K).image (insert j') := by
  ext I
  simp only [Finset.mem_image, Reidx.mem_lifts]
  constructor
  · rintro ⟨hc, hi⟩
    have hj'I : j' ∈ I := by
      have : j ∈ I.image π := by rw [hi]; exact Finset.mem_insert_self _ _
      obtain ⟨i, hiI, hie⟩ := Finset.mem_image.1 this
      rwa [← (hj i).1 hie]
    refine ⟨I.erase j', ⟨?_, ?_⟩, Finset.insert_erase hj'I⟩
    · rw [Finset.card_erase_of_mem hj'I, hc, Finset.card_insert_of_notMem hK]; rfl
    · have hsub : (I.erase j').image π ⊆ K := by
        intro x hx
        obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hne, hiI⟩ := Finset.mem_erase.1 hi'
        have hm : π i ∈ insert j K := by rw [← hi]; exact Finset.mem_image_of_mem _ hiI
        rcases Finset.mem_insert.1 hm with h | h
        · exact absurd ((hj i).1 h) hne
        · exact h
      have hinj : Set.InjOn π ↑(I.erase j') :=
        (Reidx.injOn_of_mem_lifts (Reidx.mem_lifts.2 ⟨hc, hi⟩)).mono
          (Finset.coe_subset.2 (Finset.erase_subset _ _))
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hj'I, hc,
        Finset.card_insert_of_notMem hK, Nat.add_sub_cancel]
  · rintro ⟨I₀, ⟨hc, hi⟩, rfl⟩
    have hn : j' ∉ I₀ := by
      intro h
      apply hK
      rw [← hi]
      exact Finset.mem_image.2 ⟨j', h, (hj j').2 rfl⟩
    refine ⟨by rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hK, hc], ?_⟩
    rw [Finset.image_insert, hi, (hj j').2 rfl]

theorem not_mem_of_mem_lifts {π : Reidx} {j j' : ℤ} (hj : ∀ i, π i = j ↔ i = j') {K I : Finset ℤ}
    (hK : j ∉ K) (hI : I ∈ π.lifts K) : j' ∉ I := by
  intro h
  apply hK
  rw [← (Reidx.mem_lifts.1 hI).2]
  exact Finset.mem_image.2 ⟨j', h, (hj j').2 rfl⟩

variable {A : Type*} [Ring A]

theorem push_degen_lt (k : ℤ) (X : Gr A) {I : Finset ℤ} (hi : ∀ i ∈ I, i < k) :
    push (Reidx.degen k) X I = X I + if k - 1 ∈ I then X (insert k (I.erase (k - 1))) else 0 := by
  rw [push_apply, degen_lifts_lt k hi]
  by_cases h : k - 1 ∈ I
  · have hne : I ≠ insert k (I.erase (k - 1)) := by
      intro e
      have : k ∈ I := by rw [e]; exact Finset.mem_insert_self _ _
      exact lt_irrefl _ (hi _ this)
    simp only [h, ↓reduceIte]
    rw [Finset.sum_pair hne]
  · simp only [h, ↓reduceIte, Finset.sum_singleton, add_zero]

theorem push_insert_lifts (π : Reidx) {j j' : ℤ} (hj : ∀ i, π i = j ↔ i = j') (X : Gr A)
    {K : Finset ℤ} (hK : j ∉ K) :
    push π X (insert j K) = ∑ I ∈ π.lifts K, X (insert j' I) := by
  rw [push_apply, lifts_insert π hj hK, Finset.sum_image]
  intro a ha b hb hab
  have ha' := not_mem_of_mem_lifts hj hK ha
  have hb' := not_mem_of_mem_lifts hj hK hb
  rw [← Finset.erase_insert ha', ← Finset.erase_insert hb']
  exact congrArg (fun s => Finset.erase s j') hab

end Lifts

section Simplex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def LowEq (n : ℤ) (F : (ℤ → ℝ) → Gr A) : Prop := ∀ w w', (∀ i ≤ n, w i = w' i) → F w = F w'

omit [CompleteSpace A] in
theorem lowEq_step {U : ℝ} {m : ℕ} {F : (ℤ → ℝ) → Gr A} (h : LowEq ((m + 1 : ℕ) : ℤ) F) :
    LowEq (m : ℤ) (step U m F) := by
  intro w w' hw
  ext J
  change (∫ t in w (m : ℤ)..U, F (update w ((m + 1 : ℕ) : ℤ) t) (insert ((m + 1 : ℕ) : ℤ) J)) =
    ∫ t in w' (m : ℤ)..U, F (update w' ((m + 1 : ℕ) : ℤ) t) (insert ((m + 1 : ℕ) : ℤ) J)
  rw [hw m le_rfl]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [h _ (update w' ((m + 1 : ℕ) : ℤ) t)]
  intro i hi
  by_cases e : i = ((m + 1 : ℕ) : ℤ)
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e]
    exact hw i (by push_cast at hi e; omega)

theorem gcd_fiberM_nat {k j : ℤ} (hkj : k ≠ j) (B : ℝ) (n : ℕ) {F : (ℤ → ℝ) → Gr A}
    (hF : GCD n F) : GCD n (fiberM k j B F) := by
  intro J S v
  let u : (S → ℝ) → ℤ → ℝ := fun x => updateFinset v S x
  have hu (i : ℤ) : ContDiff ℝ n fun x => u x i := contDiff_updateFinset_apply S v i
  let γ : (S → ℝ) × ℝ → ℤ → ℝ := fun p => update (u p.1) j (u p.1 k + (B - u p.1 k) * p.2)
  have hγ : ContDiff ℝ n fun p : (S → ℝ) × ℝ => F (γ p) (insert j J) := by
    refine (hF (insert j J)).contDiff_comp (γ := γ) (insert j S) v ?_ ?_
    · intro p i hi
      simp only [Finset.mem_insert, not_or] at hi
      simp only [γ, update_of_ne hi.1, u, updateFinset, hi.2, dite_false]
    · intro i _
      by_cases hi : i = j
      · subst hi
        simp only [γ, update_self]
        exact ((hu k).comp contDiff_fst).add
          ((contDiff_const.sub ((hu k).comp contDiff_fst)).mul contDiff_snd)
      · simp only [γ, update_of_ne hi]
        exact (hu i).comp contDiff_fst
  have hi := OAI.ScalarConductivity.contDiff_compact_integral_nat (μ := volume) n hγ
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have he (x : S → ℝ) : fiberM k j B F (u x) J =
      (B - u x k) • ∫ s in Set.Icc (0 : ℝ) 1, F (γ (x, s)) (insert j J) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t => F (update (u x) j t) (insert j J)) (B - u x k) (u x k)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
    simp only [γ]
    rw [h]
    rfl
  change ContDiff ℝ n (fun x => fiberM k j B F (u x) J)
  rw [funext he]
  exact (contDiff_const.sub (hu k)).smul hi

theorem gcd1_step (U : ℝ) (m : ℕ) {F : (ℤ → ℝ) → Gr A} (hF : GCD 1 F) : GCD 1 (step U m F) := by
  have h : GCD ((1 : ℕ) : WithTop ℕ∞) (fiberM (m : ℤ) ((m + 1 : ℕ) : ℤ) U F) :=
    gcd_fiberM_nat (by push_cast; omega) U 1 (by rw [Nat.cast_one]; exact hF)
  rw [Nat.cast_one] at h
  exact h

theorem gcd1_simplexRaw (U : ℝ) : ∀ (m : ℕ) {F : (ℤ → ℝ) → Gr A}, GCD 1 F →
    GCD 1 (simplexRaw U m F)
  | 0, _, hF => hF
  | m + 1, _, hF => gcd1_simplexRaw U m (gcd1_step U m hF)

omit [CompleteSpace A] in
theorem simplexRaw_add' (U : ℝ) : ∀ (m : ℕ) {F₁ F₂ : (ℤ → ℝ) → Gr A}, GCD 0 F₁ → GCD 0 F₂ →
    ∀ v, simplexRaw U m (fun w => F₁ w + F₂ w) v = simplexRaw U m F₁ v + simplexRaw U m F₂ v
  | 0, _, _, _, _, _ => rfl
  | m + 1, F₁, F₂, h₁, h₂, v => by
    have hs : step U m (fun w => F₁ w + F₂ w) = fun w => step U m F₁ w + step U m F₂ w := by
      funext w
      ext J
      simp only [step, Gr.mk_apply, Gr.add_apply]
      exact intervalIntegral.integral_add
        ((continuous_update (h₁ _) _ _).intervalIntegrable _ _)
        ((continuous_update (h₂ _) _ _).intervalIntegrable _ _)
    show simplexRaw U m (step U m (fun w => F₁ w + F₂ w)) v =
      simplexRaw U m (step U m F₁) v + simplexRaw U m (step U m F₂) v
    rw [hs, simplexRaw_add' U m (gcd_step h₁ U m) (gcd_step h₂ U m)]

omit [CompleteSpace A] in
theorem simplexRaw_congr_chain {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U) {I : Finset ℤ}
    (hI : ∀ i ∈ I, i ≤ 0) : ∀ (m : ℕ) (F₁ F₂ : (ℤ → ℝ) → Gr A),
      (∀ w K, Chain m v w → w m ≤ U → (∀ i ∈ K, i ≤ (m : ℤ)) → F₁ w K = F₂ w K) →
      simplexRaw U m F₁ v I = simplexRaw U m F₂ v I
  | 0, _, _, h => h v I ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      (by simpa using hv) (by simpa using hI)
  | m + 1, F₁, F₂, h => by
    show simplexRaw U m (step U m F₁) v I = simplexRaw U m (step U m F₂) v I
    refine simplexRaw_congr_chain hv hI m _ _ fun w K hw hwU hK => ?_
    simp only [step, Gr.mk_apply]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hwU] at ht
    refine h _ _ (hw.update ht.1) (by rw [update_self]; exact ht.2) fun i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_rfl
    · have := hK i hi; push_cast; omega

omit [CompleteSpace A] in
theorem simplexRaw_congr_strict {U : ℝ} {v : ℤ → ℝ} (hv : v 0 < U) {I : Finset ℤ}
    (hI : ∀ i ∈ I, i ≤ 0) : ∀ (m : ℕ) (F₁ F₂ : (ℤ → ℝ) → Gr A),
      (∀ w K, Chain m v w → (∀ i : ℕ, i < m → w i < w ((i + 1 : ℕ) : ℤ)) → w m < U →
        (∀ i ∈ K, i ≤ (m : ℤ)) → F₁ w K = F₂ w K) →
      simplexRaw U m F₁ v I = simplexRaw U m F₂ v I
  | 0, _, _, h => h v I ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (by simpa using hv) (by simpa using hI)
  | m + 1, F₁, F₂, h => by
    show simplexRaw U m (step U m F₁) v I = simplexRaw U m (step U m F₂) v I
    refine simplexRaw_congr_strict hv hI m _ _ fun w K hw hs hwU hK => ?_
    simp only [step, Gr.mk_apply]
    rw [intervalIntegral.integral_of_le hwU.le, intervalIntegral.integral_of_le hwU.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    refine h _ _ (hw.update ht.1.le) (fun i hi => ?_) (by rw [update_self]; exact ht.2)
      fun i hi => ?_
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [update_of_ne (by push_cast; omega), update_of_ne (by push_cast; omega)]
        exact hs i hi
      · rw [update_of_ne (by push_cast; omega), update_self]
        exact ht.1
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · have := hK i hi; push_cast; omega

theorem d_step (U : ℝ) (m : ℕ) {F : (ℤ → ℝ) → Gr A} (hF : GCD 1 F)
    (hlow : LowEq ((m + 1 : ℕ) : ℤ) F) {w : ℤ → ℝ} (hw : w m ≤ U) {K : Finset ℤ}
    (hK : ∀ i ∈ K, i ≤ (m : ℤ)) :
    d (step U m F) w K = step U m (d F) w K + (-1 : ℤ) ^ K.card •
      (pull (Reidx.degen ((m + 1 : ℕ) : ℤ)) F w K - F (update w ((m + 1 : ℕ) : ℤ) U) K) := by
  have hKj : ∀ i ∈ K, i < ((m + 1 : ℕ) : ℤ) := fun i hi => by
    have := hK i hi; push_cast; omega
  have hst := fiberM_stokes (k := (m : ℤ)) (j := ((m + 1 : ℕ) : ℤ)) (B := U)
    (by push_cast; omega) hF hw hKj
  have hj1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  have hpull : pull (Reidx.degen ((m + 1 : ℕ) : ℤ)) F w =
      push (Reidx.degen ((m + 1 : ℕ) : ℤ)) (F (update w ((m + 1 : ℕ) : ℤ) (w m))) := by
    unfold pull
    congr 1
    apply hlow
    intro i hi
    simp only [comp_apply, Reidx.degen_apply, update_apply]
    by_cases h1 : i < ((m + 1 : ℕ) : ℤ)
    · have h2 : i ≠ ((m + 1 : ℕ) : ℤ) := by omega
      simp only [h1, h2, ↓reduceIte]
    · have h2 : i = ((m + 1 : ℕ) : ℤ) := by omega
      subst h2
      simp only [lt_self_iff_false, ↓reduceIte]
      rw [hj1]
  change d (fiberM (m : ℤ) ((m + 1 : ℕ) : ℤ) U F) w K =
    fiberM (m : ℤ) ((m + 1 : ℕ) : ℤ) U (d F) w K + _
  rw [eq_add_of_sub_eq hst, hpull, push_degen_lt _ _ hKj, hj1]
  by_cases hm : (m : ℤ) ∈ K
  · have hf : K.filter (· < (m : ℤ)) = K.erase m := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, by have := hK x h2; omega⟩
    have hc : 0 < K.card := Finset.card_pos.mpr ⟨_, hm⟩
    simp only [hm, ↓reduceIte, hf, Finset.card_erase_of_mem hm]
    have hp : ((-1 : ℤ) ^ K.card) = -(-1) ^ (K.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ]
      ring
    rw [hp]
    simp only [smul_sub, smul_add, neg_smul]
    abel
  · simp only [hm, ↓reduceIte, add_zero, sub_zero]
    abel

omit [CompleteSpace A] in
theorem pull_degen_step (U : ℝ) {m : ℕ} {k : ℤ} (hk : k ≤ ((m + 1 : ℕ) : ℤ))
    {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) (w : ℤ → ℝ) {K : Finset ℤ}
    (hK : ((m + 1 : ℕ) : ℤ) ∉ K) :
    pull (Reidx.degen k) (step U (m + 1) F) w K = step U m (pull (Reidx.degen k) F) w K := by
  have hj : ∀ i, Reidx.degen k i = ((m + 1 : ℕ) : ℤ) ↔ i = ((m + 1 + 1 : ℕ) : ℤ) := by
    intro i
    simp only [Reidx.degen_apply]
    push_cast
    split_ifs <;> omega
  have hw : (w ∘ Reidx.degen k) ((m + 1 : ℕ) : ℤ) = w (m : ℤ) := by
    simp only [comp_apply, Reidx.degen_apply]
    have hk' : ¬ (((m + 1 : ℕ) : ℤ) < k) := by push_cast at hk ⊢; omega
    simp only [hk', ↓reduceIte]
    congr 1
    push_cast
    ring
  have hu (t : ℝ) : update (w ∘ Reidx.degen k) ((m + 1 + 1 : ℕ) : ℤ) t =
      update w ((m + 1 : ℕ) : ℤ) t ∘ Reidx.degen k := by
    funext i
    simp only [comp_apply, update_apply, hj i]
  have hpi (t : ℝ) : push (Reidx.degen k) (F (update w ((m + 1 : ℕ) : ℤ) t ∘ Reidx.degen k))
      (insert ((m + 1 : ℕ) : ℤ) K) = ∑ I ∈ (Reidx.degen k).lifts K,
        F (update w ((m + 1 : ℕ) : ℤ) t ∘ Reidx.degen k) (insert ((m + 1 + 1 : ℕ) : ℤ) I) :=
    push_insert_lifts _ hj _ hK
  show ∑ I ∈ (Reidx.degen k).lifts K, ∫ t in (w ∘ Reidx.degen k) ((m + 1 : ℕ) : ℤ)..U,
      F (update (w ∘ Reidx.degen k) ((m + 1 + 1 : ℕ) : ℤ) t) (insert ((m + 1 + 1 : ℕ) : ℤ) I) =
    ∫ t in w (m : ℤ)..U, push (Reidx.degen k) (F (update w ((m + 1 : ℕ) : ℤ) t ∘ Reidx.degen k))
      (insert ((m + 1 : ℕ) : ℤ) K)
  simp only [hpi]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun I _ => ?_
    rw [hw]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hu t]
  · intro I _
    have hc := continuous_update (hF (insert ((m + 1 + 1 : ℕ) : ℤ) I)) ((m + 1 + 1 : ℕ) : ℤ)
      (w ∘ Reidx.degen k)
    refine (hc.congr fun t => ?_).intervalIntegrable _ _
    simp only [hu t]

theorem d_simplexRaw {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    ∀ (m : ℕ) (F : (ℤ → ℝ) → Gr A), GCD 1 F → LowEq (m : ℤ) F →
      (0 < m → ∀ w, w 0 = v 0 → F (update w (m : ℤ) U) = 0) →
      d (simplexRaw U m F) v I = simplexRaw U m (d F) v I +
        (-1 : ℤ) ^ I.card • ∑ k ∈ Finset.range m,
          (-1 : ℤ) ^ k • simplexRaw U (m - 1) (pull (Reidx.degen ((k + 1 : ℕ) : ℤ)) F) v I
  | 0, F, _, _, _ => by simp [simplexRaw]
  | m + 1, F, hF, hlow, htop => by
    have hF0 : GCD 0 F := hF.of_le (by norm_num)
    have hG1 : GCD 1 (step U m F) := gcd1_step U m hF
    have hGtop : 0 < m → ∀ w, w 0 = v 0 → step U m F (update w (m : ℤ) U) = 0 := by
      intro _ w _
      ext J
      change (∫ t in update w (m : ℤ) U (m : ℤ)..U, F (update (update w (m : ℤ) U)
        ((m + 1 : ℕ) : ℤ) t) (insert ((m + 1 : ℕ) : ℤ) J)) = (0 : Gr A) J
      rw [update_self, intervalIntegral.integral_same, Gr.zero_apply]
    have ih := d_simplexRaw hv hI m (step U m F) hG1 (lowEq_step hlow) hGtop
    show d (simplexRaw U m (step U m F)) v I = simplexRaw U m (step U m (d F)) v I + _
    rw [ih]
    have hdF0 : GCD 0 (d F) := hF.d (by norm_num)
    have h1 : simplexRaw U m (d (step U m F)) v I = simplexRaw U m (fun w =>
        step U m (d F) w + tw 1 (pull (Reidx.degen ((m + 1 : ℕ) : ℤ)) F w)) v I := by
      refine simplexRaw_congr_chain hv hI m _ _ fun w K hw hwU hK => ?_
      rw [d_step U m hF hlow hwU hK, htop (Nat.succ_pos m) w (hw.1 0 (Or.inl le_rfl))]
      simp only [Gr.add_apply, tw, Gr.zero_apply, sub_zero, one_mul]
    rw [h1, simplexRaw_add' U m (gcd_step hdF0 U m) (gcd_tw 1 (hF0.pull _)), Gr.add_apply,
      simplexRaw_tw hI 1 m]
    have h2 : ∀ k ∈ Finset.range m, (-1 : ℤ) ^ k •
        simplexRaw U (m - 1) (pull (Reidx.degen ((k + 1 : ℕ) : ℤ)) (step U m F)) v I =
        (-1 : ℤ) ^ k • simplexRaw U m (pull (Reidx.degen ((k + 1 : ℕ) : ℤ)) F) v I := by
      intro k hk
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := Finset.mem_range.1 hk; omega⟩
      congr 1
      rw [Nat.add_sub_cancel]
      show _ = simplexRaw U m' (step U m' (pull (Reidx.degen ((k + 1 : ℕ) : ℤ)) F)) v I
      refine simplexRaw_congr_low hI m' _ _ fun w K hK => ?_
      refine pull_degen_step U ?_ hF0 w ?_
      · have := Finset.mem_range.1 hk; push_cast; omega
      · intro h; have := hK _ h; push_cast at this; omega
    rw [Finset.sum_congr rfl h2, Finset.sum_range_succ, Nat.add_sub_cancel]
    simp only [smul_add, smul_smul, ← pow_add, one_mul]
    abel

theorem pd_simplexRaw_neg {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U) {J : Finset ℤ}
    (hJ : ∀ j ∈ J, j ≤ 0) {i : ℤ} (hi : i < 0) :
    ∀ (m : ℕ) (F : (ℤ → ℝ) → Gr A), GCD 1 F →
      pd i (fun v => simplexRaw U m F v J) v = simplexRaw U m (gpd i F) v J
  | 0, _, _ => rfl
  | m + 1, F, hF => by
    have ih := pd_simplexRaw_neg hv hJ hi m (step U m F) (gcd1_step U m hF)
    show pd i (fun v => simplexRaw U m (step U m F) v J) v = simplexRaw U m (step U m (gpd i F)) v J
    rw [ih]
    refine simplexRaw_congr_chain hv hJ m _ _ fun w K hw hwU hK => ?_
    rw [gpd_apply]
    have h := pd_fiberM (k := (m : ℤ)) (j := ((m + 1 : ℕ) : ℤ)) (B := U) (by push_cast; omega) hF
      hwU (i := i) (by push_cast; omega) K
    change pd i (fun w => fiberM (m : ℤ) ((m + 1 : ℕ) : ℤ) U F w K) w = _
    have him : i ≠ (m : ℤ) := by omega
    simp only [h, him, ↓reduceIte, sub_zero]
    rfl

end Simplex

end Bost.Index
