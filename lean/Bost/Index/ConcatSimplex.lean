module

public import Bost.Index.RemaindersSimplex

@[expose] public section

noncomputable section
open MeasureTheory Function Set
open scoped Interval

namespace Bost.Index.Concat

open Bost.An Bost.An.Gr Bost.Index

section Simplex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def step (U : ℝ) (j : ℕ) (F : (ℤ → ℝ) → Gr A) : (ℤ → ℝ) → Gr A :=
  fun w => ⟨fun J => ∫ t in w j..U, F (update w ((j + 1 : ℕ) : ℤ) t) (insert ((j + 1 : ℕ) : ℤ) J)⟩

def tail (U : ℝ) (m : ℕ) : ℕ → ((ℤ → ℝ) → Gr A) → (ℤ → ℝ) → Gr A
  | 0, F => F
  | k + 1, F => tail U m k (step U (m + k) F)

theorem simplexRaw_add (U : ℝ) (m : ℕ) : ∀ (k : ℕ) (F : (ℤ → ℝ) → Gr A),
    simplexRaw U (m + k) F = simplexRaw U m (tail U m k F)
  | 0, _ => rfl
  | k + 1, F => simplexRaw_add U m k (step U (m + k) F)

theorem update_shift (w : ℤ → ℝ) (m k : ℕ) (t : ℝ) :
    update w (((m + k + 1 : ℕ)) : ℤ) t ∘ Reidx.shift (m : ℤ) =
      update (w ∘ Reidx.shift (m : ℤ)) ((k + 1 : ℕ) : ℤ) t := by
  funext i
  simp only [comp_apply, Reidx.shift_apply, update_apply]
  by_cases h : i = ((k + 1 : ℕ) : ℤ)
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; push_cast; ring)]
  · rw [ite_eq_right h, ite_eq_right (by push_cast at h ⊢; omega)]

theorem step_pull_shift (U : ℝ) (m k : ℕ) (F : (ℤ → ℝ) → Gr A) :
    step U (m + k) (pull (Reidx.shift (m : ℤ)) F) = pull (Reidx.shift (m : ℤ)) (step U k F) := by
  funext w
  ext J
  simp only [step, pull, push_shift_apply, Gr.mk_apply]
  have h2 : (insert (((m + k + 1 : ℕ)) : ℤ) J).image (· - (m : ℤ)) =
      insert ((k + 1 : ℕ) : ℤ) (J.image (· - (m : ℤ))) := by
    rw [Finset.image_insert]
    congr 1
    push_cast
    ring
  have h3 : w ((m + k : ℕ) : ℤ) = (w ∘ Reidx.shift (m : ℤ)) (k : ℤ) := by
    simp only [comp_apply, Reidx.shift_apply]
    push_cast
    ring_nf
  rw [h3, h2]
  simp only [update_shift]

theorem tail_pull_shift (U : ℝ) (m : ℕ) : ∀ (k : ℕ) (F : (ℤ → ℝ) → Gr A),
    tail U m k (pull (Reidx.shift (m : ℤ)) F) = pull (Reidx.shift (m : ℤ)) (simplexRaw U k F)
  | 0, _ => rfl
  | k + 1, F => by
    show tail U m k (step U (m + k) (pull (Reidx.shift (m : ℤ)) F)) = _
    rw [step_pull_shift, tail_pull_shift U m k]
    rfl

def tw (k : ℕ) (F : Gr A) : Gr A := ⟨fun J => (-1 : ℤ) ^ (k * J.card) • F J⟩

omit [NormedAlgebra ℝ A] in
theorem pull_tw (k : ℕ) (m : ℤ) (F : (ℤ → ℝ) → Gr A) (w : ℤ → ℝ) :
    pull (Reidx.shift m) (fun w' => tw k (F w')) w = tw k (pull (Reidx.shift m) F w) := by
  ext K
  simp only [pull, push_shift_apply, tw, Gr.mk_apply]
  rw [Finset.card_image_of_injective _ (sub_left_injective)]

theorem neg_one_pow_card_sdiff {k : ℕ} {J J1 : Finset ℤ} (h : J1 ⊆ J) :
    (-1 : ℤ) ^ (k * J.card) * (-1 : ℤ) ^ (k * J1.card) = (-1 : ℤ) ^ (k * (J \ J1).card) := by
  have hc : J.card = (J \ J1).card + J1.card := (Finset.card_sdiff_add_card_eq_card h).symm
  rw [← pow_add, hc, mul_add, show k * (J \ J1).card + k * J1.card + k * J1.card =
    k * (J \ J1).card + 2 * (k * J1.card) by ring, pow_add, pow_mul]
  simp

omit [NormedAlgebra ℝ A] in
theorem mul_tw (k : ℕ) (X P : Gr A) : X * tw k P = tw k (tw k X * P) := by
  ext J
  simp only [mul_apply, tw, Gr.mk_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J1 hJ1 => ?_
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [← neg_one_pow_card_sdiff (k := k) (Finset.mem_powerset.1 hJ1)]
  congr 1
  ring

theorem zsmul_integral (n : ℤ) (a b : ℝ) (f : ℝ → A) :
    ∫ t in a..b, n • f t = n • ∫ t in a..b, f t := by
  have h : ∀ x : A, n • x = (n : ℝ) • x := fun x => (Int.cast_smul_eq_zsmul ℝ n x).symm
  simp only [h]
  exact intervalIntegral.integral_smul (n : ℝ) f

theorem simplexRaw_zsmul (B : ℝ) (n : ℤ) : ∀ (m : ℕ) (H : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ),
    simplexRaw B m (fun w => n • H w) v = n • simplexRaw B m H v
  | 0, _, _ => rfl
  | m + 1, H, v => by
    have hs : step B m (fun w => n • H w) = fun w => n • step B m H w := by
      funext w
      ext J
      simp only [step, Gr.mk_apply, Gr.smul_apply]
      exact zsmul_integral n _ _ _
    show simplexRaw B m (step B m fun w => n • H w) v = n • simplexRaw B m (step B m H) v
    rw [hs, simplexRaw_zsmul B n m]

theorem simplexRaw_congr_low {B : ℝ} {v : ℤ → ℝ} {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    ∀ (m : ℕ) (F G : (ℤ → ℝ) → Gr A), (∀ w K, (∀ i ∈ K, i ≤ (m : ℤ)) → F w K = G w K) →
      simplexRaw B m F v I = simplexRaw B m G v I
  | 0, _, _, h => h v I (by simpa using hI)
  | m + 1, F, G, h => by
    show simplexRaw B m (step B m F) v I = simplexRaw B m (step B m G) v I
    refine simplexRaw_congr_low hI m _ _ fun w K hK => ?_
    simp only [step, Gr.mk_apply]
    refine intervalIntegral.integral_congr fun t _ => h _ _ fun i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_rfl
    · have := hK i hi; push_cast; omega

theorem simplexRaw_tw {B : ℝ} {v : ℤ → ℝ} {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) (k : ℕ) :
    ∀ (m : ℕ) (H : (ℤ → ℝ) → Gr A),
      simplexRaw B m (fun w => tw k (H w)) v I = (-1 : ℤ) ^ (k * (I.card + m)) • simplexRaw B m H v I
  | 0, H => by
    show tw k (H v) I = _ • H v I
    simp [tw]
  | m + 1, H => by
    show simplexRaw B m (step B m fun w => tw k (H w)) v I = _ • simplexRaw B m (step B m H) v I
    have hc : simplexRaw B m (step B m fun w => tw k (H w)) v I =
        simplexRaw B m (fun w => tw k ((-1 : ℤ) ^ k • step B m H w)) v I := by
      refine simplexRaw_congr_low hI m _ _ fun w K hK => ?_
      have hn : ((m + 1 : ℕ) : ℤ) ∉ K := fun h => by have := hK _ h; push_cast at this; omega
      simp only [step, tw, Gr.mk_apply, Gr.smul_apply, Finset.card_insert_of_notMem hn]
      rw [zsmul_integral, smul_smul, ← pow_add]
      congr 2
    rw [hc, simplexRaw_tw hI k m, simplexRaw_zsmul, Gr.smul_apply, smul_smul, ← pow_add]
    congr 2

theorem chain_le {m : ℕ} {v w : ℤ → ℝ} (h : Chain m v w) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    w i ≤ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.2 j (by omega))

theorem chain_zero_le {m : ℕ} {v w : ℤ → ℝ} (h : Chain m v w) : v 0 ≤ w m := by
  have h0 : w 0 = v 0 := h.1 0 (Or.inl le_rfl)
  have := chain_le h (Nat.zero_le m) le_rfl
  simpa [h0] using this

theorem continuous_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℤ → ℝ) → E} (hf : CD 0 f) (i : ℤ) (v : ℤ → ℝ) : Continuous fun t => f (update v i t) := by
  refine contDiff_zero.1 (hf.contDiff_comp (γ := fun t : ℝ => update v i t) {i} v ?_ ?_)
  · intro x j hj; exact update_of_ne (by simpa using hj) _ _
  · intro j _
    by_cases h : j = i
    · subst j; simp only [update_self]; exact contDiff_id
    · simp only [update_of_ne h]; exact contDiff_const

theorem gcd_step {F : (ℤ → ℝ) → Gr A} (hF : GCD 0 F) (U : ℝ) (j : ℕ) : GCD 0 (step U j F) := by
  intro J S v
  rw [contDiff_zero]
  set y : ℤ := ((j + 1 : ℕ) : ℤ)
  have hc : Continuous fun p : (S → ℝ) × ℝ =>
      F (update (updateFinset v S p.1) y p.2) (insert y J) := by
    refine contDiff_zero.1 ((hF (insert y J)).contDiff_comp
      (γ := fun p : (S → ℝ) × ℝ => update (updateFinset v S p.1) y p.2) (insert y S) v ?_ ?_)
    · intro p i hi
      have h1 : i ≠ y := fun h => hi (by simp [h])
      have h2 : i ∉ S := fun h => hi (by simp [h])
      simp [update_of_ne h1, updateFinset, h2]
    · intro i _
      by_cases h : i = y
      · subst h; simp only [update_self]; exact contDiff_snd
      · simp only [update_of_ne h]
        exact (contDiff_updateFinset_apply S v i).comp contDiff_fst
  have hs : Continuous fun x : S → ℝ => updateFinset v S x (j : ℤ) :=
    (contDiff_updateFinset_apply (n := 0) S v (j : ℤ)).continuous
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := U)
    (f := fun (x : S → ℝ) (t : ℝ) => F (update (updateFinset v S x) y t) (insert y J))
    (μ := volume) hc hs
  have he : (fun x : S → ℝ => step U j F (updateFinset v S x) J) = fun x =>
      -∫ t in U..updateFinset v S x (j : ℤ), F (update (updateFinset v S x) y t) (insert y J) := by
    funext x
    simp only [step, Gr.mk_apply]
    exact intervalIntegral.integral_symm _ _
  rw [he]
  exact h.neg

theorem inv_insert_of_lt {J1 K : Finset ℤ} {y : ℤ} (hy : ∀ x ∈ J1, x < y) :
    inv J1 (insert y K) = inv J1 K := by
  by_cases hyK : y ∈ K
  · rw [Finset.insert_eq_of_mem hyK]
  · rw [inv_eq_sum, inv_eq_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_insert hyK, ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 (hy j hj).le)), zero_add]

omit [NormedAlgebra ℝ A] in
theorem mul_insert_apply (X Y : Gr A) {y : ℤ} (J : Finset ℤ)
    (hX : ∀ J1, X J1 ≠ 0 → ∀ x ∈ J1, x < y) :
    (X * Y) (insert y J) = ∑ J1 ∈ J.powerset,
      (-1 : ℤ) ^ inv J1 (J \ J1) • (X J1 * Y (insert y (J \ J1))) := by
  rw [mul_apply]
  have hz : ∀ J1, y ∈ J1 → X J1 = 0 := fun J1 h => by
    by_contra hne
    exact lt_irrefl y (hX J1 hne y h)
  have hsub : (J.erase y).powerset ⊆ (insert y J).powerset :=
    Finset.powerset_mono.2 ((Finset.erase_subset y J).trans (Finset.subset_insert y J))
  have hsub' : (J.erase y).powerset ⊆ J.powerset := Finset.powerset_mono.2 (Finset.erase_subset y J)
  have hy : ∀ J1, J1 ⊆ insert y J → J1 ∉ (J.erase y).powerset → y ∈ J1 := by
    intro J1 hJ1 hn
    rw [Finset.mem_powerset] at hn
    obtain ⟨x, hx, hxn⟩ := Finset.not_subset.1 hn
    have : x = y := by
      by_contra hxy
      apply hxn
      rw [Finset.mem_erase]
      refine ⟨hxy, ?_⟩
      rcases Finset.mem_insert.1 (hJ1 hx) with h' | h'
      · exact absurd h' hxy
      · exact h'
    exact this ▸ hx
  rw [← Finset.sum_subset hsub (fun J1 h hn => by
      rw [hz J1 (hy J1 (Finset.mem_powerset.1 h) hn), zero_mul, smul_zero]),
    ← Finset.sum_subset hsub' (fun J1 h hn => by
      rw [hz J1 (hy J1 ((Finset.mem_powerset.1 h).trans (Finset.subset_insert y J)) hn), zero_mul,
        smul_zero])]
  refine Finset.sum_congr rfl fun J1 hJ1 => ?_
  have hJ1' : J1 ⊆ J.erase y := Finset.mem_powerset.1 hJ1
  have hyJ1 : y ∉ J1 := fun h => Finset.notMem_erase y J (hJ1' h)
  rw [Finset.insert_sdiff_of_notMem _ hyJ1]
  by_cases hX0 : X J1 = 0
  · simp [hX0]
  · rw [inv_insert_of_lt (hX J1 hX0)]

omit [NormedAlgebra ℝ A] in
theorem norm_mul_apply_le (X Y : Gr A) (J : Finset ℤ) :
    ‖(X * Y) J‖ ≤ ∑ J1 ∈ J.powerset, ‖X J1‖ * ‖Y (J \ J1)‖ := by
  rw [mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J1 _ => ?_)
  rw [norm_zsmul_neg_one_pow]
  exact norm_mul_le _ _

variable [CompleteSpace A]

theorem simplexRaw_smul_left (U : ℝ) (c : A) : ∀ (m : ℕ) (H : (ℤ → ℝ) → Gr A), GCD 0 H →
    ∀ v, simplexRaw U m (fun w => c • H w) v = c • simplexRaw U m H v
  | 0, _, _, _ => rfl
  | m + 1, H, hH, v => by
    have hs : step U m (fun w => c • H w) = fun w => c • step U m H w := by
      funext w
      ext J
      simp only [step, Gr.mk_apply, Gr.smul_apply, smul_eq_mul]
      exact (ContinuousLinearMap.mul ℝ A c).intervalIntegral_comp_comm
        ((continuous_update (hH _) _ _).intervalIntegrable _ _)
    show simplexRaw U m (step U m fun w => c • H w) v = c • simplexRaw U m (step U m H) v
    rw [hs, simplexRaw_smul_left U c m _ (gcd_step hH U m)]

theorem step_mul_left (U : ℝ) {m j : ℕ} (hj : m ≤ j) {X G : (ℤ → ℝ) → Gr A}
    (hX : ∀ w w', (∀ i ≤ (m : ℤ), w i = w' i) → X w = X w')
    (hdeg : ∀ w J, (∃ x ∈ J, (m : ℤ) < x) → X w J = 0) (hG : GCD 0 G) :
    step U j (fun w => X w * G w) = fun w => X w * step U j G w := by
  funext w
  ext J
  have hXt : ∀ t, X (update w ((j + 1 : ℕ) : ℤ) t) = X w := fun t =>
    hX _ _ fun i hi => update_of_ne (by push_cast; omega) _ _
  have hlow : ∀ J1, X w J1 ≠ 0 → ∀ x ∈ J1, x < ((j + 1 : ℕ) : ℤ) := by
    intro J1 hne x hx
    by_contra hxy
    exact hne (hdeg w J1 ⟨x, hx, by push_cast at hxy; omega⟩)
  show (∫ t in w j..U, (X (update w ((j + 1 : ℕ) : ℤ) t) * G (update w ((j + 1 : ℕ) : ℤ) t))
    (insert ((j + 1 : ℕ) : ℤ) J)) = (X w * step U j G w) J
  simp only [hXt]
  simp_rw [mul_insert_apply (X w) _ J hlow]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_apply]
    refine Finset.sum_congr rfl fun J1 _ => ?_
    rw [zsmul_integral]
    congr 1
    exact (ContinuousLinearMap.mul ℝ A (X w J1)).intervalIntegral_comp_comm
      ((continuous_update (hG _) _ _).intervalIntegrable _ _)
  · intro J1 _
    refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.const_smul (M := ℤ) (Continuous.mul continuous_const (continuous_update (hG _) _ w)) _

theorem tail_mul_left (U : ℝ) {m : ℕ} {X : (ℤ → ℝ) → Gr A}
    (hX : ∀ w w', (∀ i ≤ (m : ℤ), w i = w' i) → X w = X w')
    (hdeg : ∀ w J, (∃ x ∈ J, (m : ℤ) < x) → X w J = 0) :
    ∀ (k : ℕ) (G : (ℤ → ℝ) → Gr A), GCD 0 G →
      tail U m k (fun w => X w * G w) = fun w => X w * tail U m k G w
  | 0, _, _ => rfl
  | k + 1, G, hG => by
    show tail U m k (step U (m + k) fun w => X w * G w) =
      fun w => X w * tail U m k (step U (m + k) G) w
    rw [step_mul_left U (Nat.le_add_right m k) hX hdeg hG]
    exact tail_mul_left U hX hdeg k _ (gcd_step hG U _)

omit [CompleteSpace A] in
theorem hasSum_simplexRaw {ι : Type*} [Countable ι] {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U) :
    ∀ (m : ℕ) (F : ι → (ℤ → ℝ) → Gr A) (Fs : (ℤ → ℝ) → Gr A) (u : Finset ℤ → ι → ℝ),
      (∀ J, Summable (u J)) → (∀ J i, 0 ≤ u J i) → (∀ i, GCD 0 (F i)) →
      (∀ i w J, Chain m v w → w m ≤ U → ‖F i w J‖ ≤ u J i) →
      (∀ w J, Chain m v w → w m ≤ U → HasSum (fun i => F i w J) (Fs w J)) →
      ∀ J, HasSum (fun i => simplexRaw U m (F i) v J) (simplexRaw U m Fs v J)
  | 0, F, Fs, u, _, _, _, _, hs, J => hs v J ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      (by simpa using hv)
  | m + 1, F, Fs, u, hu, hu0, hF, hb, hs, J => by
    set y : ℤ := ((m + 1 : ℕ) : ℤ)
    refine hasSum_simplexRaw hv m (fun i => step U m (F i)) (step U m Fs)
      (fun J i => (U - v 0) * u (insert y J) i) (fun J => (hu _).mul_left _)
      (fun J i => mul_nonneg (by linarith) (hu0 _ _))
      (fun i => gcd_step (hF i) U m) ?_ ?_ J
    · intro i w K hw hwU
      have hz := chain_zero_le hw
      have hb' : ∀ t ∈ Ι (w m) U, ‖F i (update w y t) (insert y K)‖ ≤ u (insert y K) i := by
        intro t ht
        rw [uIoc_of_le hwU] at ht
        exact hb i _ _ (hw.update ht.1.le) (by simp only [y, update_self]; exact ht.2)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hb'
      refine h.trans ?_
      rw [abs_of_nonneg (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (hu0 _ _)
    · intro w K hw hwU
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun i _ => u (insert y K) i)
        (fun i => (continuous_update (hF i _) _ _).aestronglyMeasurable)
        (fun i => ae_of_all _ fun t ht => ?_) (ae_of_all _ fun _ _ => hu _)
        intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
      · rw [uIoc_of_le hwU] at ht
        exact hb i _ _ (hw.update ht.1.le) (by simp only [y, update_self]; exact ht.2)
      · rw [uIoc_of_le hwU] at ht
        exact hs _ _ (hw.update ht.1.le) (by simp only [y, update_self]; exact ht.2)

end Simplex

end Bost.Index.Concat
