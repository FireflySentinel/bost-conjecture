module

public import Bost.Index.Coefficients
public import Bost.LocallyCompact.CosetConnectionLabels

@[expose] public section

noncomputable section
open MeasureTheory Function Set

namespace Bost.Index.Concat

open Bost.An Bost.An.Gr Bost.Index

section Pre

variable {G Gh 𝒟 : Type*} [Group G] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (W : Increments G Gh 𝒟)

theorem pre_zero {n : ℕ} (g : Fin n → Gh) : W.pre g 0 = 1 := by
  simp [Increments.pre]

theorem pre_succ {n : ℕ} (g : Fin n → Gh) (j : ℕ) :
    W.pre g (j + 1) = W.pre g j * if h : j < n then W.bar (g ⟨j, h⟩) else 1 := by
  unfold Increments.pre
  rw [List.take_add_one, List.prod_append]
  congr 1
  by_cases h : j < n <;> simp [h]

def fstL {n n' : ℕ} (g : Fin (n + n') → Gh) : Fin n → Gh := fun i => g (Fin.castAdd n' i)

def sndL {n n' : ℕ} (g : Fin (n + n') → Gh) : Fin n' → Gh := fun j => g (Fin.natAdd n j)

theorem pre_fst {n n' : ℕ} (g : Fin (n + n') → Gh) : ∀ j, j ≤ n → W.pre g j = W.pre (fstL g) j
  | 0, _ => by rw [pre_zero, pre_zero]
  | j + 1, hj => by
    rw [pre_succ, pre_succ, pre_fst g j (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    rfl

theorem pre_snd {n n' : ℕ} (g : Fin (n + n') → Gh) :
    ∀ i, W.pre g (n + i) = W.total (fstL g) * W.pre (sndL g) i
  | 0 => by rw [pre_zero, mul_one, Nat.add_zero, pre_fst W g n le_rfl]; rfl
  | i + 1 => by
    rw [show n + (i + 1) = n + i + 1 by omega, pre_succ, pre_succ, pre_snd g i, mul_assoc]
    congr 2
    by_cases h : i < n'
    · rw [dite_eq_left (by omega), dite_eq_left h]
      rfl
    · rw [dite_eq_right (by omega), dite_eq_right h]

theorem pre_cast {n n' : ℕ} (h : n = n') (g : Fin n' → Gh) (j : ℕ) :
    W.pre (g ∘ Fin.cast h) j = W.pre g j := by
  subst h
  rfl

theorem pre_mergeAt {n : ℕ} (i : Fin (n + 1)) (g : Fin (n + 2) → Gh) :
    ∀ j : ℕ, W.pre (mergeAt i g) j = W.pre g (if j ≤ i then j else j + 1)
  | 0 => by simp [pre_zero]
  | j + 1 => by
    rw [pre_succ, pre_mergeAt i g j]
    rcases lt_trichotomy j (i : ℕ) with h | h | h
    · rw [ite_eq_left h.le, ite_eq_left (by omega), pre_succ, dite_eq_left (by omega), dite_eq_left (by omega)]
      congr 2
      simp only [mergeAt, ite_eq_left h]
      rfl
    · rw [ite_eq_left h.le, ite_eq_right (by omega), pre_succ, pre_succ, dite_eq_left (by omega), dite_eq_left (by omega),
        dite_eq_left (by omega), mul_assoc, ← map_mul]
      congr 2
      simp only [mergeAt, h, lt_irrefl, ite_false, ite_true]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), pre_succ W g (j + 1)]
      congr 1
      by_cases hj : j < n + 1
      · rw [dite_eq_left hj, dite_eq_left (by omega)]
        simp only [mergeAt, ite_eq_right (show ¬ j < (i : ℕ) by omega), ite_eq_right (show ¬ j = (i : ℕ) by omega)]
        rfl
      · rw [dite_eq_right hj, dite_eq_right (by omega)]

def mrg (m k : ℕ) (g : Fin ((m + 1) + (k + 1)) → Gh) : Fin (m + k + 1) → Gh :=
  mergeAt (⟨m, by omega⟩ : Fin (m + k + 1)) (g ∘ Fin.cast (by omega : m + k + 2 = (m + 1) + (k + 1)))

theorem pre_mrg (m k : ℕ) (g : Fin ((m + 1) + (k + 1)) → Gh) (j : ℕ) :
    W.pre (mrg m k g) j = W.pre g (if j ≤ m then j else j + 1) := by
  rw [mrg, pre_mergeAt, pre_cast]

theorem pre_mrg_low (m k : ℕ) (g : Fin ((m + 1) + (k + 1)) → Gh) {j : ℕ} (hj : j ≤ m) :
    W.pre (mrg m k g) j = W.pre (fstL g) j := by
  rw [pre_mrg, ite_eq_left hj, pre_fst W g j (by omega)]

theorem pre_mrg_high (m k : ℕ) (g : Fin ((m + 1) + (k + 1)) → Gh) {i : ℕ} (hi : 1 ≤ i) :
    W.pre (mrg m k g) (m + i) = W.total (fstL g) * W.pre (sndL g) i := by
  rw [pre_mrg, ite_eq_right (by omega), show m + i + 1 = (m + 1) + i by omega, pre_snd]

theorem total_mrg (m k : ℕ) (g : Fin ((m + 1) + (k + 1)) → Gh) :
    W.total (mrg m k g) = W.total (fstL g) * W.total (sndL g) := by
  exact pre_mrg_high W m k g (i := k + 1) (by omega)

end Pre

section Labels

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (S : Setting G X Gh 𝒟)

theorem ext_nonpos (b : ℤ → X) {m : ℕ} (g : Fin (m + 1) → Gh) {i : ℤ} (hi : i ≤ 0) :
    S.ext b g i = b i := by
  simp [Setting.ext, extLabels, hi]

theorem ext_pos (b : ℤ → X) {m : ℕ} (g : Fin (m + 1) → Gh) {i : ℤ} (hi : 0 < i) :
    S.ext b g i = S.W.pre g (min i.toNat m) • S.o := by
  simp only [Setting.ext, extLabels, Setting.appended, ite_eq_right (not_le.2 hi)]
  congr 3
  omega

theorem col_apply (b : ℤ → X) {m : ℕ} (g : Fin (m + 1) → Gh) (i : ℤ) :
    S.col b g i = (S.W.total g)⁻¹ • S.ext b g (i + m) := rfl

variable {m k : ℕ} (b : ℤ → X) (g : Fin ((m + 1) + (k + 1)) → Gh)

theorem ext_mrg_low {i : ℤ} (hi : i ≤ m) : S.ext b (mrg m k g) i = S.ext b (fstL g) i := by
  rcases le_or_gt i 0 with h | h
  · rw [ext_nonpos S b _ h, ext_nonpos S b _ h]
  · rw [ext_pos S b _ h, ext_pos S b _ h, min_eq_left (by omega), min_eq_left (by omega),
      pre_mrg_low S.W m k g (by omega)]

theorem ext_drop {i : ℤ} (hi : i ≤ k) :
    S.ext b (mrg m k g) (i + m) = S.W.total (fstL g) • S.ext (S.col b (fstL g)) (sndL g) i := by
  rcases le_or_gt i 0 with h | h
  · rw [ext_mrg_low S b g (by omega), ext_nonpos S _ _ h, col_apply, smul_inv_smul]
  · rw [ext_pos S b _ (by omega), ext_pos S _ _ h, min_eq_left (by omega), min_eq_left (by omega),
      show (i + m).toNat = m + i.toNat by omega, pre_mrg_high S.W m k g (by omega), mul_smul]

theorem ext_drop_all (hk : 1 ≤ k) (i : ℤ) :
    S.ext b (mrg m k g) (i + m) = S.W.total (fstL g) • S.ext (S.col b (fstL g)) (sndL g) i := by
  rcases le_or_gt i k with h | h
  · exact ext_drop S b g h
  · rw [ext_pos S b _ (by omega), ext_pos S _ _ (by omega), min_eq_right (by omega),
      min_eq_right (by omega), pre_mrg_high S.W m k g hk, mul_smul]

theorem col_mrg {i : ℤ} (hi : i ≤ 0) :
    S.col b (mrg m k g) i = S.col (S.col b (fstL g)) (sndL g) i := by
  rw [col_apply, col_apply, total_mrg, show i + ((m + k : ℕ) : ℤ) = (i + k) + m by push_cast; ring,
    ext_drop S b g (by omega), mul_inv_rev, mul_smul, inv_smul_smul]

end Labels

section Jumps

open Bost.LocallyCompact

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (S : Setting G X Gh 𝒟)

theorem ext_const (b : ℤ → X) {m : ℕ} (g : Fin (m + 1) → Gh) {i : ℤ} (hi : (m : ℤ) < i) :
    S.ext b g i = S.ext b g (i + 1) := by
  rw [ext_pos S b g (by omega), ext_pos S b g (by omega), min_eq_right (by omega),
    min_eq_right (by omega)]

theorem jumps_ext {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ} (g : Fin (m + 1) → Gh) :
    FiniteJumps (S.ext b g) := by
  refine (hb.union (Set.finite_Icc (0 : ℤ) m)).subset fun i hi => ?_
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, mem_Icc, not_or, not_and_or, not_le, not_not] at hn
  apply hi
  rcases hn.2 with h | h
  · rw [ext_nonpos S b g h.le, ext_nonpos S b g (by omega)]
    exact hn.1
  · exact ext_const S b g h

theorem jumps_col {b : ℤ → X} (hb : FiniteJumps b) {m : ℕ} (g : Fin (m + 1) → Gh) :
    FiniteJumps (S.col b g) := by
  have hj : {i | S.ext b g i ≠ S.ext b g (i + 1)}.Finite := jumps_ext S hb g
  refine (hj.image fun j : ℤ => j - (m : ℤ)).subset fun i hi => ?_
  refine ⟨i + m, fun h => hi ?_, by ring⟩
  rw [col_apply, col_apply, show i + 1 + m = i + m + 1 by ring, h]

theorem tame_lift {L : ℤ → X} (hL : FiniteJumps L) : Tame (S.lift L) := hL.comp S.σ

theorem finite_range_of_jumps {L : ℤ → X} (h : FiniteJumps L) : (range L).Finite := by
  have h' : {i | L i ≠ L (i + 1)}.Finite := h
  refine ((h'.image L).union ((h'.image fun i => L (i + 1)).union (Set.finite_singleton (L 0)))).subset ?_
  rintro _ ⟨i, rfl⟩
  induction i using Int.induction_on with
  | zero => exact Or.inr (Or.inr rfl)
  | succ i ih =>
    by_cases hi : L i = L (i + 1)
    · rw [← hi]; exact ih
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  | pred i ih =>
    by_cases hi : L (-i - 1) = L (-i - 1 + 1)
    · rw [hi, show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih
    · exact Or.inl ⟨-i - 1, hi, rfl⟩

theorem countable_range_ext [Countable X] (b : ℤ → X) (m : ℕ) :
    (range fun g : Fin (m + 1) → Gh => S.ext b g).Countable := by
  refine (Set.countable_range (fun φ : Fin (m + 1) → X => fun i : ℤ =>
    if i ≤ 0 then b i else φ ⟨min i.toNat m, by omega⟩)).mono ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨fun j => S.W.pre g j • S.o, ?_⟩
  funext i
  by_cases hi : i ≤ 0
  · simp only [ite_eq_left hi]; rw [ext_nonpos S b g hi]
  · simp only [ite_eq_right hi]; rw [ext_pos S b g (by omega)]

theorem countable_orbit [Countable X] {L₀ : ℤ → X} (h : (range L₀).Finite) :
    (range fun γ : G => fun i => γ • L₀ i).Countable := by
  have : Finite (range L₀) := h.to_subtype
  refine (Set.countable_range (fun φ : range L₀ → X => fun i => φ ⟨L₀ i, mem_range_self i⟩)).mono ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨fun r => γ • r.1, rfl⟩

theorem countable_range_lab [Countable X] {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ) :
    (range fun g : Fin (m + 1) → Gh => (S.ext b g, S.col b g)).Countable := by
  refine ((countable_range_ext S b m).biUnion fun L _ =>
    (countable_singleton L).prod (countable_orbit (G := G) (L₀ := fun i => L (i + m)) ?_)).mono ?_
  · obtain ⟨g, rfl⟩ := ‹L ∈ _›
    exact (finite_range_of_jumps (jumps_ext S hb g)).subset (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i + m, rfl⟩)
  · rintro _ ⟨g, rfl⟩
    simp only [mem_iUnion]
    exact ⟨S.ext b g, ⟨g, rfl⟩, rfl, (S.W.total g)⁻¹, rfl⟩

variable (hmeas : ∀ x y : X, MeasurableSet {h : Gh | S.W.bar h • x = y})
include hmeas

theorem meas_pre [Countable X] (n : ℕ) : ∀ (j : ℕ) (x y : X),
    MeasurableSet {g : Fin n → Gh | S.W.pre g j • x = y}
  | 0, x, y => by simp only [pre_zero, one_smul]; exact MeasurableSet.const _
  | j + 1, x, y => by
    by_cases h : j < n
    · have e : {g : Fin n → Gh | S.W.pre g (j + 1) • x = y} = ⋃ z : X,
          ({g : Fin n → Gh | S.W.bar (g ⟨j, h⟩) • x = z} ∩ {g | S.W.pre g j • z = y}) := by
        ext g
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, pre_succ, dite_eq_left h, mul_smul]
        exact ⟨fun hg => ⟨_, rfl, hg⟩, fun ⟨z, hz, hg⟩ => hz ▸ hg⟩
      rw [e]
      exact MeasurableSet.iUnion fun z =>
        (show MeasurableSet {g : Fin n → Gh | S.W.bar (g ⟨j, h⟩) • x = z} from
          (hmeas x z).preimage (measurable_pi_apply _)).inter (meas_pre n j z y)
    · simp only [pre_succ, dite_eq_right h, mul_one]
      exact meas_pre n j x y

theorem meas_pre_eq [Countable X] (n j j' : ℕ) (x x' : X) :
    MeasurableSet {g : Fin n → Gh | S.W.pre g j • x = S.W.pre g j' • x'} := by
  have e : {g : Fin n → Gh | S.W.pre g j • x = S.W.pre g j' • x'} =
      ⋃ z : X, ({g | S.W.pre g j • x = z} ∩ {g | S.W.pre g j' • x' = z}) := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun hg => ⟨_, rfl, hg.symm⟩, fun ⟨z, hz, hz'⟩ => hz.trans hz'.symm⟩
  rw [e]
  exact MeasurableSet.iUnion fun z => (meas_pre S hmeas n j x z).inter (meas_pre S hmeas n j' x' z)

theorem meas_lab [Countable X] (b : ℤ → X) {m N : ℕ} (Φ : (Fin N → Gh) → (Fin (m + 1) → Gh))
    (hΦ : ∀ j, ∃ j', ∀ g, S.W.pre (Φ g) j = S.W.pre g j') (y : (ℤ → X) × (ℤ → X)) :
    MeasurableSet {g | (S.ext b (Φ g), S.col b (Φ g)) = y} := by
  choose J hJ using hΦ
  have e : {g | (S.ext b (Φ g), S.col b (Φ g)) = y} =
      (⋂ i : ℤ, {g | S.ext b (Φ g) i = y.1 i}) ∩ ⋂ i : ℤ, {g | S.col b (Φ g) i = y.2 i} := by
    ext g
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Prod.ext_iff, funext_iff]
  rw [e]
  have hext : ∀ i x, MeasurableSet {g : Fin N → Gh | S.ext b (Φ g) i = x} := by
    intro i x
    by_cases hi : i ≤ 0
    · simp only [ext_nonpos S b _ hi]
      exact MeasurableSet.const _
    · simp only [ext_pos S b _ (lt_of_not_ge hi), hJ]
      exact meas_pre S hmeas N _ _ _
  refine (MeasurableSet.iInter fun i => hext i _).inter (MeasurableSet.iInter fun i => ?_)
  have e2 : {g | S.col b (Φ g) i = y.2 i} =
      {g | S.ext b (Φ g) (i + m) = S.W.pre g (J (m + 1)) • y.2 i} := by
    ext g
    simp only [mem_ofPred_eq, col_apply, inv_smul_eq_iff]
    rw [show S.W.total (Φ g) = S.W.pre (Φ g) (m + 1) from rfl, hJ]
  rw [e2]
  by_cases hi : i + m ≤ 0
  · simp only [ext_nonpos S b _ hi]
    have e3 : {g : Fin N → Gh | b (i + m) = S.W.pre g (J (m + 1)) • y.2 i} =
        {g | S.W.pre g (J (m + 1)) • y.2 i = b (i + m)} := by
      ext g; exact eq_comm
    rw [e3]
    exact meas_pre S hmeas N _ _ _
  · simp only [ext_pos S b _ (lt_of_not_ge hi), hJ]
    exact meas_pre_eq S hmeas N _ _ _ _

end Jumps

end Bost.Index.Concat
