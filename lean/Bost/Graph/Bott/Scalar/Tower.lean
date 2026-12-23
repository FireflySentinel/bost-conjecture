module

public import Bost.Graph.Bott.Props

@[expose] public section

noncomputable section
open scoped unitInterval
open Matrix

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

universe v

section Iso

variable {R : Type*} [Ring R] [Algebra ℂ R] {β : Type*}

theorem isoScalar_iff {α : Type*} (o : α → β) (i : β) (M : Matrix α α R) :
    IsoScalar o i M ↔ ∀ x y, (o x = i ∨ o y = i) →
      M x y ∈ (algebraMap ℂ R).range ∧ (o x ≠ o y → M x y = 0) := by
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hc, h0⟩
    exact ⟨RingHom.mem_range.2 ⟨c, hc.symm⟩, fun h => by rw [hc, h0 h, map_zero]⟩
  · rintro ⟨hr, h0⟩
    obtain ⟨c, hc⟩ := RingHom.mem_range.1 hr
    by_cases h : o x = o y
    · exact ⟨c, hc.symm, fun h' => absurd h h'⟩
    · exact ⟨0, by rw [h0 h, map_zero], fun _ => rfl⟩

theorem isScalarMatrix_iff {α : Type*} (M : Matrix α α R) :
    IsScalarMatrix M ↔ IsoScalar (fun _ : α => ()) () M :=
  ⟨fun h x y _ => let ⟨c, hc⟩ := h x y; ⟨c, hc, fun h' => absurd rfl h'⟩,
    fun h x y => let ⟨c, hc, _⟩ := h x y (Or.inl rfl); ⟨c, hc⟩⟩

theorem iso_mul {α : Type*} [Fintype α] {o : α → β} {i : β} {M N : Matrix α α R}
    (hM : IsoScalar o i M) (hN : IsoScalar o i N) : IsoScalar o i (M * N) := by
  rw [isoScalar_iff] at hM hN ⊢
  intro x y h
  have hterm : ∀ z, M x z * N z y ∈ (algebraMap ℂ R).range ∧
      (o x ≠ o y → M x z * N z y = 0) := by
    intro z
    by_cases hz : o z = i
    · rcases h with h | h
      · obtain ⟨hM1, -⟩ := hM x z (Or.inl h)
        obtain ⟨hN1, hN2⟩ := hN z y (Or.inl hz)
        exact ⟨mul_mem hM1 hN1, fun hne => by rw [hN2 (by rwa [hz, ← h]), mul_zero]⟩
      · obtain ⟨hM1, hM2⟩ := hM x z (Or.inr hz)
        obtain ⟨hN1, -⟩ := hN z y (Or.inl hz)
        exact ⟨mul_mem hM1 hN1, fun hne => by rw [hM2 (by rwa [hz, ← h]), zero_mul]⟩
    · rcases h with h | h
      · rw [(hM x z (Or.inl h)).2 (by rw [h]; exact Ne.symm hz), zero_mul]
        exact ⟨zero_mem _, fun _ => rfl⟩
      · rw [(hN z y (Or.inr h)).2 (by rw [h]; exact hz), mul_zero]
        exact ⟨zero_mem _, fun _ => rfl⟩
  rw [mul_apply]
  exact ⟨sum_mem fun z _ => (hterm z).1, fun hne => Finset.sum_eq_zero fun z _ => (hterm z).2 hne⟩

theorem iso_one {α : Type*} [DecidableEq α] (o : α → β) (i : β) :
    IsoScalar o i (1 : Matrix α α R) := by
  rw [isoScalar_iff]
  intro x y _
  by_cases h : x = y
  · subst h
    rw [one_apply_eq]
    exact ⟨one_mem _, fun h' => absurd rfl h'⟩
  · rw [one_apply_ne h]
    exact ⟨zero_mem _, fun _ => rfl⟩

theorem iso_zero {α : Type*} (o : α → β) (i : β) : IsoScalar o i (0 : Matrix α α R) := by
  rw [isoScalar_iff]
  exact fun _ _ _ => ⟨zero_mem _, fun _ => rfl⟩

theorem iso_add {α : Type*} {o : α → β} {i : β} {M N : Matrix α α R}
    (hM : IsoScalar o i M) (hN : IsoScalar o i N) : IsoScalar o i (M + N) := by
  rw [isoScalar_iff] at hM hN ⊢
  intro x y h
  obtain ⟨hM1, hM2⟩ := hM x y h
  obtain ⟨hN1, hN2⟩ := hN x y h
  exact ⟨add_mem hM1 hN1, fun hne => by rw [Matrix.add_apply, hM2 hne, hN2 hne, add_zero]⟩

theorem iso_neg {α : Type*} {o : α → β} {i : β} {M : Matrix α α R}
    (hM : IsoScalar o i M) : IsoScalar o i (-M) := by
  rw [isoScalar_iff] at hM ⊢
  intro x y h
  obtain ⟨hM1, hM2⟩ := hM x y h
  exact ⟨neg_mem hM1, fun hne => by rw [Matrix.neg_apply, hM2 hne, neg_zero]⟩

theorem iso_sub {α : Type*} {o : α → β} {i : β} {M N : Matrix α α R}
    (hM : IsoScalar o i M) (hN : IsoScalar o i N) : IsoScalar o i (M - N) := by
  rw [sub_eq_add_neg]
  exact iso_add hM (iso_neg hN)

def isoRing {α : Type*} [Fintype α] [DecidableEq α] (o : α → β) (i : β) :
    Subring (Matrix α α R) where
  carrier := {M | IsoScalar o i M}
  mul_mem' hM hN := iso_mul hM hN
  one_mem' := iso_one o i
  add_mem' hM hN := iso_add hM hN
  zero_mem' := iso_zero o i
  neg_mem' hM := iso_neg hM

theorem mem_isoRing {α : Type*} [Fintype α] [DecidableEq α] {o : α → β} {i : β}
    {M : Matrix α α R} : M ∈ isoRing o i ↔ IsoScalar o i M :=
  Iff.rfl

theorem iso_diagR {α : Type*} [Fintype α] [DecidableEq α] (o : α → β) (i : β) (D : α → ℝ) :
    IsoScalar o i (diagR D : Matrix α α R) := by
  rw [isoScalar_iff]
  intro x y _
  by_cases h : x = y
  · subst h
    rw [diagR, diagonal_apply_eq]
    exact ⟨RingHom.mem_range_self _ _, fun h' => absurd rfl h'⟩
  · rw [diagR, diagonal_apply_ne _ h]
    exact ⟨zero_mem _, fun _ => rfl⟩

theorem iso_sandwich {α : Type*} [Fintype α] [DecidableEq α] {o : α → β} {i : β} {H : α → ℝ}
    (hH : ∀ x, o x = i → H x = 0) (X : Matrix α α R) :
    IsoScalar o i (diagR H * X * diagR H) := by
  rw [isoScalar_iff]
  intro x y h
  have hz : (diagR H * X * diagR H : Matrix α α R) x y = 0 := by
    rw [diagR, mul_diagonal, diagonal_mul]
    rcases h.imp (hH x) (hH y) with h0 | h0 <;> simp [h0]
  rw [hz]
  exact ⟨zero_mem _, fun _ => rfl⟩

theorem iso_skron {α τ : Type*} {o : α → β} {i : β} {M : Matrix α α R}
    (hM : IsoScalar o i M) (e : Matrix τ τ ℂ) : IsoScalar (o ∘ Prod.fst) i (skron M e) := by
  rw [isoScalar_iff] at hM ⊢
  intro x y h
  obtain ⟨h1, h2⟩ := hM x.1 y.1 h
  rw [skron_apply, Algebra.smul_def]
  exact ⟨mul_mem (RingHom.mem_range_self _ _) h1, fun hne => by rw [h2 hne, mul_zero]⟩

omit [Algebra ℂ R] in
theorem flat_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Fin 2) (Fin 2) (Matrix (α × Fin cdim) (α × Fin cdim) R)) (x y : α × BI ℂ) :
    flat M x y = M x.2.1 y.2.1 (x.1, x.2.2) (y.1, y.2.2) :=
  rfl

theorem iso_flat {α : Type*} [Fintype α] [DecidableEq α] {o : α → β} {i : β}
    {M : Matrix (Fin 2) (Fin 2) (Matrix (α × Fin cdim) (α × Fin cdim) R)}
    (hM : ∀ p q, IsoScalar (o ∘ Prod.fst) i (M p q)) : IsoScalar (o ∘ Prod.fst) i (flat M) := by
  intro x y h
  rw [flat_apply]
  exact hM x.2.1 y.2.1 (x.1, x.2.2) (y.1, y.2.2) h

theorem clutch_mem {S : Type*} [Ring S] (T : Subring S) {a a' : S} (ha : a ∈ T) (ha' : a' ∈ T)
    (p q : Fin 2) : clutch a a' p q ∈ T := by
  have h := congrFun (congrFun (clutch_map T.subtype ⟨a, ha⟩ ⟨a', ha'⟩) p) q
  change ((clutch (⟨a, ha⟩ : T) ⟨a', ha'⟩ p q : T) : S) = clutch a a' p q at h
  rw [← h]
  exact SetLike.coe_mem _

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem iso_bottU {o : α → β} {i : β} {v : Matrix α α R} (hv : IsoScalar o i v) (D : α → ℝ)
    (y : Matrix (Fin cdim) (Fin cdim) ℂ) : IsoScalar (o ∘ Prod.fst) i (bottU v D y) :=
  iso_add (iso_one _ _) (iso_skron (iso_mul (iso_diagR o i D) hv) _)

theorem bottU_one (v : Matrix α α R) (D : α → ℝ) : bottU v D 1 = 1 := by
  rw [bottU, sub_self]
  ext x y
  simp [skron_apply]

theorem iso_clutchE {o : α → β} {i : β} {v : Matrix α α R} {D : α → ℝ}
    {Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ} (hU : IsoScalar (o ∘ Prod.fst) i (bottU v D Y))
    (hV : IsoScalar (o ∘ Prod.fst) i (bottU v D Y')) :
    IsoScalar (o ∘ Prod.fst) i (clutchE v D Y Y') :=
  iso_flat fun p q => mem_isoRing.1 (clutch_mem _ (mem_isoRing.2 hU) (mem_isoRing.2 hV) p q)

omit [Fintype α] in
theorem iso_baseE (o : α → β) (i : β) :
    IsoScalar (o ∘ Prod.fst) i (baseE : Matrix (α × BI ℂ) (α × BI ℂ) R) :=
  iso_skron (iso_one o i) _

theorem iso_step_of_clutch {o : α → β} {i : β} {v : Matrix α α R} {D H : α → ℝ}
    {Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ} (h : IsoScalar (o ∘ Prod.fst) i (clutchE v D Y Y')) :
    IsoScalar (o ∘ Prod.fst) i (step v D H Y Y') :=
  iso_add (iso_baseE o i)
    (iso_mul (iso_mul (iso_diagR _ _ _) (iso_sub h (iso_baseE o i))) (iso_diagR _ _ _))

theorem iso_step {o : α → β} {i : β} {v : Matrix α α R} (hv : IsoScalar o i v) (D H : α → ℝ)
    (Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ) : IsoScalar (o ∘ Prod.fst) i (step v D H Y Y') :=
  iso_step_of_clutch (iso_clutchE (iso_bottU hv D Y) (iso_bottU hv D Y'))

theorem iso_step_one (o : α → β) (i : β) (v : Matrix α α R) (D H : α → ℝ)
    {Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ} (hY : Y = 1) (hY' : Y' = 1) :
    IsoScalar (o ∘ Prod.fst) i (step v D H Y Y') := by
  subst hY hY'
  refine iso_step_of_clutch (iso_clutchE ?_ ?_) <;> rw [bottU_one] <;> exact iso_one _ _

theorem iso_step_of_vanish {o : α → β} {i : β} (v : Matrix α α R) (D : α → ℝ) {H : α → ℝ}
    (hH : ∀ x, o x = i → H x = 0) (Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    IsoScalar (o ∘ Prod.fst) i (step v D H Y Y') :=
  iso_add (iso_baseE o i) (iso_sandwich (fun x hx => hH x.1 hx) _)

end Iso

theorem tParam_last (ρ : ℝ) (k : ℕ) (x : axis ℂ 0 (k + 1) → I) :
    tParam ρ (k + 1) x (Fin.last k) = (bottParam ρ x).2 := by
  rw [tParam, show tCoord (k + 1) (Fin.last k) = _ from Fin.lastCases_last]
  rfl

theorem tParam_castSucc (ρ : ℝ) (k : ℕ) (x : axis ℂ 0 (k + 1) → I) (j : Fin k) :
    tParam ρ (k + 1) x j.castSucc = tParam ρ k (pairLeft x) j := by
  rw [tParam, show tCoord (k + 1) j.castSucc = _ from Fin.lastCases_castSucc j]
  rfl

theorem le_abs_end_sub {t : I} (ht : t = 0 ∨ t = 1) {ρ s : ℝ} (h0 : 0 ≤ s)
    (h1 : s + 3 / 2 ≤ 2 * ρ) : 3 / 2 ≤ |2 * ((2 * (t : ℝ) - 1) * ρ) - s| := by
  rw [le_abs]
  rcases ht with rfl | rfl
  · right
    simp only [Set.Icc.coe_zero]
    linarith
  · left
    simp only [Set.Icc.coe_one]
    linarith

theorem tower_boundary {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι]
    [DecidableEq ι] {ρ : ℝ} (hρ : 3 / 4 ≤ ρ) (a : Matrix ι ι R) {sh : ℕ → ι → ℝ}
    (hsh : ∀ k i, 0 ≤ sh k i ∧ sh k i + 3 / 2 ≤ 2 * ρ) (k : ℕ) (x : axis ℂ 0 k → I)
    (hx : x ∈ Cube.boundary (axis ℂ 0 k)) :
    IsoScalar (fun _ : Idx ι k => ()) () (tower ρ a sh k x) := by
  induction k with
  | zero =>
    obtain ⟨c, -⟩ := hx
    exact Fin.elim0 c
  | succ k ih =>
    obtain ⟨c, hc⟩ := hx
    rcases c with c | m | ⟨⟩
    · exact iso_step (ih (pairLeft x) ⟨c, hc⟩) _ _ _ _
    · have hn : 1 ≤ ‖(bottParam ρ x).1‖ := by
        refine le_trans ?_ (norm_le_pi_norm _ m)
        rw [Real.norm_eq_abs]
        have h := le_abs_end_sub (ρ := ρ) hc (le_refl 0) (by linarith)
        rw [sub_zero] at h
        exact le_trans (by norm_num) h
      exact iso_step_one (fun _ : Idx ι k => ()) () _ _ _ (BottData.one_of_large _ hn)
        (BottData.one_of_large' _ hn)
    · refine iso_step_of_vanish (o := fun _ : Idx ι k => ()) _ _ (fun κ _ => ?_) _ _
      obtain ⟨h0, h1⟩ := hsh k (orig k κ)
      have hs : 3 / 2 ≤ |(bottParam ρ x).2 - sh k (orig k κ)| := le_abs_end_sub hc h0 h1
      exact ramp_of_le (by linarith)

theorem towerBoundary : TowerBoundary.{v} := by
  intro R _ _ ι _ _ ρ a sh hsh k x hx
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact fun κ => (hι.false (orig k κ)).elim
  have h := hsh 0 i₀
  exact (isScalarMatrix_iff _).2 (tower_boundary (by linarith [h.1, h.2]) a hsh k x hx)

theorem towerIsolated : TowerIsolated.{v} := by
  intro R _ _ ι _ _ ρ a sh k
  induction k with
  | zero => exact fun x i ⟨j, _⟩ => j.elim0
  | succ k ih =>
    rintro x i ⟨j, hj⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · rw [Fin.val_castSucc, tParam_castSucc] at hj
      exact iso_step (ih (pairLeft x) i ⟨j, hj⟩) _ _ _ _
    · rw [Fin.val_last, tParam_last] at hj
      exact iso_step_of_vanish (o := orig k) _ _ (fun κ hκ => by rw [← hκ] at hj; exact hj) _ _

end Bost.Graph.Bott
