module

public import Bost.Graph.Cells.Steps

@[expose] public section

noncomputable section
open scoped Classical unitInterval
open Bost.Analytic Function Set

namespace Bost.Graph.Cells

universe v

theorem ind_pos {P : Prop} (h : P) (c : ℕ) : ind P c = c := ite_eq_left h

theorem ind_neg {P : Prop} (h : ¬ P) (c : ℕ) : ind P c = 0 := ite_eq_right h

theorem ind_mono {P P' : Prop} (c : ℕ) (h : P' → P) : ind P' c ≤ ind P c := by
  by_cases hP' : P'
  · rw [ind_pos hP', ind_pos (h hP')]
  · rw [ind_neg hP']
    exact Nat.zero_le _

variable {Q : Type} [Fintype Q] [DecidableEq Q]

namespace Shape

def Inv (R : Finset Q) (sh : Shape Q) : Prop :=
  (∀ Z, sh.zr = some Z → Z ⊆ R) ∧ (sh.zr = none → ∃ q ∈ R, sh.θ q ≤ 0)

variable {sh : Shape Q} {q : Q}

omit [Fintype Q] [DecidableEq Q] in
theorem weight_eq (hp : q ∉ sh.pin) : sh.weight q = 1 + ind (sh.θ q = 1 ∧ q ∉ sh.open1) 2 +
    ind (sh.InZ q) 4 + ind (q ∈ sh.open1) 8 + ind (q ∉ sh.open1 ∧ 0 < sh.θ q ∧ sh.θ q < 1) 16 :=
  ind_pos hp _

omit [Fintype Q] [DecidableEq Q] in
theorem weight_of_mem (hp : q ∈ sh.pin) : sh.weight q = 0 := ind_neg (not_not.mpr hp) _

omit [Fintype Q] [DecidableEq Q] in
theorem weight_pos (hp : q ∉ sh.pin) : 0 < sh.weight q := by
  rw [weight_eq hp]
  omega

omit [Fintype Q] in
theorem weight_le_of {sh' : Shape Q} (hpin : q ∈ sh.pin → q ∈ sh'.pin) (hθ : sh'.θ q = sh.θ q)
    (ho : q ∈ sh'.open1 ↔ q ∈ sh.open1) (hz : sh'.InZ q → sh.InZ q) :
    sh'.weight q ≤ sh.weight q := by
  by_cases hp' : q ∈ sh'.pin
  · rw [weight_of_mem hp']
    exact Nat.zero_le _
  · rw [weight_eq hp', weight_eq fun h => hp' (hpin h), hθ, ho]
    have := ind_mono 4 hz
    omega

omit [Fintype Q] [DecidableEq Q] in
theorem weight_lt_of_inZ {sh' : Shape Q} (hp : q ∉ sh.pin) (hp' : q ∉ sh'.pin)
    (hθ : sh'.θ q = sh.θ q) (ho : q ∈ sh'.open1 ↔ q ∈ sh.open1) (hz : sh.InZ q)
    (hz' : ¬ sh'.InZ q) : sh'.weight q < sh.weight q := by
  rw [weight_eq hp', weight_eq hp, hθ, ho, ind_pos hz, ind_neg hz']
  omega

theorem measure_lt {sh' : Shape Q} (q : Q) (hle : ∀ q', q' ≠ q → sh'.weight q' ≤ sh.weight q')
    (hlt : sh'.weight q < sh.weight q) : sh'.measure < sh.measure :=
  Finset.sum_lt_sum (fun q' _ => by
    by_cases e : q' = q
    · rw [e]
      exact hlt.le
    · exact hle q' e) ⟨q, Finset.mem_univ _, hlt⟩

omit [Fintype Q] in
theorem not_inZ_splitHigh : ¬ (sh.splitHigh q).InZ q := by
  rintro ⟨Z, hZ, hq⟩
  obtain ⟨hZ', hz⟩ := sh.splitHigh_zr_some hZ
  exact hz ⟨Z, hZ', hq⟩

omit [Fintype Q] in
theorem inZ_splitHigh {q' : Q} (h : (sh.splitHigh q).InZ q') : sh.InZ q' := by
  obtain ⟨Z, hZ, hq⟩ := h
  exact ⟨Z, (sh.splitHigh_zr_some hZ).1, hq⟩

omit [Fintype Q] in
theorem inZ_splitLow {q' : Q} (h : (sh.splitLow q).InZ q') : sh.InZ q' ∧ q' ≠ q := by
  obtain ⟨Z, hZ, hq⟩ := h
  obtain ⟨Z₀, hZ₀, rfl⟩ := sh.splitLow_zr_some hZ
  exact ⟨⟨Z₀, hZ₀, Finset.mem_of_mem_erase hq⟩, Finset.ne_of_mem_erase hq⟩

omit [Fintype Q] [DecidableEq Q] in
theorem not_inZ_dropZ {q' : Q} : ¬ sh.dropZ.InZ q' := by
  rintro ⟨Z, hZ, _⟩
  exact absurd hZ (by simp [dropZ])

omit [Fintype Q] in
theorem inZ_eraseZ {q' : Q} (h : (sh.eraseZ q).InZ q') : sh.InZ q' ∧ q' ≠ q := by
  obtain ⟨Z, hZ, hq⟩ := h
  change sh.zr.map (·.erase q) = some Z at hZ
  cases e : sh.zr with
  | none => rw [e] at hZ; exact absurd hZ (by simp)
  | some Z₀ =>
    rw [e] at hZ
    obtain rfl := Option.some.inj hZ
    exact ⟨⟨Z₀, e, Finset.mem_of_mem_erase hq⟩, Finset.ne_of_mem_erase hq⟩

theorem measure_pinAt (hp : q ∉ sh.pin) : (sh.pinAt q).measure < sh.measure :=
  measure_lt q (fun _ _ => weight_le_of (fun h => Finset.mem_insert_of_mem h) rfl Iff.rfl id)
    (by
      rw [weight_of_mem (show q ∈ (sh.pinAt q).pin from Finset.mem_insert_self q sh.pin)]
      exact weight_pos hp)

theorem measure_closeEnd (hp : q ∉ sh.pin) (ho : q ∈ sh.open1) :
    (sh.closeEnd q).measure < sh.measure := by
  refine measure_lt q (fun q' e => weight_le_of id (update_of_ne e _ _)
    (by
      change q' ∈ sh.open1.erase q ↔ _
      rw [Finset.mem_erase]
      exact and_iff_right e) id) ?_
  have hθ' : (sh.closeEnd q).θ q = 2 := update_self _ _ _
  have ho' : q ∉ (sh.closeEnd q).open1 := Finset.notMem_erase q sh.open1
  rw [weight_eq (show q ∉ (sh.closeEnd q).pin from hp), weight_eq hp,
    ind_neg (show ¬((sh.closeEnd q).θ q = 1 ∧ q ∉ (sh.closeEnd q).open1) from
      fun h => by linarith [h.1]),
    ind_neg ho',
    ind_neg (show ¬(q ∉ (sh.closeEnd q).open1 ∧ 0 < (sh.closeEnd q).θ q ∧
      (sh.closeEnd q).θ q < 1) from fun h => by linarith [h.2.2]),
    ind_pos ho]
  have := ind_mono 4 (show (sh.closeEnd q).InZ q → sh.InZ q from id)
  omega

theorem measure_splitHigh (hp : q ∉ sh.pin) (ho : q ∉ sh.open1) (h0 : 0 < sh.θ q)
    (h1 : sh.θ q < 1) : (sh.splitHigh q).measure < sh.measure := by
  refine measure_lt q (fun q' e => weight_le_of id (sh.splitHigh_θ_ne e) Iff.rfl inZ_splitHigh) ?_
  have hθ' : (sh.splitHigh q).θ q = 0 := sh.splitHigh_θ_self q
  rw [weight_eq (show q ∉ (sh.splitHigh q).pin from hp), weight_eq hp,
    ind_neg (show ¬((sh.splitHigh q).θ q = 1 ∧ q ∉ (sh.splitHigh q).open1) from
      fun h => by linarith [h.1]),
    ind_neg not_inZ_splitHigh,
    ind_neg (show q ∉ (sh.splitHigh q).open1 from ho),
    ind_neg (show ¬(q ∉ (sh.splitHigh q).open1 ∧ 0 < (sh.splitHigh q).θ q ∧
      (sh.splitHigh q).θ q < 1) from fun h => by linarith [h.2.1]),
    ind_pos (show q ∉ sh.open1 ∧ 0 < sh.θ q ∧ sh.θ q < 1 from ⟨ho, h0, h1⟩)]
  omega

theorem measure_splitLow (hp : q ∉ sh.pin) (ho : q ∉ sh.open1) (h0 : 0 < sh.θ q)
    (h1 : sh.θ q < 1) : (sh.splitLow q).measure < sh.measure := by
  refine measure_lt q (fun q' e => weight_le_of id (sh.splitLow_θ_ne e)
    (by
      change q' ∈ insert q sh.open1 ↔ _
      rw [Finset.mem_insert]
      exact or_iff_right e) fun h => (inZ_splitLow h).1) ?_
  have ho' : q ∈ (sh.splitLow q).open1 := Finset.mem_insert_self q sh.open1
  rw [weight_eq (show q ∉ (sh.splitLow q).pin from hp), weight_eq hp,
    ind_neg (show ¬((sh.splitLow q).θ q = 1 ∧ q ∉ (sh.splitLow q).open1) from
      fun h => h.2 ho'),
    ind_neg (show ¬(sh.splitLow q).InZ q from fun h => (inZ_splitLow h).2 rfl),
    ind_pos ho',
    ind_neg (show ¬(q ∉ (sh.splitLow q).open1 ∧ 0 < (sh.splitLow q).θ q ∧
      (sh.splitLow q).θ q < 1) from fun h => h.1 ho'),
    ind_neg (show q ∉ sh.open1 from ho),
    ind_pos (show q ∉ sh.open1 ∧ 0 < sh.θ q ∧ sh.θ q < 1 from ⟨ho, h0, h1⟩)]
  omega

theorem measure_dropZ (hp : q ∉ sh.pin) (hz : sh.InZ q) : sh.dropZ.measure < sh.measure :=
  measure_lt q (fun _ _ => weight_le_of id rfl Iff.rfl fun h => absurd h not_inZ_dropZ)
    (weight_lt_of_inZ hp hp rfl Iff.rfl hz not_inZ_dropZ)

theorem measure_eraseZ (hp : q ∉ sh.pin) (hz : sh.InZ q) : (sh.eraseZ q).measure < sh.measure :=
  measure_lt q (fun _ _ => weight_le_of id rfl Iff.rfl fun h => (inZ_eraseZ h).1)
    (weight_lt_of_inZ hp hp rfl Iff.rfl hz fun h => (inZ_eraseZ h).2 rfl)

theorem measure_setθ (hp : q ∉ sh.pin) (ho : q ∉ sh.open1) (hθ : sh.θ q = 1) :
    (sh.setθ q 2).measure < sh.measure := by
  refine measure_lt q (fun q' e => weight_le_of id (update_of_ne e _ _) Iff.rfl id) ?_
  have hθ' : (sh.setθ q 2).θ q = 2 := update_self _ _ _
  rw [weight_eq (show q ∉ (sh.setθ q 2).pin from hp), weight_eq hp,
    ind_neg (show ¬((sh.setθ q 2).θ q = 1 ∧ q ∉ (sh.setθ q 2).open1) from
      fun h => by linarith [h.1]),
    ind_neg (show q ∉ (sh.setθ q 2).open1 from ho),
    ind_neg (show ¬(q ∉ (sh.setθ q 2).open1 ∧ 0 < (sh.setθ q 2).θ q ∧
      (sh.setθ q 2).θ q < 1) from fun h => by linarith [h.2.2]),
    ind_pos (show sh.θ q = 1 ∧ q ∉ sh.open1 from ⟨hθ, ho⟩)]
  have := ind_mono 4 (show (sh.setθ q 2).InZ q → sh.InZ q from id)
  omega

omit [Fintype Q] in
theorem wf_pinAt (hwf : sh.WF) : (sh.pinAt q).WF := fun q' ho hp =>
  hwf q' ho fun h => hp (Finset.mem_insert_of_mem h)

omit [Fintype Q] in
theorem wf_closeEnd (hwf : sh.WF) : (sh.closeEnd q).WF := by
  intro q' ho hp
  obtain ⟨e, ho'⟩ := Finset.mem_erase.mp ho
  obtain ⟨h1, h2⟩ := hwf q' ho' hp
  exact ⟨by rw [show (sh.closeEnd q).θ q' = sh.θ q' from update_of_ne e _ _]; exact h1, h2⟩

omit [Fintype Q] in
theorem wf_splitHigh (hwf : sh.WF) (ho : q ∉ sh.open1) : (sh.splitHigh q).WF := by
  intro q' ho' hp
  have e : q' ≠ q := fun e => ho (e ▸ ho')
  obtain ⟨h1, h2⟩ := hwf q' ho' hp
  exact ⟨by rw [sh.splitHigh_θ_ne e]; exact h1, fun Z hZ => h2 Z (sh.splitHigh_zr_some hZ).1⟩

omit [Fintype Q] in
theorem wf_splitLow (hwf : sh.WF) : (sh.splitLow q).WF := by
  intro q' ho' hp
  by_cases e : q' = q
  · rw [e]
    refine ⟨(sh.splitLow_θ_self q).ge, fun Z hZ => ?_⟩
    obtain ⟨Z₀, _, rfl⟩ := sh.splitLow_zr_some hZ
    exact Finset.notMem_erase q Z₀
  · have ho'' : q' ∈ sh.open1 := (Finset.mem_insert.mp ho').resolve_left e
    obtain ⟨h1, h2⟩ := hwf q' ho'' hp
    refine ⟨by rw [sh.splitLow_θ_ne e]; exact h1, fun Z hZ => ?_⟩
    obtain ⟨Z₀, hZ₀, rfl⟩ := sh.splitLow_zr_some hZ
    exact fun h => h2 Z₀ hZ₀ (Finset.mem_of_mem_erase h)

omit [Fintype Q] [DecidableEq Q] in
theorem wf_dropZ (hwf : sh.WF) : sh.dropZ.WF := fun q' ho hp =>
  ⟨(hwf q' ho hp).1, fun Z hZ => absurd hZ (by simp [dropZ])⟩

omit [Fintype Q] in
theorem wf_eraseZ (hwf : sh.WF) : (sh.eraseZ q).WF := by
  intro q' ho hp
  obtain ⟨h1, h2⟩ := hwf q' ho hp
  refine ⟨h1, fun Z hZ hq => ?_⟩
  exact (inZ_eraseZ (q := q) ⟨Z, hZ, hq⟩).1.elim fun Z₀ ⟨hZ₀, hq₀⟩ => h2 Z₀ hZ₀ hq₀

omit [Fintype Q] in
theorem wf_setθ (hwf : sh.WF) (ho : q ∉ sh.open1) (t : ℝ) : (sh.setθ q t).WF := by
  intro q' ho' hp
  have e : q' ≠ q := fun e => ho (e ▸ ho')
  obtain ⟨h1, h2⟩ := hwf q' ho' hp
  exact ⟨by rw [show (sh.setθ q t).θ q' = sh.θ q' from update_of_ne e _ _]; exact h1, h2⟩

variable {R : Finset Q}

omit [Fintype Q] in
theorem inv_pinAt (hinv : sh.Inv R) : (sh.pinAt q).Inv R := hinv

omit [Fintype Q] in
theorem inv_closeEnd (hinv : sh.Inv R) (hθ : 1 ≤ sh.θ q) : (sh.closeEnd q).Inv R := by
  refine ⟨hinv.1, fun hn => ?_⟩
  obtain ⟨q', hq', hle⟩ := hinv.2 hn
  have e : q' ≠ q := fun e => by rw [e] at hle; linarith
  exact ⟨q', hq', by rw [show (sh.closeEnd q).θ q' = sh.θ q' from update_of_ne e _ _]; exact hle⟩

omit [Fintype Q] in
theorem inv_splitHigh (hinv : sh.Inv R) : (sh.splitHigh q).Inv R := by
  refine ⟨fun Z hZ => hinv.1 Z (sh.splitHigh_zr_some hZ).1, fun hn => ?_⟩
  by_cases hz : sh.InZ q
  · obtain ⟨Z, hZ, hq⟩ := hz
    exact ⟨q, hinv.1 Z hZ hq, (sh.splitHigh_θ_self q).le⟩
  · rw [Shape.splitHigh_zr, ite_eq_right hz] at hn
    obtain ⟨q', hq', hle⟩ := hinv.2 hn
    refine ⟨q', hq', ?_⟩
    by_cases e : q' = q
    · rw [e, sh.splitHigh_θ_self q]
    · rw [sh.splitHigh_θ_ne e]
      exact hle

omit [Fintype Q] in
theorem inv_splitLow (hinv : sh.Inv R) (h0 : 0 < sh.θ q) : (sh.splitLow q).Inv R := by
  refine ⟨fun Z hZ => ?_, fun hn => ?_⟩
  · obtain ⟨Z₀, hZ₀, rfl⟩ := sh.splitLow_zr_some hZ
    exact (Finset.erase_subset q Z₀).trans (hinv.1 Z₀ hZ₀)
  · have hn' : sh.zr = none := by
      rw [Shape.splitLow_zr] at hn
      exact Option.map_eq_none_iff.mp hn
    obtain ⟨q', hq', hle⟩ := hinv.2 hn'
    have e : q' ≠ q := fun e => by rw [e] at hle; linarith
    exact ⟨q', hq', by rw [sh.splitLow_θ_ne e]; exact hle⟩

omit [Fintype Q] [DecidableEq Q] in
theorem inv_dropZ (hinv : sh.Inv R) {Z : Finset Q} (hZ : sh.zr = some Z) (hq : q ∈ Z)
    (h0 : sh.θ q ≤ 0) : sh.dropZ.Inv R :=
  ⟨fun Z' hZ' => absurd hZ' (by simp [dropZ]), fun _ => ⟨q, hinv.1 Z hZ hq, h0⟩⟩

omit [Fintype Q] in
theorem inv_eraseZ (hinv : sh.Inv R) {Z : Finset Q} (hZ : sh.zr = some Z) :
    (sh.eraseZ q).Inv R := by
  have hZ' : (sh.eraseZ q).zr = some (Z.erase q) := by
    change sh.zr.map (·.erase q) = _
    rw [hZ]
    rfl
  refine ⟨fun Z' h => ?_, fun h => absurd (hZ'.symm.trans h) (by simp)⟩
  obtain rfl : Z.erase q = Z' := Option.some.inj (hZ'.symm.trans h)
  exact (Finset.erase_subset q Z).trans (hinv.1 Z hZ)

omit [Fintype Q] in
theorem inv_setθ (hinv : sh.Inv R) (hθ : sh.θ q = 1) : (sh.setθ q 2).Inv R := by
  refine ⟨hinv.1, fun hn => ?_⟩
  obtain ⟨q', hq', hle⟩ := hinv.2 hn
  have e : q' ≠ q := fun e => by rw [e] at hle; linarith
  exact ⟨q', hq', by rw [show (sh.setθ q 2).θ q' = sh.θ q' from update_of_ne e _ _]; exact hle⟩

theorem base_active (hinv : sh.Inv R) (hv : ¬ sh.Vanish 1) : ∃ q ∈ R, q ∈ sh.act 1 := by
  cases h : sh.zr with
  | none =>
    obtain ⟨q, hq, hle⟩ := hinv.2 h
    exact ⟨q, hq, sh.mem_act.mpr (hle.trans (unitInterval.nonneg _))⟩
  | some Z =>
    have hn : ¬ ∀ q ∈ Z, (sh.proj 1 q : ℝ) ≤ sh.θ q := fun H => hv (Or.inr ⟨Z, h, H⟩)
    push Not at hn
    obtain ⟨q, hq, hlt⟩ := hn
    exact ⟨q, hinv.1 Z h hq, sh.mem_act.mpr hlt.le⟩

end Shape

theorem sections_vanishing (hsusp : SuspendStep.{v}) {E : Type v} [NonUnitalNormedRing E]
    [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [CompleteSpace E]
    (𝒜 : Finset Q → NonUnitalSubalgebra ℂ E) (h𝒜c : ∀ S, IsClosed (𝒜 S : Set E))
    (hanti : ∀ {S T : Finset Q}, S ⊆ T → 𝒜 T ≤ 𝒜 S) (R : Finset Q)
    (hK : ∀ S : Finset Q, (∃ q ∈ R, q ∈ S) → ∀ j : ℤ, Subsingleton (NonUnitalK ℂ («I» := 𝒜 S) j))
    (sh : Shape Q) (hwf : sh.WF) (hinv : sh.Inv R) (j : ℤ) :
    TrivialK (sections 𝒜 sh) j := by
  suffices H : ∀ N (sh : Shape Q), sh.measure = N → sh.WF → sh.Inv R → ∀ j : ℤ,
      TrivialK (sections 𝒜 sh) j from H _ sh rfl hwf hinv j
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro sh hN hwf hinv j
  have IH : ∀ sh' : Shape Q, sh'.measure < sh.measure → sh'.WF → sh'.Inv R → ∀ j : ℤ,
      TrivialK (sections 𝒜 sh') j :=
    fun sh' h => ih _ (hN ▸ h) sh' rfl
  by_cases hall : ∀ q, q ∈ sh.pin
  · exact stepBase sh hall j fun hv => hK _ (Shape.base_active hinv hv) j
  push Not at hall
  obtain ⟨q, hp⟩ := hall
  by_cases ho : q ∈ sh.open1
  · obtain ⟨hθ, hZ⟩ := hwf q ho hp
    have hz : ¬ sh.InZ q := fun ⟨Z, hZ', hq⟩ => hZ Z hZ' hq
    exact stepPin h𝒜c hanti sh q hp ho hθ hz j
      (IH _ (Shape.measure_closeEnd hp ho) (Shape.wf_closeEnd hwf) (Shape.inv_closeEnd hinv hθ) j)
      (IH _ (Shape.measure_pinAt hp) (Shape.wf_pinAt hwf) (Shape.inv_pinAt hinv) j)
  by_cases h01 : 0 < sh.θ q ∧ sh.θ q < 1
  · exact stepSplit h𝒜c hanti sh q hp h01.1 h01.2 j
      (IH _ (Shape.measure_splitHigh hp ho h01.1 h01.2) (Shape.wf_splitHigh hwf ho)
        (Shape.inv_splitHigh hinv) j)
      (IH _ (Shape.measure_splitLow hp ho h01.1 h01.2) (Shape.wf_splitLow hwf)
        (Shape.inv_splitLow hinv h01.1) j)
  by_cases hz : sh.InZ q
  · obtain ⟨Z, hZ, hqZ⟩ := hz
    by_cases h0 : sh.θ q ≤ 0
    · rw [sections_dropZ sh q hp hZ hqZ h0]
      exact IH _ (Shape.measure_dropZ hp ⟨Z, hZ, hqZ⟩) (Shape.wf_dropZ hwf)
        (Shape.inv_dropZ hinv hZ hqZ h0) j
    · have h1 : 1 ≤ sh.θ q := by
        by_contra h
        exact h01 ⟨lt_of_not_ge h0, lt_of_not_ge h⟩
      rw [sections_eraseZ sh q hp hZ h1]
      exact IH _ (Shape.measure_eraseZ hp ⟨Z, hZ, hqZ⟩) (Shape.wf_eraseZ hwf)
        (Shape.inv_eraseZ hinv hZ) j
  by_cases h1 : sh.θ q = 1
  · rw [sections_setθ hanti sh q hp ho h1]
    exact IH _ (Shape.measure_setθ hp ho h1) (Shape.wf_setθ hwf ho 2) (Shape.inv_setθ hinv h1) j
  · have hc : sh.θ q ≤ 0 ∨ 1 < sh.θ q := by
      by_contra h
      push Not at h
      exact h01 ⟨h.1, lt_of_le_of_ne h.2 h1⟩
    have hS := @hsusp Q (by infer_instance) (by infer_instance) E
      (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)
      𝒜 h𝒜c sh q hp ho hc hz
    have hPin := IH (sh.pinAt q) (Shape.measure_pinAt hp) (Shape.wf_pinAt hwf) (Shape.inv_pinAt hinv)
    exact @hS hPin j

end Bost.Graph.Cells
