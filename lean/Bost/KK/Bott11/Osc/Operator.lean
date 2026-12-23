module

public import Bost.KK.Bott11.Osc.Basis
public import Bost.KK.Bott11.Osc.Shift
public import Bost.Amenable.HermiteLadder
public import Bost.KK.BottDirac.SpinMatrix
public import Bost.KK.Bott11.Plane.Operator

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace
open ContinuousLinearMap Bost.Amenable

namespace Bost.KK.Bott11.Osc

def flipFun (j : Fin 2) (i : Index) : Index :=
  if j ∈ i.2 then (up j i.1, i.2.erase j)
  else if i.1 j ≠ 0 then (dn j i.1, insert j i.2) else i

theorem flipFun_of_mem {j : Fin 2} {i : Index} (h : j ∈ i.2) :
    flipFun j i = (up j i.1, i.2.erase j) := ite_eq_left h

theorem flipFun_of_lower {j : Fin 2} {i : Index} (h : j ∉ i.2) (h' : i.1 j ≠ 0) :
    flipFun j i = (dn j i.1, insert j i.2) := (ite_eq_right h).trans (ite_eq_left h')

theorem flipFun_of_fixed {j : Fin 2} {i : Index} (h : j ∉ i.2) (h' : i.1 j = 0) :
    flipFun j i = i := (ite_eq_right h).trans (ite_eq_right (not_not.mpr h'))

theorem flipFun_involutive (j : Fin 2) : Function.Involutive (flipFun j) := by
  rintro ⟨α, s⟩
  by_cases h : j ∈ s
  · have h' : up j α j ≠ 0 := by rw [up_apply_self]; omega
    rw [flipFun_of_mem (i := (α, s)) h,
      flipFun_of_lower (i := (up j α, s.erase j)) (Finset.notMem_erase j s) h', dn_up,
      Finset.insert_erase h]
  · by_cases h' : α j = 0
    · have e : flipFun j (α, s) = (α, s) := flipFun_of_fixed h h'
      rw [e, e]
    · rw [flipFun_of_lower (i := (α, s)) h h',
        flipFun_of_mem (i := (dn j α, insert j s)) (Finset.mem_insert_self j s), up_dn h',
        Finset.erase_insert h]

theorem flipFun_fst_ne {j k : Fin 2} (h : k ≠ j) (i : Index) : (flipFun j i).1 k = i.1 k := by
  unfold flipFun
  split_ifs <;> simp [up, dn, Function.update_of_ne h]

theorem flipFun_fst_self (j : Fin 2) (i : Index) :
    (flipFun j i).1 j = if j ∈ i.2 then i.1 j + 1 else i.1 j - 1 := by
  unfold flipFun
  split_ifs with h h'
  · exact up_apply_self j i.1
  · simp [dn]
  · omega

theorem flipFun_mem_ne {j k : Fin 2} (h : k ≠ j) (i : Index) : k ∈ (flipFun j i).2 ↔ k ∈ i.2 := by
  unfold flipFun
  split_ifs <;> simp [Finset.mem_erase, Finset.mem_insert, h]

theorem flipFun_mem_self (j : Fin 2) (i : Index) :
    j ∈ (flipFun j i).2 ↔ j ∉ i.2 ∧ i.1 j ≠ 0 := by
  unfold flipFun
  split_ifs with h h'
  · simp [h]
  · simp [h, h']
  · simp [h, h']

def level (j : Fin 2) (i : Index) : ℕ := i.1 j + if j ∈ i.2 then 1 else 0

def energy (i : Index) : ℝ := 2 * ((level 0 i : ℝ) + (level 1 i : ℝ))

theorem energy_nonneg (i : Index) : 0 ≤ energy i := by unfold energy; positivity

theorem level_flip (j k : Fin 2) (i : Index) : level k (flipFun j i) = level k i := by
  unfold level
  by_cases hk : k = j
  · subst hk
    rw [flipFun_fst_self]
    simp only [flipFun_mem_self]
    by_cases h : k ∈ i.2
    · simp [h]
    · by_cases h' : i.1 k = 0
      · simp [h, h']
      · simp only [h, h', not_false_eq_true, ne_eq, and_self, ite_true, ite_false]
        omega
  · rw [flipFun_fst_ne hk]
    simp only [flipFun_mem_ne hk]

theorem energy_flip (j : Fin 2) (i : Index) : energy (flipFun j i) = energy i := by
  rw [energy, energy, level_flip, level_flip]

def sign (j : Fin 2) (s : Occ) : ℝ := if j = 1 ∧ 0 ∈ s then -1 else 1

theorem abs_sign (j : Fin 2) (s : Occ) : |sign j s| = 1 := by
  unfold sign
  split_ifs <;> norm_num

theorem sign_flip_same (j : Fin 2) (i : Index) : sign j (flipFun j i).2 = sign j i.2 := by
  have h0 : j = 1 → ((0 : Fin 2) ∈ (flipFun j i).2 ↔ 0 ∈ i.2) := by
    rintro rfl
    exact flipFun_mem_ne (by decide) i
  unfold sign
  exact if_congr (and_congr_right h0) rfl rfl

theorem flip_commute (i : Index) : flipFun 0 (flipFun 1 i) = flipFun 1 (flipFun 0 i) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine Prod.ext (funext fun k => ?_) (Finset.ext fun k => ?_)
  · fin_cases k
    · change (flipFun 0 (flipFun 1 i)).1 0 = (flipFun 1 (flipFun 0 i)).1 0
      simp only [flipFun_fst_self, flipFun_fst_ne h01, flipFun_mem_ne h01]
    · change (flipFun 0 (flipFun 1 i)).1 1 = (flipFun 1 (flipFun 0 i)).1 1
      simp only [flipFun_fst_self, flipFun_fst_ne h10, flipFun_mem_ne h10]
  · fin_cases k
    · change (0 : Fin 2) ∈ (flipFun 0 (flipFun 1 i)).2 ↔ 0 ∈ (flipFun 1 (flipFun 0 i)).2
      simp only [flipFun_mem_self, flipFun_mem_ne h01, flipFun_fst_ne h01]
    · change (1 : Fin 2) ∈ (flipFun 0 (flipFun 1 i)).2 ↔ 1 ∈ (flipFun 1 (flipFun 0 i)).2
      simp only [flipFun_mem_self, flipFun_mem_ne h10, flipFun_fst_ne h10]

def ladderWeight (g : ℝ → ℝ) (j : Fin 2) (i : Index) : ℝ :=
  sign j i.2 * Real.sqrt (2 * level j i) * g (energy i)

theorem ladderWeight_flip (g : ℝ → ℝ) (j : Fin 2) (i : Index) :
    ladderWeight g j (flipFun j i) = ladderWeight g j i := by
  rw [ladderWeight, ladderWeight, sign_flip_same, level_flip, energy_flip]

theorem two_level_le (j : Fin 2) (i : Index) : 2 * (level j i : ℝ) ≤ energy i := by
  have h0 : (0 : ℝ) ≤ level 0 i := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ level 1 i := Nat.cast_nonneg _
  unfold energy
  fin_cases j <;> simp

theorem abs_ladderWeight_le (g : ℝ → ℝ) (j : Fin 2) (i : Index) :
    |ladderWeight g j i| ≤ Real.sqrt (energy i) * |g (energy i)| := by
  rw [ladderWeight, abs_mul, abs_mul, abs_sign, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (two_level_le j i)) (abs_nonneg _)

structure Profile where
  toFun : ℝ → ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  le_bound : ∀ t, 0 ≤ t → Real.sqrt t * |toFun t| ≤ bound

theorem abs_ladderWeight_bound (g : Profile) (j : Fin 2) (i : Index) :
    |ladderWeight g.toFun j i| ≤ g.bound :=
  (abs_ladderWeight_le _ j i).trans (g.le_bound _ (energy_nonneg i))

def ladderTerm (g : Profile) (j : Fin 2) : HZ →L[ℝ] HZ :=
  shift basis (flipFun j) (flipFun_involutive j).injective (ladderWeight g.toFun j) g.bound
    g.bound_nonneg (abs_ladderWeight_bound g j)

def ladder (g : Profile) : HZ →L[ℝ] HZ := ladderTerm g 0 + ladderTerm g 1

theorem repr_ladder (g : Profile) (x : HZ) (i : Index) :
    basis.repr (ladder g x) i = ladderWeight g.toFun 0 i * basis.repr x (flipFun 0 i) +
      ladderWeight g.toFun 1 i * basis.repr x (flipFun 1 i) := by
  have h : basis.repr (ladder g x) i =
      basis.repr (ladderTerm g 0 x) i + basis.repr (ladderTerm g 1 x) i := by
    change basis.repr (ladderTerm g 0 x + ladderTerm g 1 x) i = _
    rw [map_add]
    rfl
  rw [h, ladderTerm, ladderTerm, repr_shift, repr_shift]

theorem ladder_basis (g : Profile) (k : Index) :
    ladder g (basis k) = ladderWeight g.toFun 0 k • basis (flipFun 0 k) +
      ladderWeight g.toFun 1 k • basis (flipFun 1 k) := by
  change ladderTerm g 0 (basis k) + ladderTerm g 1 (basis k) = _
  rw [ladderTerm, ladderTerm, shift_basis basis _ (flipFun_involutive 0),
    shift_basis basis _ (flipFun_involutive 1), ladderWeight_flip, ladderWeight_flip]

theorem ladder_selfAdjoint (g : Profile) (x y : HZ) :
    ⟪ladder g x, y⟫_ℝ = ⟪x, ladder g y⟫_ℝ := by
  change ⟪ladderTerm g 0 x + ladderTerm g 1 x, y⟫_ℝ =
    ⟪x, ladderTerm g 0 y + ladderTerm g 1 y⟫_ℝ
  rw [inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·)
    (shift_selfAdjoint basis _ (flipFun_involutive 0) _ _ _ _ (ladderWeight_flip _ 0) x y)
    (shift_selfAdjoint basis _ (flipFun_involutive 1) _ _ _ _ (ladderWeight_flip _ 1) x y)

theorem cross_weight (g : ℝ → ℝ) (i : Index) :
    ladderWeight g 0 i * ladderWeight g 1 (flipFun 0 i) +
      ladderWeight g 1 i * ladderWeight g 0 (flipFun 1 i) = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0 : ladderWeight g 0 (flipFun 1 i) = ladderWeight g 0 i := by
    rw [ladderWeight, ladderWeight, level_flip, energy_flip]
    simp [sign]
  have h1 : ladderWeight g 1 (flipFun 0 i) =
      sign 1 (flipFun 0 i).2 * Real.sqrt (2 * level 1 i) * g (energy i) := by
    rw [ladderWeight, level_flip, energy_flip]
  rw [h0, h1]
  by_cases hfix : (0 : Fin 2) ∉ i.2 ∧ i.1 0 = 0
  · have : ladderWeight g 0 i = 0 := by
      simp [ladderWeight, level, hfix.1, hfix.2]
    rw [this, zero_mul, mul_zero, add_zero]
  · have hs : sign 1 (flipFun 0 i).2 = -sign 1 i.2 := by
      obtain ⟨α, s⟩ := i
      by_cases h : (0 : Fin 2) ∈ s
      · rw [flipFun_of_mem h]
        simp [sign, h]
      · have h' : α 0 ≠ 0 := fun e => hfix ⟨h, e⟩
        rw [flipFun_of_lower h h']
        simp [sign, h]
    rw [hs, ladderWeight, ladderWeight]
    ring

theorem sum_ladderWeight_sq (g : ℝ → ℝ) (i : Index) :
    ladderWeight g 0 i * ladderWeight g 0 i + ladderWeight g 1 i * ladderWeight g 1 i =
      energy i * g (energy i) ^ 2 := by
  have h (j : Fin 2) : ladderWeight g j i * ladderWeight g j i =
      2 * level j i * g (energy i) ^ 2 := by
    have hs : sign j i.2 * sign j i.2 = 1 := by
      unfold sign
      split_ifs <;> norm_num
    have hr := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * level j i by positivity)
    unfold ladderWeight
    linear_combination (Real.sqrt (2 * level j i) * Real.sqrt (2 * level j i) *
      g (energy i) ^ 2) * hs + g (energy i) ^ 2 * hr
  rw [h, h]
  unfold energy
  ring

theorem repr_ladder_ladder (g : Profile) (x : HZ) (i : Index) :
    basis.repr (ladder g (ladder g x)) i =
      (energy i * g.toFun (energy i) ^ 2) * basis.repr x i := by
  rw [repr_ladder, repr_ladder, repr_ladder, flipFun_involutive 0 i, flipFun_involutive 1 i,
    flip_commute, ladderWeight_flip, ladderWeight_flip, ← sum_ladderWeight_sq]
  linear_combination basis.repr x (flipFun 1 (flipFun 0 i)) * cross_weight g.toFun i

theorem finite_energy (M : ℝ) : {i : Index | energy i ≤ M}.Finite := by
  let k : ℕ := ⌈max 0 M⌉₊
  have hfin : ((Set.univ : Set (Fin 2 → Fin (k + 1))) ×ˢ (Set.univ : Set Occ)).Finite :=
    Set.finite_univ.prod Set.finite_univ
  refine (hfin.image (fun v => ((fun j => (v.1 j).val), v.2))).subset ?_
  rintro ⟨α, s⟩ hi
  have H (j : Fin 2) : α j ≤ k := by
    have h : (level j (α, s) : ℝ) ≤ M := by
      have h2 := two_level_le j (α, s)
      have h0 : (0 : ℝ) ≤ level j (α, s) := Nat.cast_nonneg _
      exact le_trans (by linarith) hi
    have hk : M ≤ (k : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have h' : (α j : ℝ) ≤ level j (α, s) := by
      exact_mod_cast Nat.le_add_right (α j) _
    exact_mod_cast h'.trans (h.trans hk)
  exact ⟨(fun j => ⟨α j, Nat.lt_succ_of_le (H j)⟩, s), ⟨Set.mem_univ _, Set.mem_univ _⟩, rfl⟩

def diag (d : Index → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) : HZ →L[ℝ] HZ :=
  shift basis id Function.injective_id d C hC hd

theorem repr_diag (d : Index → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) (x : HZ)
    (i : Index) : basis.repr (diag d C hC hd x) i = d i * basis.repr x i :=
  repr_shift basis id Function.injective_id d C hC hd x i

theorem ladder_compact (g : Profile)
    (h : ∀ ε > 0, ∃ M, ∀ t, 0 ≤ t → ε < Real.sqrt t * |g.toFun t| → t ≤ M) :
    IsCompactOperator (ladder g) := by
  have hj (j : Fin 2) : IsCompactOperator (ladderTerm g j) := by
    refine shift_compact basis _ _ _ _ _ _ fun ε hε => ?_
    obtain ⟨M, hM⟩ := h ε hε
    exact (finite_energy M).subset fun i hi =>
      hM _ (energy_nonneg i) (lt_of_lt_of_le hi (abs_ladderWeight_le _ j i))
  exact (hj 0).add (hj 1)

def boundedProfile : Profile where
  toFun t := (Real.sqrt (1 + t))⁻¹
  bound := 1
  bound_nonneg := zero_le_one
  le_bound t ht := by
    have h : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
    rw [abs_of_pos (inv_pos.mpr h), ← div_eq_mul_inv, div_le_one h]
    exact Real.sqrt_le_sqrt (by linarith)

def phaseProfile : Profile where
  toFun t := (Real.sqrt t)⁻¹
  bound := 1
  bound_nonneg := zero_le_one
  le_bound t _ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_inv_le_one

def resolventProfile (a : ℝ) (ha : 0 < a) : Profile where
  toFun t := (a ^ 2 + t)⁻¹
  bound := a⁻¹
  bound_nonneg := inv_nonneg.mpr ha.le
  le_bound t ht := by
    have hd : 0 < a ^ 2 + t := by positivity
    rw [abs_of_pos (inv_pos.mpr hd), ← div_eq_mul_inv, div_le_iff₀ hd, inv_mul_eq_div,
      le_div_iff₀ ha]
    nlinarith [Real.sq_sqrt ht, sq_nonneg (a - Real.sqrt t)]

def operator : HZ →L[ℝ] HZ := ladder boundedProfile

def phase : HZ →L[ℝ] HZ := ladder phaseProfile

def resolventD (a : ℝ) (ha : 0 < a) : HZ →L[ℝ] HZ := ladder (resolventProfile a ha)

theorem abs_resolventWeight_le (a : ℝ) (ha : 0 < a) (i : Index) :
    |(a ^ 2 + energy i)⁻¹| ≤ (a ^ 2)⁻¹ := by
  have hd : 0 < a ^ 2 + energy i := by
    have := energy_nonneg i
    positivity
  rw [abs_of_pos (inv_pos.mpr hd)]
  exact inv_anti₀ (pow_pos ha 2) (by linarith [energy_nonneg i])

def resolvent (a : ℝ) (ha : 0 < a) : HZ →L[ℝ] HZ :=
  diag (fun i => (a ^ 2 + energy i)⁻¹) (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a))
    (abs_resolventWeight_le a ha)

theorem repr_resolvent (a : ℝ) (ha : 0 < a) (x : HZ) (i : Index) :
    basis.repr (resolvent a ha x) i = (a ^ 2 + energy i)⁻¹ * basis.repr x i :=
  repr_diag _ _ _ _ x i

theorem resolvent_compact (a : ℝ) (ha : 0 < a) : IsCompactOperator (resolvent a ha) := by
  refine diag_compact basis _ _ _ _ fun ε hε => ?_
  refine (finite_energy ε⁻¹).subset fun i hi => ?_
  have hd : 0 < a ^ 2 + energy i := by
    have := energy_nonneg i
    positivity
  change ε < |(a ^ 2 + energy i)⁻¹| at hi
  rw [abs_of_pos (inv_pos.mpr hd), lt_inv_comm₀ hε hd] at hi
  change energy i ≤ ε⁻¹
  linarith [sq_nonneg a]

theorem resolventD_compact (a : ℝ) (ha : 0 < a) : IsCompactOperator (resolventD a ha) := by
  refine ladder_compact _ fun ε hε => ⟨(ε⁻¹) ^ 2, fun t ht h => ?_⟩
  have hd : 0 < a ^ 2 + t := by positivity
  change ε < Real.sqrt t * |(a ^ 2 + t)⁻¹| at h
  rw [abs_of_pos (inv_pos.mpr hd), ← div_eq_mul_inv, lt_div_iff₀ hd] at h
  have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
  have h1 : ε * Real.sqrt t < 1 := by
    rcases (Real.sqrt_nonneg t).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact one_pos
    · have h2 : ε * Real.sqrt t * Real.sqrt t < 1 * Real.sqrt t := by
        nlinarith [sq_nonneg a]
      exact lt_of_mul_lt_mul_right h2 h0.le
  have h3 : Real.sqrt t ≤ ε⁻¹ := by
    rw [← one_div, le_div_iff₀ hε, mul_comm]
    exact h1.le
  calc
    t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht).symm
    _ ≤ (ε⁻¹) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2

theorem operator_defect : 1 - operator * operator = resolvent 1 zero_lt_one := by
  refine ContinuousLinearMap.ext fun x => repr_ext basis fun i => ?_
  change basis.repr (x - ladder boundedProfile (ladder boundedProfile x)) i = _
  have h : basis.repr (x - ladder boundedProfile (ladder boundedProfile x)) i =
      basis.repr x i - basis.repr (ladder boundedProfile (ladder boundedProfile x)) i := by
    rw [map_sub]
    rfl
  rw [h, repr_ladder_ladder, repr_resolvent]
  have hN := energy_nonneg i
  have hd : 0 < 1 + energy i := by linarith
  change basis.repr x i - (energy i * ((Real.sqrt (1 + energy i))⁻¹) ^ 2) * basis.repr x i = _
  rw [inv_pow, Real.sq_sqrt hd.le, one_pow]
  field_simp
  ring

def vacuumIndex : Index := (0, ∅)

def vacuum : HZ := basis vacuumIndex

theorem norm_vacuum : ‖vacuum‖ = 1 := basis.orthonormal.1 _

theorem energy_eq_zero_iff (i : Index) : energy i = 0 ↔ i = vacuumIndex := by
  obtain ⟨α, s⟩ := i
  constructor
  · intro h
    have hl (j : Fin 2) : level j (α, s) = 0 := by
      have h2 := two_level_le j (α, s)
      have h0 : (0 : ℝ) ≤ level j (α, s) := Nat.cast_nonneg _
      rw [h] at h2
      exact_mod_cast (show (level j (α, s) : ℝ) = 0 by linarith)
    have hα : α = 0 := funext fun j => by
      have := hl j
      unfold level at this
      exact Nat.eq_zero_of_add_eq_zero_right this
    have hs : s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
      have := hl j
      simp [level, hj] at this
    rw [hα, hs]
    rfl
  · intro h
    rw [h]
    simp [energy, level, vacuumIndex]

theorem ladderWeight_vacuum (g : ℝ → ℝ) (j : Fin 2) : ladderWeight g j vacuumIndex = 0 := by
  simp [ladderWeight, level, vacuumIndex]

theorem ladder_vacuum (g : Profile) : ladder g vacuum = 0 := by
  rw [vacuum, ladder_basis, ladderWeight_vacuum, ladderWeight_vacuum, zero_smul, zero_smul,
    add_zero]

theorem phase_square : phase * phase = 1 - InnerProductSpace.rankOne ℝ vacuum vacuum := by
  refine ContinuousLinearMap.ext fun x => repr_ext basis fun i => ?_
  change basis.repr (ladder phaseProfile (ladder phaseProfile x)) i =
    basis.repr (x - ⟪vacuum, x⟫_ℝ • vacuum) i
  have h : basis.repr (x - ⟪vacuum, x⟫_ℝ • vacuum) i =
      basis.repr x i - ⟪vacuum, x⟫_ℝ * basis.repr vacuum i := by
    rw [map_sub, map_smul]
    rfl
  have hv : ⟪vacuum, x⟫_ℝ = basis.repr x vacuumIndex := (basis.repr_apply_apply x _).symm
  have he : basis.repr vacuum i = lp.single (E := fun _ : Index => ℝ) 2 vacuumIndex 1 i := by
    rw [vacuum, basis.repr_self]
  rw [h, repr_ladder_ladder, hv, he]
  change (energy i * ((Real.sqrt (energy i))⁻¹) ^ 2) * basis.repr x i = _
  rw [inv_pow, Real.sq_sqrt (energy_nonneg i)]
  by_cases hi : i = vacuumIndex
  · subst hi
    rw [(energy_eq_zero_iff _).mpr rfl, lp.single_apply_self]
    ring
  · rw [mul_inv_cancel₀ (fun h0 => hi ((energy_eq_zero_iff _).mp h0)),
      lp.single_apply_ne _ _ _ hi]
    ring

theorem phase_difference_compact : IsCompactOperator (phase - operator) := by
  let g : Profile :=
    { toFun := fun t => (Real.sqrt t)⁻¹ - (Real.sqrt (1 + t))⁻¹
      bound := 1 + 1
      bound_nonneg := by norm_num
      le_bound := fun t ht => by
        refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.sqrt_nonneg t)).trans ?_
        rw [mul_add]
        exact add_le_add (phaseProfile.le_bound t ht) (boundedProfile.le_bound t ht) }
  have he : phase - operator = ladder g := by
    refine ContinuousLinearMap.ext fun x => repr_ext basis fun i => ?_
    change basis.repr (ladder phaseProfile x - ladder boundedProfile x) i = _
    have h : basis.repr (ladder phaseProfile x - ladder boundedProfile x) i =
        basis.repr (ladder phaseProfile x) i - basis.repr (ladder boundedProfile x) i := by
      rw [map_sub]
      rfl
    rw [h, repr_ladder, repr_ladder, repr_ladder]
    change _ = ladderWeight g.toFun 0 i * _ + ladderWeight g.toFun 1 i * _
    simp only [ladderWeight, g, phaseProfile, boundedProfile]
    ring
  rw [he]
  refine ladder_compact _ fun ε hε => ⟨ε⁻¹, fun t ht h => ?_⟩
  change ε < Real.sqrt t * |(Real.sqrt t)⁻¹ - (Real.sqrt (1 + t))⁻¹| at h
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0]
    exact inv_nonneg.mpr hε.le
  have ha : 0 < Real.sqrt t := Real.sqrt_pos.mpr h0
  have hb : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  have hab : Real.sqrt t ≤ Real.sqrt (1 + t) := Real.sqrt_le_sqrt (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ ha hab)), mul_sub, mul_inv_cancel₀ ha.ne',
    ← div_eq_mul_inv] at h
  have hr0 : 0 ≤ Real.sqrt t / Real.sqrt (1 + t) := div_nonneg ha.le hb.le
  have hr1 : Real.sqrt t / Real.sqrt (1 + t) ≤ 1 := (div_le_one hb).mpr hab
  have hsq : (Real.sqrt t / Real.sqrt (1 + t)) ^ 2 = t / (1 + t) := by
    rw [div_pow, Real.sq_sqrt ht, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + t)]
  have h1 : ε < 1 - t / (1 + t) := by
    rw [← hsq]
    nlinarith
  have h2 : 1 - t / (1 + t) = (1 + t)⁻¹ := by
    have : (1 : ℝ) + t ≠ 0 := by linarith
    field_simp
    ring
  rw [h2, lt_inv_comm₀ hε (by linarith : (0 : ℝ) < 1 + t)] at h1
  linarith

def parityWeight (i : Index) : ℝ := (-1) ^ i.2.card

def gradeMatrix : Fin 2 → Fin 2 → (Plane.HS ℝ →L[ℝ] Plane.HS ℝ) :=
  fun a b => (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) a b • Plane.gamma ℝ

def grading : HZ →L[ℝ] HZ := BottDirac.opMatrix gradeMatrix

theorem gamma_apply (y : Plane.HS ℝ) (b : Fin 2) : Plane.gamma ℝ y b = (-1 : ℝ) ^ (b : ℕ) • y b := by
  rw [Plane.gamma, Plane.tensorMat_apply, Fin.sum_univ_two]
  fin_cases b <;> simp [Plane.parityUnit]

theorem grading_apply (x : HZ) (a b : Fin 2) :
    grading x a b = ((-1 : ℝ) ^ (a : ℕ) * (-1) ^ (b : ℕ)) • x a b := by
  have h : grading x a = (-1 : ℝ) ^ (a : ℕ) • Plane.gamma ℝ (x a) := by
    rw [grading, BottDirac.opMatrix_apply, Fin.sum_univ_two]
    fin_cases a <;> simp [gradeMatrix]
  rw [h, PiLp.smul_apply, gamma_apply, smul_smul]

theorem sign_spinTable (s : Occ) (a b : Fin 2) :
    ((-1 : ℝ) ^ (a : ℕ) * (-1) ^ (b : ℕ)) * spinTable s a b = (-1) ^ s.card * spinTable s a b := by
  have h0 : ({0} : Occ).card = 1 := by decide
  have h1 : ({1} : Occ).card = 1 := by decide
  have h2 : ({0, 1} : Occ).card = 2 := by decide
  rcases occ_cases s with rfl | rfl | rfl | rfl <;> fin_cases a <;> fin_cases b <;>
    simp [spinTable_empty, spinTable_zero, spinTable_one, spinTable_both, h0, h1, h2]

theorem grading_basis (i : Index) : grading (basis i) = parityWeight i • basis i := by
  rw [basis_apply]
  refine PiLp.ext fun a => PiLp.ext fun b => ?_
  rw [grading_apply, PiLp.smul_apply, PiLp.smul_apply, basisVec_apply, smul_smul, smul_smul]
  congr 1
  unfold parityWeight spinCoeff
  linear_combination (twist i.1 * (Real.sqrt 2)⁻¹) * sign_spinTable i.2 a b

theorem basis_dense : (Submodule.span ℝ (Set.range basis)).topologicalClosure = ⊤ :=
  basis.dense_span

theorem ext_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S T : HZ →L[ℝ] F}
    (h : ∀ i, S (basis i) = T (basis i)) : S = T := by
  apply ContinuousLinearMap.ext_on (s := Set.range basis)
  · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, basis_dense, Submodule.top_coe]
  · rintro _ ⟨i, rfl⟩
    exact h i

theorem parityWeight_mul_self (i : Index) : parityWeight i * parityWeight i = 1 := by
  rw [parityWeight, ← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem grading_square : grading * grading = 1 := by
  refine ext_basis fun i => ?_
  change grading (grading (basis i)) = basis i
  rw [grading_basis, map_smul, grading_basis, smul_smul, parityWeight_mul_self, one_smul]

theorem grading_selfAdjoint (x y : HZ) : ⟪grading x, y⟫_ℝ = ⟪x, grading y⟫_ℝ := by
  rw [inner_HZ, inner_HZ]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [grading_apply, grading_apply, real_inner_smul_left, real_inner_smul_right]

theorem parityWeight_flip (j : Fin 2) (i : Index) (h : flipFun j i ≠ i) :
    parityWeight (flipFun j i) = -parityWeight i := by
  obtain ⟨α, s⟩ := i
  by_cases hj : j ∈ s
  · rw [flipFun_of_mem hj]
    change (-1 : ℝ) ^ (s.erase j).card = -(-1) ^ s.card
    rw [← Finset.card_erase_add_one hj, pow_succ]
    ring
  · by_cases h' : α j = 0
    · exact absurd (flipFun_of_fixed hj h') h
    · rw [flipFun_of_lower hj h']
      change (-1 : ℝ) ^ (insert j s).card = -(-1) ^ s.card
      rw [Finset.card_insert_of_notMem hj, pow_succ]
      ring

theorem ladderWeight_parity (g : ℝ → ℝ) (j : Fin 2) (i : Index) :
    ladderWeight g j i * parityWeight (flipFun j i) = -(ladderWeight g j i * parityWeight i) := by
  by_cases h : flipFun j i = i
  · have h0 : ladderWeight g j i = 0 := by
      obtain ⟨α, s⟩ := i
      by_cases hj : j ∈ s
      · rw [flipFun_of_mem hj] at h
        have e : s.erase j = s := congrArg Prod.snd h
        have hn := Finset.notMem_erase j s
        rw [e] at hn
        exact absurd hj hn
      · by_cases h' : α j = 0
        · simp [ladderWeight, level, hj, h']
        · rw [flipFun_of_lower hj h'] at h
          have e : insert j s = s := congrArg Prod.snd h
          exact absurd (show j ∈ s by rw [← e]; exact Finset.mem_insert_self j s) hj
    rw [h0, zero_mul, zero_mul, neg_zero]
  · rw [parityWeight_flip j i h, mul_neg]

theorem ladder_odd (g : Profile) : grading * ladder g = -(ladder g * grading) := by
  refine ext_basis fun i => ?_
  change grading (ladder g (basis i)) = -ladder g (grading (basis i))
  have h (j : Fin 2) : (ladderWeight g.toFun j i * parityWeight (flipFun j i)) •
      basis (flipFun j i) = -((parityWeight i * ladderWeight g.toFun j i) • basis (flipFun j i)) := by
    rw [ladderWeight_parity, neg_smul, mul_comm (parityWeight i)]
  rw [grading_basis, map_smul, ladder_basis, map_add, map_smul, map_smul, grading_basis,
    grading_basis, smul_smul, smul_smul, h 0, h 1, smul_add, smul_smul, smul_smul, neg_add]

theorem grading_vacuum : grading vacuum = vacuum := by
  rw [vacuum, grading_basis]
  simp [parityWeight, vacuumIndex]

end Bost.KK.Bott11.Osc
