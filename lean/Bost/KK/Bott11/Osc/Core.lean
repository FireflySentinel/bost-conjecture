module

public import Bost.KK.Bott11.Osc.Operator
public import Bost.KK.Bott11.Osc.Weak

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology
open ContinuousLinearMap MeasureTheory Filter Bost.Amenable

namespace Bost.KK.Bott11.Osc

def unitWeight (j : Fin 2) (i : Index) : ℝ := ladderWeight (fun _ => 1) j i

theorem ladderWeight_eq (g : ℝ → ℝ) (j : Fin 2) (i : Index) :
    ladderWeight g j i = unitWeight j i * g (energy i) := by
  rw [unitWeight, ladderWeight, ladderWeight, mul_one]

def diracBasis (i : Index) : HZ :=
  unitWeight 0 i • basis (flipFun 0 i) + unitWeight 1 i • basis (flipFun 1 i)

theorem ladder_basis_dirac (g : Profile) (i : Index) :
    ladder g (basis i) = g.toFun (energy i) • diracBasis i := by
  rw [ladder_basis, ladderWeight_eq g.toFun 0, ladderWeight_eq g.toFun 1, diracBasis, smul_add,
    smul_smul, smul_smul, mul_comm (unitWeight 0 i), mul_comm (unitWeight 1 i)]

def coreGraph : Submodule ℝ (HZ × HZ) :=
  Submodule.span ℝ (Set.range fun i => (basis i, diracBasis i))

theorem twist_up_zero (α : Level) : twist (up 0 α) = twist α := by
  rw [twist, twist, up, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]

theorem twist_dn_zero (α : Level) : twist (dn 0 α) = twist α := by
  rw [twist, twist, dn, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]

theorem twist_succ (m : ℕ) : (-1 : ℝ) ^ ((m + 1 + 1) / 2) = -(-1) ^ m * (-1) ^ ((m + 1) / 2) := by
  have h : (m + 1 + 1) / 2 + (m + 1) / 2 = m + 1 := by omega
  have h2 : (-1 : ℝ) ^ ((m + 1) / 2) * (-1) ^ ((m + 1) / 2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h3 : (-1 : ℝ) ^ ((m + 1 + 1) / 2) * (-1) ^ ((m + 1) / 2) = -(-1) ^ m := by
    rw [← pow_add, h, pow_succ, mul_neg_one]
  linear_combination (-1) ^ ((m + 1) / 2) * h3 - (-1 : ℝ) ^ ((m + 1 + 1) / 2) * h2

theorem twist_up_one (α : Level) : twist (up 1 α) = -(-1) ^ (α 1) * twist α := by
  rw [twist, twist, up_apply_self]
  exact twist_succ (α 1)

theorem twist_dn_one (α : Level) (h : α 1 ≠ 0) : twist (dn 1 α) = (-1) ^ (α 1) * twist α := by
  have h' := twist_up_one (dn 1 α)
  rw [up_dn h] at h'
  have e : dn 1 α 1 + 1 = α 1 := by
    rw [dn, Function.update_self]
    omega
  have e' : (-1 : ℝ) ^ (α 1) = -(-1) ^ (dn 1 α 1) := by
    rw [← e, pow_succ, mul_neg_one]
  rw [e']
  have h2 : (-1 : ℝ) ^ (dn 1 α 1) * (-1) ^ (dn 1 α 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-1 : ℝ) ^ (dn 1 α 1) * h' - twist (dn 1 α) * h2

def Rep (u : HZ) (U : Fin 2 → Fin 2 → Plane.Euc → ℝ) : Prop := ∀ a b, ⇑(u a b) =ᵐ[volume] U a b

def diracFun (p q r s : Plane.Euc → ℝ) : Fin 2 → Fin 2 → Plane.Euc → ℝ :=
  ![![fun x => x 0 * r x + x 1 * mirF r x + (-dF 0 q x - mirF (dF 1 q) x),
      fun x => x 0 * s x + x 1 * mirF s x + (dF 0 p x - mirF (dF 1 p) x)],
    ![fun x => x 0 * p x - x 1 * mirF p x + (dF 0 s x + mirF (dF 1 s) x),
      fun x => x 0 * q x - x 1 * mirF q x + (-dF 0 r x + mirF (dF 1 r) x)]]

theorem dF_add {p q : Plane.Euc → ℝ} (hp : p ∈ Sp) (hq : q ∈ Sp) (j : Fin 2) (x : Plane.Euc) :
    dF j (p + q) x = dF j p x + dF j q x :=
  HasLineDerivAt.lineDeriv (show HasLineDerivAt ℝ (p + q) (dF j p x + dF j q x) x (axis j) from
    HasDerivAt.add ((lineDeriv_mem hp j).2 x) ((lineDeriv_mem hq j).2 x))

theorem dF_smul (c : ℝ) {p : Plane.Euc → ℝ} (hp : p ∈ Sp) (j : Fin 2) (x : Plane.Euc) :
    dF j (c • p) x = c * dF j p x :=
  HasLineDerivAt.lineDeriv (show HasLineDerivAt ℝ (c • p) (c * dF j p x) x (axis j) from
    HasDerivAt.const_smul c ((lineDeriv_mem hp j).2 x))

theorem dF_zero (j : Fin 2) (x : Plane.Euc) : dF j (0 : Plane.Euc → ℝ) x = 0 :=
  HasLineDerivAt.lineDeriv (show HasLineDerivAt ℝ (0 : Plane.Euc → ℝ) 0 x (axis j) from
    hasDerivAt_const (0 : ℝ) (0 : ℝ))

def Good (z : HZ × HZ) : Prop :=
  ∃ p ∈ Sp, ∃ q ∈ Sp, ∃ r ∈ Sp, ∃ s ∈ Sp,
    Rep z.1 ![![p, q], ![r, s]] ∧ Rep z.2 (diracFun p q r s)

theorem good_zero : Good 0 := by
  have hz (a b : Fin 2) : ⇑((0 : HZ) a b) =ᵐ[volume] (0 : Plane.Euc → ℝ) :=
    Lp.coeFn_zero ℝ 2 (volume : Measure Plane.Euc)
  refine ⟨0, Sp.zero_mem, 0, Sp.zero_mem, 0, Sp.zero_mem, 0, Sp.zero_mem, fun a b => ?_,
    fun a b => ?_⟩
  · refine (hz a b).trans (Eventually.of_forall fun x => ?_)
    fin_cases a <;> fin_cases b <;> rfl
  · refine (hz a b).trans (Eventually.of_forall fun x => ?_)
    fin_cases a <;> fin_cases b <;> simp [diracFun, mirF, dF_zero]

theorem good_add {z w : HZ × HZ} (hz : Good z) (hw : Good w) : Good (z + w) := by
  obtain ⟨p, hp, q, hq, r, hr, s, hs, h1, h2⟩ := hz
  obtain ⟨p', hp', q', hq', r', hr', s', hs', h1', h2'⟩ := hw
  refine ⟨p + p', Sp.add_mem hp hp', q + q', Sp.add_mem hq hq', r + r', Sp.add_mem hr hr',
    s + s', Sp.add_mem hs hs', fun a b => ?_, fun a b => ?_⟩
  · filter_upwards [h1 a b, h1' a b, Lp.coeFn_add (z.1 a b) (w.1 a b)] with x e e' ea
    refine (show (z + w).1 a b x = (z.1 a b + w.1 a b) x from rfl).trans ?_
    rw [ea, Pi.add_apply, e, e']
    fin_cases a <;> fin_cases b <;> rfl
  · filter_upwards [h2 a b, h2' a b, Lp.coeFn_add (z.2 a b) (w.2 a b)] with x e e' ea
    refine (show (z + w).2 a b x = (z.2 a b + w.2 a b) x from rfl).trans ?_
    rw [ea, Pi.add_apply, e, e']
    fin_cases a <;> fin_cases b <;>
      simp only [diracFun, mirF, dF_add hp hp', dF_add hq hq', dF_add hr hr', dF_add hs hs',
        Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

theorem good_smul (c : ℝ) {z : HZ × HZ} (hz : Good z) : Good (c • z) := by
  obtain ⟨p, hp, q, hq, r, hr, s, hs, h1, h2⟩ := hz
  refine ⟨c • p, Sp.smul_mem c hp, c • q, Sp.smul_mem c hq, c • r, Sp.smul_mem c hr,
    c • s, Sp.smul_mem c hs, fun a b => ?_, fun a b => ?_⟩
  · filter_upwards [h1 a b, Lp.coeFn_smul c (z.1 a b)] with x e ea
    refine (show (c • z).1 a b x = (c • z.1 a b) x from rfl).trans ?_
    rw [ea, Pi.smul_apply, e]
    fin_cases a <;> fin_cases b <;> rfl
  · filter_upwards [h2 a b, Lp.coeFn_smul c (z.2 a b)] with x e ea
    refine (show (c • z).2 a b x = (c • z.2 a b) x from rfl).trans ?_
    rw [ea, Pi.smul_apply, e]
    fin_cases a <;> fin_cases b <;>
      simp only [diracFun, mirF, dF_smul c hp, dF_smul c hq, dF_smul c hr, dF_smul c hs,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

def raise (j : Fin 2) (α : Level) (x : Plane.Euc) : ℝ :=
  Real.sqrt (((α j : ℝ) + 1) / 2) * hermD (up j α) x

def lower (j : Fin 2) (α : Level) (x : Plane.Euc) : ℝ :=
  Real.sqrt ((α j : ℝ) / 2) * hermD (dn j α) x

theorem coord_hermD (j : Fin 2) (α : Level) (x : Plane.Euc) :
    x j * hermD α x = raise j α x + lower j α x := coord_mul_hermD α j x

theorem dF_hermD (j : Fin 2) (α : Level) (x : Plane.Euc) :
    dF j (hermD α) x = lower j α x - raise j α x :=
  (hasLineDerivAt_hermD α j x).lineDeriv

theorem mirF_dF_one (α : Level) (x : Plane.Euc) :
    mirF (dF 1 (hermD α)) x = (-1) ^ (α 1) * (raise 1 α x - lower 1 α x) := by
  have hu : hermD (up 1 α) (Plane.mirror x) = -((-1) ^ (α 1) * hermD (up 1 α) x) := by
    rw [hermD_mirror, up_apply_self, pow_succ]
    ring
  have hd : Real.sqrt ((α 1 : ℝ) / 2) * hermD (dn 1 α) (Plane.mirror x) =
      -((-1) ^ (α 1) * (Real.sqrt ((α 1 : ℝ) / 2) * hermD (dn 1 α) x)) := by
    by_cases h : α 1 = 0
    · simp [h]
    have e : dn 1 α 1 + 1 = α 1 := by
      rw [dn, Function.update_self]
      omega
    have e' : (-1 : ℝ) ^ (α 1) = -(-1) ^ (dn 1 α 1) := by
      rw [← e, pow_succ, mul_neg_one]
    rw [hermD_mirror, e']
    ring
  rw [mirF, dF_hermD]
  change lower 1 α (Plane.mirror x) - raise 1 α (Plane.mirror x) = _
  simp only [lower, raise]
  rw [hu, hd]
  ring

theorem sqrt_two_mul (t : ℝ) : Real.sqrt (2 * t) = 2 * Real.sqrt (t / 2) := by
  rw [show 2 * t = 2 ^ 2 * (t / 2) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq zero_le_two]

theorem raise_term (j : Fin 2) (s : Occ) (h : j ∈ s) (α : Level) (x : Plane.Euc) :
    unitWeight j (α, s) * hermD (flipFun j (α, s)).1 x = sign j s * (2 * raise j α x) := by
  rw [flipFun_of_mem (i := (α, s)) h, unitWeight, ladderWeight, raise]
  have e : (level j (α, s) : ℝ) = (α j : ℝ) + 1 := by simp [level, h]
  rw [e, sqrt_two_mul]
  ring

theorem lower_term (j : Fin 2) (s : Occ) (h : j ∉ s) (α : Level) (x : Plane.Euc) :
    unitWeight j (α, s) * hermD (flipFun j (α, s)).1 x = sign j s * (2 * lower j α x) := by
  have e : (level j (α, s) : ℝ) = (α j : ℝ) := by simp [level, h]
  rw [unitWeight, ladderWeight, lower, e, sqrt_two_mul]
  by_cases h' : α j = 0
  · simp [h']
  · rw [flipFun_of_lower (i := (α, s)) h h']
    ring

theorem twist_term_zero (s : Occ) (α : Level) :
    unitWeight 0 (α, s) * twist (flipFun 0 (α, s)).1 = unitWeight 0 (α, s) * twist α := by
  by_cases h : (0 : Fin 2) ∈ s
  · rw [flipFun_of_mem (i := (α, s)) h, twist_up_zero]
  · by_cases h' : α 0 = 0
    · rw [show flipFun 0 (α, s) = (α, s) from flipFun_of_fixed h h']
    · rw [flipFun_of_lower (i := (α, s)) h h', twist_dn_zero]

theorem twist_term_one_mem (s : Occ) (h : (1 : Fin 2) ∈ s) (α : Level) :
    twist (flipFun 1 (α, s)).1 = -(-1) ^ (α 1) * twist α := by
  rw [flipFun_of_mem (i := (α, s)) h, twist_up_one]

theorem twist_term_one_notMem (s : Occ) (h : (1 : Fin 2) ∉ s) (α : Level) :
    unitWeight 1 (α, s) * twist (flipFun 1 (α, s)).1 =
      unitWeight 1 (α, s) * ((-1) ^ (α 1) * twist α) := by
  by_cases h' : α 1 = 0
  · have e : unitWeight 1 (α, s) = 0 := by simp [unitWeight, ladderWeight, level, h, h']
    rw [e, zero_mul, zero_mul]
  · rw [flipFun_of_lower (i := (α, s)) h h', twist_dn_one α h']

theorem flip_snd_mem (j : Fin 2) (s : Occ) (h : j ∈ s) (α : Level) :
    (flipFun j (α, s)).2 = s.erase j := by rw [flipFun_of_mem (i := (α, s)) h]

theorem flip_table (j : Fin 2) (s : Occ) (h : j ∉ s) (α : Level) (a b : Fin 2) :
    unitWeight j (α, s) * spinTable (flipFun j (α, s)).2 a b =
      unitWeight j (α, s) * spinTable (insert j s) a b := by
  by_cases h' : α j = 0
  · have e : unitWeight j (α, s) = 0 := by simp [unitWeight, ladderWeight, level, h, h']
    rw [e, zero_mul, zero_mul]
  · rw [flipFun_of_lower (i := (α, s)) h h']

def termZero (s : Occ) (α : Level) (a b : Fin 2) (x : Plane.Euc) : ℝ :=
  if (0 : Fin 2) ∈ s then 2 * raise 0 α x * spinTable (s.erase 0) a b
  else 2 * lower 0 α x * spinTable (insert 0 s) a b

def termOne (s : Occ) (α : Level) (a b : Fin 2) (x : Plane.Euc) : ℝ :=
  sign 1 s * (if (1 : Fin 2) ∈ s then
    -(-1) ^ (α 1) * (2 * raise 1 α x) * spinTable (s.erase 1) a b
  else (-1) ^ (α 1) * (2 * lower 1 α x) * spinTable (insert 1 s) a b)

theorem first_term (s : Occ) (α : Level) (a b : Fin 2) (x : Plane.Euc) :
    unitWeight 0 (α, s) * (twist (flipFun 0 (α, s)).1 * spinTable (flipFun 0 (α, s)).2 a b *
      hermD (flipFun 0 (α, s)).1 x) = twist α * termZero s α a b x := by
  have hs : sign 0 s = 1 := by simp [sign]
  have ht := twist_term_zero s α
  unfold termZero
  split_ifs with h
  · have hw := raise_term 0 s h α x
    rw [hs, one_mul] at hw
    rw [flip_snd_mem 0 s h]
    linear_combination (spinTable (s.erase 0) a b * hermD (flipFun 0 (α, s)).1 x) * ht +
      (twist α * spinTable (s.erase 0) a b) * hw
  · have hw := lower_term 0 s h α x
    rw [hs, one_mul] at hw
    have htab := flip_table 0 s h α a b
    linear_combination (spinTable (flipFun 0 (α, s)).2 a b * hermD (flipFun 0 (α, s)).1 x) * ht +
      (twist α * hermD (flipFun 0 (α, s)).1 x) * htab +
      (twist α * spinTable (insert 0 s) a b) * hw

theorem second_term (s : Occ) (α : Level) (a b : Fin 2) (x : Plane.Euc) :
    unitWeight 1 (α, s) * (twist (flipFun 1 (α, s)).1 * spinTable (flipFun 1 (α, s)).2 a b *
      hermD (flipFun 1 (α, s)).1 x) = twist α * termOne s α a b x := by
  unfold termOne
  split_ifs with h
  · have hw := raise_term 1 s h α x
    rw [flip_snd_mem 1 s h, twist_term_one_mem s h]
    linear_combination (-(-1) ^ (α 1) * twist α * spinTable (s.erase 1) a b) * hw
  · have hw := lower_term 1 s h α x
    have htab := flip_table 1 s h α a b
    have ht := twist_term_one_notMem s h α
    linear_combination (spinTable (flipFun 1 (α, s)).2 a b * hermD (flipFun 1 (α, s)).1 x) * ht +
      ((-1) ^ (α 1) * twist α * hermD (flipFun 1 (α, s)).1 x) * htab +
      ((-1) ^ (α 1) * twist α * spinTable (insert 1 s) a b) * hw

end Bost.KK.Bott11.Osc
