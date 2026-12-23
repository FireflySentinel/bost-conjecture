module

public import Bost.Spec.Cube
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

noncomputable section
open scoped Classical Topology unitInterval Topology.Homotopy
open Topology ContinuousMap

namespace Bost.CoefficientAssembly.UnitTelescope

variable {M : Type*} [TopologicalSpace M]

inductive Rel (f : C(M, M)) : (ℕ × I × M) → (ℕ × I × M) → Prop
  | step (n : ℕ) (x : M) : Rel f (n, 1, x) (n+1, 0, f x)

abbrev Telescope (f : C(M, M)) := Quot (Rel f)

variable (f : C(M, M))

def point (n : ℕ) (t : I) (x : M) : Telescope f := Quot.mk _ (n, t, x)

theorem point_glue (n : ℕ) (x : M) : point f n 1 x = point f (n+1) 0 (f x) :=
  Quot.sound (Rel.step n x)

theorem continuous_point : Continuous fun x : ℕ × I × M => point f x.1 x.2.1 x.2.2 :=
  continuous_quot_mk

def height : C(Telescope f, ℝ) :=
  ⟨Quot.lift (fun r : ℕ × I × M => (r.1 : ℝ) + (r.2.1 : ℝ)) (by
    intro p q h
    cases h with
    | step n x => simp),
    isQuotientMap_quot_mk.continuous_iff.mpr <|
      (continuous_of_discreteTopology.comp continuous_fst).add continuous_snd.fst.subtype_val⟩

@[simp]
theorem height_point (n : ℕ) (t : I) (x : M) : height f (point f n t x) = (n : ℝ) + (t : ℝ) := rfl

theorem compact_cylinder_bound {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (g : C(Z, Telescope f)) : ∃ N : ℕ, ∀ z, ∃ n < N, ∃ t x, g z = point f n t x := by
  have hb : BddAbove (Set.range ((height f).comp g)) :=
    (isCompact_range (height f |>.continuous.comp g.continuous)).bddAbove
  obtain ⟨b, hb⟩ := hb
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N, fun z => ?_⟩
  have hz : height f (g z) < (N : ℝ) := lt_of_le_of_lt (hb ⟨z,rfl⟩) hN
  generalize g z = y at hz ⊢
  induction y using Quot.inductionOn with
  | _ r =>
    rcases r with ⟨n,t,x⟩
    change (n : ℝ) + (t : ℝ) < N at hz
    exact ⟨n, Nat.cast_lt.mp (lt_of_le_of_lt (le_add_of_nonneg_right t.property.1) hz), t, x, rfl⟩

def map (g : C(M, M)) (hg : ∀ x, g (f x) = f (g x)) : C(Telescope f, Telescope f) :=
  ⟨Quot.lift (fun r : ℕ × I × M => point f r.1 r.2.1 (g r.2.2)) (by
    intro p q h
    cases h with
    | step n x => rw [point_glue, hg]),
    isQuotientMap_quot_mk.continuous_iff.mpr <|
      continuous_point f |>.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk (g.continuous.comp continuous_snd.snd)))⟩

def shift : C(Telescope f, Telescope f) :=
  ⟨Quot.lift (fun r : ℕ × I × M => point f (r.1 + 1) r.2.1 (f r.2.2)) (by
    intro p q h
    cases h with
    | step n x => exact point_glue f (n+1) (f x)),
    isQuotientMap_quot_mk.continuous_iff.mpr <|
      continuous_point f |>.comp (((continuous_of_discreteTopology (f := (· + 1 : ℕ → ℕ))).comp
        continuous_fst).prodMk (continuous_snd.fst.prodMk (f.continuous.comp continuous_snd.snd)))⟩

def clamp (t : ℝ) : I := ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clamp : Continuous clamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem clamp_val (t : I) : clamp t.val = t := by
  apply Subtype.ext
  simp [clamp, min_eq_right t.property.2, max_eq_right t.property.1]

private theorem clamp_zero : clamp 0 = 0 := clamp_val (0 : I)
private theorem clamp_one : clamp 1 = 1 := clamp_val (1 : I)

def moved (s : I) (r : ℕ × I × M) : Telescope f :=
  let u := (r.2.1 : ℝ) + (s : ℝ)
  if u ≤ 1 then point f r.1 (clamp u) r.2.2 else point f (r.1+1) (clamp (u-1)) (f r.2.2)

theorem continuous_moved : Continuous (fun w : I × (ℕ × I × M) => moved f w.1 w.2) := by
  let a : I × (ℕ × I × M) → ℝ := fun w => (w.2.2.1 : ℝ) + (w.1 : ℝ)
  have ha : Continuous a := continuous_snd.snd.fst.subtype_val.add continuous_fst.subtype_val
  change Continuous fun w : I × (ℕ × I × M) =>
    if a w ≤ 1 then point f w.2.1 (clamp (a w)) w.2.2.2
      else point f (w.2.1+1) (clamp (a w-1)) (f w.2.2.2)
  refine Continuous.if ?_ ?_ ?_
  · intro w hw
    have he : a w = 1 := frontier_le_subset_eq ha continuous_const hw
    rw [he, clamp_one, sub_self, clamp_zero]
    exact point_glue f w.2.1 w.2.2.2
  · exact (continuous_point f).comp
      (continuous_snd.fst.prodMk ((continuous_clamp.comp ha).prodMk continuous_snd.snd.snd))
  · exact (continuous_point f).comp
      (((continuous_of_discreteTopology (f := (· + 1 : ℕ → ℕ))).comp continuous_snd.fst).prodMk
        ((continuous_clamp.comp (ha.sub continuous_const)).prodMk (f.continuous.comp continuous_snd.snd.snd)))

theorem moved_zero (r : ℕ × I × M) : moved f 0 r = point f r.1 r.2.1 r.2.2 := by
  change (if (r.2.1 : ℝ) + ((0 : I) : ℝ) ≤ 1 then _ else _) = _
  simp [clamp_val, r.2.1.property.2]

theorem moved_one (r : ℕ × I × M) : moved f 1 r = point f (r.1+1) r.2.1 (f r.2.2) := by
  by_cases h : (r.2.1 : ℝ) = 0
  · have he : r.2.1 = 0 := Subtype.ext h
    change (if (r.2.1 : ℝ) + ((1 : I) : ℝ) ≤ 1 then _ else _) = _
    rw [he]
    simpa [moved, clamp_one] using point_glue f r.1 r.2.2
  · have he : ¬(r.2.1 : ℝ) + 1 ≤ 1 := by linarith [lt_of_le_of_ne r.2.1.property.1 (Ne.symm h)]
    simp [moved, he, clamp_val]

theorem moved_glue (s : I) (n : ℕ) (x : M) : moved f s (n, 1, x) = moved f s (n+1, 0, f x) := by
  rw [show moved f s (n+1, 0, f x) = point f (n+1) s (f x) by
    simp [moved, s.property.2, clamp_val]]
  by_cases h : s = 0
  · rw [h, moved_zero]
    exact point_glue f n x
  · have hs : ¬(1 : ℝ) + (s : ℝ) ≤ 1 := by
      have hne : 0 ≠ (s : ℝ) := fun he => h (Subtype.ext he.symm)
      linarith [lt_of_le_of_ne s.property.1 hne]
    simp [moved, hs, clamp_val]

def shiftHomotopy : (ContinuousMap.id (Telescope f)).Homotopy (shift f) where
  toFun w := Quot.liftOn w.2 (moved f w.1) (fun p q h => by
    cases h with
    | step n x => exact moved_glue f w.1 n x)
  continuous_toFun := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    exact continuous_moved f
  map_zero_left x := Quot.inductionOn x (moved_zero f)
  map_one_left x := Quot.inductionOn x (moved_one f)

@[simp]
theorem height_shiftHomotopy (t : I) (x : Telescope f) :
    height f (shiftHomotopy f (t,x)) = height f x + (t : ℝ) := by
  induction x using Quot.inductionOn with
  | _ r =>
    rcases r with ⟨n,s,a⟩
    let u : ℝ := (s : ℝ) + (t : ℝ)
    change height f (if u ≤ 1 then point f n (clamp u) a else point f (n+1) (clamp (u-1)) (f a)) =
      (n : ℝ) + (s : ℝ) + (t : ℝ)
    by_cases h : u ≤ 1
    · have h₀ : 0 ≤ u := add_nonneg s.property.1 t.property.1
      rw [ite_eq_left h, height_point]
      change (n : ℝ) + max 0 (min 1 u) = _
      rw [min_eq_right h, max_eq_right h₀]
      simp [u, add_assoc]
    · have h₀ : 0 ≤ u - 1 := sub_nonneg.mpr (le_of_not_ge h)
      have h₁ : u - 1 ≤ 1 := by dsimp [u]; linarith [s.property.2, t.property.2]
      rw [ite_eq_right h, height_point]
      change ((n + 1 : ℕ) : ℝ) + max 0 (min 1 (u - 1)) = _
      rw [min_eq_right h₁, max_eq_right h₀]
      push_cast
      dsimp [u]
      ring

def indexShift : C(Telescope f, Telescope f) :=
  ⟨Quot.lift (fun r : ℕ × I × M => point f (r.1 + 1) r.2.1 r.2.2) (by
    intro p q h
    cases h with
    | step n x => exact point_glue f (n + 1) x),
    isQuotientMap_quot_mk.continuous_iff.mpr <|
      (continuous_point f).comp
        (((continuous_of_discreteTopology (f := (· + 1 : ℕ → ℕ))).comp continuous_fst).prodMk
          continuous_snd)⟩

def stabilizationEquiv : Telescope f ≃ₕ Telescope f where
  toFun := map f f (fun _ => rfl)
  invFun := indexShift f
  left_inv := by
    have he : (indexShift f).comp (map f f (fun _ => rfl)) = shift f := by
      ext x
      exact Quot.inductionOn x fun _ => rfl
    rw [he]
    exact ⟨(shiftHomotopy f).symm⟩
  right_inv := by
    have he : (map f f (fun _ => rfl)).comp (indexShift f) = shift f := by
      ext x
      exact Quot.inductionOn x fun _ => rfl
    rw [he]
    exact ⟨(shiftHomotopy f).symm⟩

section Monoid

variable [Monoid M] [ContinuousMul M]

def rightStep (u : M) : C(M, M) := ⟨(· * u), continuous_id.mul continuous_const⟩

def leftTranslation (u a : M) : C(Telescope (rightStep u), Telescope (rightStep u)) :=
  map (rightStep u) ⟨(a * ·), continuous_const.mul continuous_id⟩ (fun x => (mul_assoc a x u).symm)

@[simp]
theorem leftTranslation_one (u : M) :
    leftTranslation u 1 = ContinuousMap.id (Telescope (rightStep u)) := by
  ext x
  refine Quot.inductionOn x fun r => ?_
  change point (rightStep u) r.1 r.2.1 (1 * r.2.2) = _
  rw [one_mul]
  rfl

theorem leftTranslation_mul (u a b : M) :
    leftTranslation u (a * b) = (leftTranslation u a).comp (leftTranslation u b) := by
  ext x
  refine Quot.inductionOn x fun r => ?_
  show point (rightStep u) r.1 r.2.1 ((a * b) * r.2.2) =
    point (rightStep u) r.1 r.2.1 (a * (b * r.2.2))
  rw [mul_assoc]

abbrev leftAction (u : M) : MulAction M (Telescope (rightStep u)) where
  smul a x := leftTranslation u a x
  one_smul x := congrArg (fun g : C(Telescope (rightStep u), Telescope (rightStep u)) => g x)
    (leftTranslation_one u)
  mul_smul a b x := congrArg (fun g : C(Telescope (rightStep u), Telescope (rightStep u)) => g x)
    (leftTranslation_mul u a b)

@[simp] theorem leftTranslation_point (u a : M) (n : ℕ) (t : I) (x : M) :
    leftTranslation u a (point (rightStep u) n t x) = point (rightStep u) n t (a * x) := rfl

@[simp] theorem height_leftTranslation (u a : M) (x : Telescope (rightStep u)) :
    height (rightStep u) (leftTranslation u a x) = height (rightStep u) x :=
  Quot.inductionOn x fun _ => rfl

theorem shiftHomotopy_leftTranslation (u a : M) (t : I) (x : Telescope (rightStep u)) :
    shiftHomotopy (rightStep u) (t, leftTranslation u a x) =
      leftTranslation u a (shiftHomotopy (rightStep u) (t,x)) := by
  refine Quot.inductionOn x fun ⟨n,s,x⟩ => ?_
  change moved (rightStep u) t (n,s,a*x) = leftTranslation u a (moved (rightStep u) t (n,s,x))
  let v := (s : ℝ) + (t : ℝ)
  change (if v ≤ 1 then point (rightStep u) n (clamp v) (a*x)
      else point (rightStep u) (n+1) (clamp (v-1)) (rightStep u (a*x))) =
    leftTranslation u a (if v ≤ 1 then point (rightStep u) n (clamp v) x
      else point (rightStep u) (n+1) (clamp (v-1)) (rightStep u x))
  by_cases h : v ≤ 1
  · rw [ite_eq_left h, ite_eq_left h, leftTranslation_point]
  · rw [ite_eq_right h, ite_eq_right h, leftTranslation_point]
    exact congrArg (point (rightStep u) (n+1) (clamp (v-1))) (mul_assoc a x u)

def leftTranslationPath (u : M) {a b : M} (p : Path a b) :
    (leftTranslation u a).Homotopy (leftTranslation u b) where
  toFun w := Quot.liftOn w.2 (fun r => point (rightStep u) r.1 r.2.1 (p w.1 * r.2.2)) (by
    intro r s h
    cases h with
    | step n x => simpa only [rightStep, coe_mk, mul_assoc] using
        point_glue (rightStep u) n (p w.1 * x))
  continuous_toFun := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    exact (continuous_point (rightStep u)).comp (continuous_snd.fst.prodMk
      (continuous_snd.snd.fst.prodMk ((p.continuous.comp continuous_fst).mul continuous_snd.snd.snd)))
  map_zero_left x := Quot.inductionOn x fun r => congrArg (fun a =>
    point (rightStep u) r.1 r.2.1 (a * r.2.2)) p.source
  map_one_left x := Quot.inductionOn x fun r => congrArg (fun a =>
    point (rightStep u) r.1 r.2.1 (a * r.2.2)) p.target

def replaceForward {X : Type*} [TopologicalSpace X]
    (e : X ≃ₕ X) (g : C(X, X)) (h : g.Homotopic e.toFun) : X ≃ₕ X where
  toFun := g
  invFun := e.invFun
  left_inv := ((Homotopic.refl e.invFun).comp h).trans e.left_inv
  right_inv := (h.comp (Homotopic.refl e.invFun)).trans e.right_inv

def leftPowerEquiv (u : M)
    (h : (leftTranslation u u).Homotopic (stabilizationEquiv (rightStep u)).toFun) :
    (n : ℕ) → {e : (Telescope (rightStep u)) ≃ₕ (Telescope (rightStep u)) //
      e.toFun = leftTranslation u (u ^ n)}
  | 0 => ⟨ContinuousMap.HomotopyEquiv.refl _, by rw [pow_zero, leftTranslation_one]; rfl⟩
  | n + 1 =>
    let base := replaceForward (stabilizationEquiv (rightStep u)) _ h
    let prev := leftPowerEquiv u h n
    ⟨base.trans prev.val, by
      rw [pow_succ, leftTranslation_mul]
      change prev.val.toFun.comp (leftTranslation u u) = _
      rw [prev.property]⟩

def leftTranslationEquiv (u a b : M)
    (h : (leftTranslation u u).Homotopic (stabilizationEquiv (rightStep u)).toFun)
    (m n : ℕ) (p : Path (a * b) (u ^ m)) (q : Path (b * a) (u ^ n)) :
    {e : (Telescope (rightStep u)) ≃ₕ (Telescope (rightStep u)) //
      e.toFun = leftTranslation u a} := by
  let f := leftTranslation u a
  let g := leftTranslation u b
  let eₘ := (leftPowerEquiv u h m).val
  let eₙ := (leftPowerEquiv u h n).val
  have hp : (f.comp g).Homotopic eₘ.toFun := by
    rw [← leftTranslation_mul, (leftPowerEquiv u h m).property]
    exact ⟨leftTranslationPath u p⟩
  have hq : (g.comp f).Homotopic eₙ.toFun := by
    rw [← leftTranslation_mul, (leftPowerEquiv u h n).property]
    exact ⟨leftTranslationPath u q⟩
  let l := eₙ.invFun.comp g
  let r := g.comp eₘ.invFun
  have hl : (l.comp f).Homotopic (ContinuousMap.id _) :=
    ((Homotopic.refl eₙ.invFun).comp hq).trans eₙ.left_inv
  have hr : (f.comp r).Homotopic (ContinuousMap.id _) :=
    (hp.comp (Homotopic.refl eₘ.invFun)).trans eₘ.right_inv
  have hlr : l.Homotopic r :=
    ((Homotopic.refl l).comp hr).symm.trans (hl.comp (Homotopic.refl r))
  exact ⟨⟨f, l, hl, ((Homotopic.refl f).comp hlr).trans hr⟩, rfl⟩

end Monoid

end Bost.CoefficientAssembly.UnitTelescope
