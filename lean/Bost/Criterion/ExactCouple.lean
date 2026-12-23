module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace Bost.Criterion

universe u v

section Derived

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
  (χ : A →+ A) (c : A →+ B) (δ : B →+ A)
  (hχc : Function.Exact χ c) (hcδ : Function.Exact c δ) (hδχ : Function.Exact δ χ)

private abbrev DerivedB : Type u :=
  (c.comp δ).ker ⧸ (c.comp δ).range.addSubgroupOf (c.comp δ).ker

private def derivedChi : χ.range →+ χ.range :=
  (χ.comp χ.range.subtype).codRestrict χ.range fun a => ⟨a, rfl⟩

private def derivedCycle : A →+ DerivedB c δ :=
  (QuotientAddGroup.mk' _).comp <| c.codRestrict (c.comp δ).ker fun x => by
    change c (δ (c x)) = 0
    rw [(hcδ (c x)).2 ⟨x, rfl⟩, map_zero]

include hδχ in
private theorem derivedCycle_ker : χ.rangeRestrict.ker ≤ (derivedCycle c δ hcδ).ker := by
  intro x hx
  have h : χ x = 0 := congrArg Subtype.val hx
  obtain ⟨y, rfl⟩ := (hδχ x).1 h
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩

private noncomputable def derivedC : χ.range →+ DerivedB c δ :=
  χ.rangeRestrict.liftOfSurjective χ.rangeRestrict_surjective
    ⟨derivedCycle c δ hcδ, derivedCycle_ker χ c δ hcδ hδχ⟩

private theorem derivedC_apply (x : A) :
    derivedC χ c δ hcδ hδχ (χ.rangeRestrict x) = derivedCycle c δ hcδ x :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

private def derivedD : DerivedB c δ →+ χ.range :=
  QuotientAddGroup.lift _
    ((δ.comp (c.comp δ).ker.subtype).codRestrict χ.range fun y => (hχc (δ y)).1 y.2) <| by
    rintro y ⟨z, hz⟩
    apply Subtype.ext
    change (c.comp δ) z = y.1 at hz
    change δ y.1 = 0
    rw [← hz]
    exact (hcδ _).2 ⟨δ z, rfl⟩

private theorem derivedD_mk (y : (c.comp δ).ker) :
    (derivedD χ c δ hχc hcδ (QuotientAddGroup.mk y) : A) = δ y := rfl

include hχc hδχ in
private theorem derived_exact_chi : Function.Exact (derivedChi χ) (derivedC χ c δ hcδ hδχ) := by
  intro a
  obtain ⟨x, rfl⟩ := χ.rangeRestrict_surjective a
  rw [derivedC_apply]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    change c (δ z) = c x at hz
    obtain ⟨w, hw⟩ := (hχc (x - δ z)).1 (by rw [map_sub, hz, sub_self])
    refine ⟨χ.rangeRestrict w, Subtype.ext ?_⟩
    change χ (χ w) = χ x
    rw [hw, map_sub, (hδχ (δ z)).2 ⟨z, rfl⟩, sub_zero]
  · rintro ⟨b, hb⟩
    obtain ⟨w, rfl⟩ := χ.rangeRestrict_surjective b
    have h : χ (χ w) = χ x := congrArg Subtype.val hb
    obtain ⟨z, hz⟩ := (hδχ (x - χ w)).1 (by rw [map_sub, h, sub_self])
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨z, ?_⟩
    change c (δ z) = c x
    rw [hz, map_sub, (hχc (χ w)).2 ⟨w, rfl⟩, sub_zero]

private theorem derived_exact_c :
    Function.Exact (derivedC χ c δ hcδ hδχ) (derivedD χ c δ hχc hcδ) := by
  intro b
  induction b using QuotientAddGroup.induction_on with
  | H y =>
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (hcδ y.1).1 (congrArg Subtype.val h)
      refine ⟨χ.rangeRestrict x, ?_⟩
      rw [derivedC_apply]
      exact congrArg QuotientAddGroup.mk (Subtype.ext hx)
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := χ.rangeRestrict_surjective a
      rw [derivedC_apply] at ha
      rw [← ha]
      apply Subtype.ext
      exact (hcδ (c x)).2 ⟨x, rfl⟩

include hδχ in
private theorem derived_exact_d :
    Function.Exact (derivedD χ c δ hχc hcδ) (derivedChi χ) := by
  intro a
  constructor
  · intro h
    have h' : χ a.1 = 0 := congrArg Subtype.val h
    obtain ⟨y, hy⟩ := (hδχ a.1).1 h'
    have hm : y ∈ (c.comp δ).ker := by
      change c (δ y) = 0
      rw [hy]
      exact (hχc a.1).2 a.2
    exact ⟨QuotientAddGroup.mk ⟨y, hm⟩, Subtype.ext hy⟩
  · rintro ⟨b, rfl⟩
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      apply Subtype.ext
      exact (hδχ _).2 ⟨y.1, rfl⟩

end Derived

theorem bijective_of_exactCouple (n : ℕ) {A B : Type u} {U V : Type v}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] [AddCommGroup V]
    (χ : A →+ A) (c : A →+ B) (δ : B →+ A) (χU : U →+ U) (cU : U →+ V) (δV : V →+ U)
    (hχc : Function.Exact χ c) (hcδ : Function.Exact c δ) (hδχ : Function.Exact δ χ)
    (hχcU : Function.Exact χU cU) (hcδU : Function.Exact cU δV) (hδχU : Function.Exact δV χU)
    (hn : ∀ x, χ^[n] x = 0) (hnU : ∀ u, χU^[n] u = 0)
    (μA : A →+ U) (μB : B →+ V) (hχ : ∀ x, μA (χ x) = χU (μA x))
    (hc : ∀ x, μB (c x) = cU (μA x)) (hδ : ∀ y, μA (δ y) = δV (μB y))
    (hB : Function.Bijective μB) : Function.Bijective μA := by
  induction n generalizing A B U V with
  | zero =>
    exact ⟨fun a b _ => (hn a).trans (hn b).symm, fun u => ⟨0, (map_zero μA).trans (hnU u).symm⟩⟩
  | succ n ih =>
    let μA' : χ.range →+ χU.range := (μA.comp χ.range.subtype).codRestrict χU.range <| by
      rintro ⟨_, x, rfl⟩
      exact ⟨μA x, (hχ x).symm⟩
    have hd (y : B) : μB (c (δ y)) = cU (δV (μB y)) := by rw [hc, hδ]
    let μZ : (c.comp δ).ker →+ (cU.comp δV).ker :=
      (μB.comp (c.comp δ).ker.subtype).codRestrict (cU.comp δV).ker fun y => by
        change cU (δV (μB y.1)) = 0
        rw [← hd, show c (δ y.1) = 0 from y.2, map_zero]
    let μB' : DerivedB c δ →+ DerivedB cU δV := QuotientAddGroup.map _ _ μZ <| by
      rintro y ⟨z, hz⟩
      exact ⟨μB z, (hd z).symm.trans (congrArg μB hz)⟩
    have hB' : Function.Bijective μB' := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro b
        induction b using QuotientAddGroup.induction_on with
        | H y =>
          intro h
          obtain ⟨w, hw⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
          obtain ⟨z, rfl⟩ := hB.2 w
          exact (QuotientAddGroup.eq_zero_iff _).2 ⟨z, hB.1 ((hd z).trans hw)⟩
      · intro b
        induction b using QuotientAddGroup.induction_on with
        | H v =>
          obtain ⟨y, hy⟩ := hB.2 v.1
          have hm : y ∈ (c.comp δ).ker := by
            apply hB.1
            change μB (c (δ y)) = μB 0
            rw [hd, hy, map_zero]
            exact v.2
          exact ⟨QuotientAddGroup.mk ⟨y, hm⟩, congrArg QuotientAddGroup.mk (Subtype.ext hy)⟩
    have hA' : Function.Bijective μA' := by
      refine ih (derivedChi χ) (derivedC χ c δ hcδ hδχ) (derivedD χ c δ hχc hcδ)
        (derivedChi χU) (derivedC χU cU δV hcδU hδχU) (derivedD χU cU δV hχcU hcδU)
        (derived_exact_chi χ c δ hχc hcδ hδχ) (derived_exact_c χ c δ hχc hcδ hδχ)
        (derived_exact_d χ c δ hχc hcδ hδχ) (derived_exact_chi χU cU δV hχcU hcδU hδχU)
        (derived_exact_c χU cU δV hχcU hcδU hδχU) (derived_exact_d χU cU δV hχcU hcδU hδχU)
        ?_ ?_ μA' μB' ?_ ?_ ?_ hB'
      · intro a
        obtain ⟨x, rfl⟩ := χ.rangeRestrict_surjective a
        have h (m : ℕ) : ((derivedChi χ)^[m] (χ.rangeRestrict x)).1 = χ^[m + 1] x := by
          induction m with
          | zero => rfl
          | succ m hm =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply' χ (m + 1), ← hm]
            rfl
        exact Subtype.ext ((h n).trans (hn x))
      · intro a
        obtain ⟨x, rfl⟩ := χU.rangeRestrict_surjective a
        have h (m : ℕ) : ((derivedChi χU)^[m] (χU.rangeRestrict x)).1 = χU^[m + 1] x := by
          induction m with
          | zero => rfl
          | succ m hm =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply' χU (m + 1), ← hm]
            rfl
        exact Subtype.ext ((h n).trans (hnU x))
      · intro a
        exact Subtype.ext (hχ a.1)
      · intro a
        obtain ⟨x, rfl⟩ := χ.rangeRestrict_surjective a
        have h : μA' (χ.rangeRestrict x) = χU.rangeRestrict (μA x) := Subtype.ext (hχ x)
        rw [h, derivedC_apply, derivedC_apply]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (hc x))
      · intro b
        induction b using QuotientAddGroup.induction_on with
        | H y => exact Subtype.ext (hδ y.1)
    have hs : Function.Surjective μA := by
      intro u
      obtain ⟨a, ha⟩ := hA'.2 (χU.rangeRestrict u)
      obtain ⟨x, hx⟩ := χ.rangeRestrict_surjective a
      have h : χU (μA x) = χU u := by
        rw [← hχ, show χ x = a.1 from congrArg Subtype.val hx]
        exact congrArg Subtype.val ha
      obtain ⟨v, hv⟩ := (hδχU (u - μA x)).1 (by rw [map_sub, h, sub_self])
      obtain ⟨y, rfl⟩ := hB.2 v
      exact ⟨x + δ y, by rw [map_add, hδ, hv, add_sub_cancel]⟩
    refine ⟨(injective_iff_map_eq_zero μA).2 fun a ha => ?_, hs⟩
    have h : μA' (χ.rangeRestrict a) = μA' 0 := by
      rw [map_zero]
      apply Subtype.ext
      change μA (χ a) = 0
      rw [hχ, ha, map_zero]
    obtain ⟨y, rfl⟩ := (hδχ a).1 (congrArg Subtype.val (hA'.1 h))
    obtain ⟨u, hu⟩ := (hcδU (μB y)).1 ((hδ y).symm.trans ha)
    obtain ⟨x, rfl⟩ := hs u
    have h' : c x = y := hB.1 ((hc x).trans hu)
    rw [← h']
    exact (hcδ (c x)).2 ⟨x, rfl⟩

end Bost.Criterion
