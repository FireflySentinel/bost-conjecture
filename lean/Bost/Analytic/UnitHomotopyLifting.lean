module

public import Bost.Analytic.LocalUnits
public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

noncomputable section
open scoped unitInterval Topology

namespace Bost.Analytic

variable {Z R D : Type*} [TopologicalSpace Z] [CompactSpace Z]
variable [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
variable [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

private theorem uniform_close_increment (f : C(I × Z, R)) {V : Set R}
    (hV : IsOpen V) (h₁ : (1 : R) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : I, ∀ z : Z,
      |(s : ℝ) - (t : ℝ)| < ε → (f (s, z))⁻¹ * f (t, z) ∈ V := by
  let bad : Set (I × I × Z) := {p | (f (p.1, p.2.2))⁻¹ * f (p.2.1, p.2.2) ∉ V}
  have hbad : IsCompact bad := (hV.isClosed_compl.preimage
    ((f.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).inv.mul
      (f.continuous.comp (continuous_snd.fst.prodMk continuous_snd.snd)))).isCompact
  by_cases hne : bad.Nonempty
  · let d (p : I × I × Z) := |(p.1 : ℝ) - (p.2.1 : ℝ)|
    have hd : Continuous d := (continuous_fst.subtype_val.sub continuous_snd.fst.subtype_val).abs
    obtain ⟨p, hp, hmin⟩ := hbad.exists_isMinOn hne (hd.continuousOn)
    refine ⟨d p, (abs_pos.mpr fun hzero => ?_), fun s t z hst => ?_⟩
    · have he : p.1 = p.2.1 := Subtype.ext (sub_eq_zero.mp hzero)
      change (f (p.1, p.2.2))⁻¹ * f (p.2.1, p.2.2) ∉ V at hp
      rw [he, inv_mul_cancel] at hp
      exact hp h₁
    · by_contra h
      exact (not_lt_of_ge (hmin (show (s, t, z) ∈ bad from h))) hst
  · exact ⟨1, zero_lt_one, fun s t z _ => by
      by_contra h
      exact hne ⟨(s, t, z), h⟩⟩

def stepTime (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (t : I) : I :=
  ⟨min (t : ℝ) ((k : ℝ) * δ), le_min t.property.1 (mul_nonneg (Nat.cast_nonneg _) hδ),
    (min_le_left _ _).trans t.property.2⟩

theorem continuous_stepTime (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) : Continuous (stepTime δ hδ k) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

@[simp] theorem stepTime_index_zero (δ : ℝ) (hδ : 0 ≤ δ) (t : I) : stepTime δ hδ 0 t = 0 := by
  apply Subtype.ext
  simp [stepTime, min_eq_right t.property.1]

@[simp] theorem stepTime_zero (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) : stepTime δ hδ k 0 = 0 := by
  exact Subtype.ext (min_eq_left (mul_nonneg (Nat.cast_nonneg _) hδ))

theorem stepTime_dist (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (t : I) :
    |(stepTime δ hδ k t : ℝ) - (stepTime δ hδ (k + 1) t : ℝ)| ≤ δ := by
  change |min (t : ℝ) ((k : ℝ) * δ) - min (t : ℝ) (((k + 1 : ℕ) : ℝ) * δ)| ≤ δ
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have h : (k : ℝ) * δ ≤ (k : ℝ) * δ + δ := le_add_of_nonneg_right hδ
  rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_left _ h))]
  rcases le_total (t : ℝ) ((k : ℝ) * δ) with he | he
  · rw [min_eq_left he, min_eq_left (he.trans h)]
    linarith
  · rw [min_eq_right he]
    linarith [min_le_right (t : ℝ) ((k : ℝ) * δ + δ)]

theorem stepTime_eq_of_one_le (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) (h : 1 ≤ (n : ℝ) * δ) (t : I) :
    stepTime δ hδ n t = t := Subtype.ext (min_eq_left (t.property.2.trans h))

theorem lift_compact_homotopy (p : D →* R) {V : Set R} (hV : IsOpen V) (h₁ : (1 : R) ∈ V)
    (s : C(V, D)) (hs : ∀ v, p (s v) = v.val) (hs₁ : s ⟨1, h₁⟩ = 1)
    (f : C(I × Z, R)) (a : C(Z, D)) (ha : ∀ z, p (a z) = f (0, z)) :
    ∃ F : C(I × Z, D), (∀ z, F (0, z) = a z) ∧ (∀ w, p (F w) = f w) ∧
      (∀ z, (∀ t : I, f (t, z) = f (0, z)) → ∀ t : I, F (t, z) = a z) := by
  obtain ⟨ε, hε, hstep⟩ := uniform_close_increment f hV h₁
  let δ := ε / 2
  have hδ : 0 ≤ δ := by positivity
  have hδε : δ < ε := by dsimp [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hδpos : 0 < δ := by positivity
  have hNδ : 1 ≤ (N : ℝ) * δ := le_of_lt ((div_lt_iff₀ hδpos).mp hN)
  let τ := stepTime δ hδ
  let inc (k : ℕ) (w : I × Z) : V := ⟨(f (τ k w.1, w.2))⁻¹ * f (τ (k + 1) w.1, w.2),
    hstep _ _ _ ((stepTime_dist δ hδ k w.1).trans_lt hδε)⟩
  have hinc (k : ℕ) : Continuous (inc k) := by
    apply Continuous.subtype_mk
    exact (f.continuous.comp (((continuous_stepTime δ hδ k).comp continuous_fst).prodMk continuous_snd)).inv.mul
      (f.continuous.comp (((continuous_stepTime δ hδ (k + 1)).comp continuous_fst).prodMk continuous_snd))
  let F : ℕ → C(I × Z, D) := Nat.rec (a.comp ⟨Prod.snd, continuous_snd⟩) fun k F =>
    ⟨fun w => F w * s (inc k w), F.continuous.mul (s.continuous.comp (hinc k))⟩
  have Fzero (w : I × Z) : F 0 w = a w.2 := rfl
  have Fsucc (k : ℕ) (w : I × Z) : F (k + 1) w = F k w * s (inc k w) := rfl
  have hmap (k : ℕ) (w : I × Z) : p (F k w) = f (τ k w.1, w.2) := by
    induction k with
    | zero => rw [Fzero, ha]; simp [τ]
    | succ k hk =>
      rw [Fsucc, map_mul, hk, hs]
      change f (τ k w.1, w.2) * ((f (τ k w.1, w.2))⁻¹ * f (τ (k + 1) w.1, w.2)) = _
      simp
  have hconst (z : Z) (t : I) (h : ∀ k : ℕ, f (τ k t, z) = f (0, z)) (k : ℕ) : F k (t, z) = a z := by
    induction k with
    | zero => rfl
    | succ k hk =>
      have hi : inc k (t, z) = ⟨1, h₁⟩ := Subtype.ext (by dsimp [inc]; rw [h, h, inv_mul_cancel])
      rw [Fsucc, hk, hi, hs₁, mul_one]
  refine ⟨F N, fun z => hconst z 0 (fun _ => by simp [τ]) N, fun w => ?_,
    fun z h t => hconst z t (fun k => h _) N⟩
  rw [hmap]
  congr 1
  exact Prod.ext (Subtype.ext (min_eq_left (w.1.property.2.trans hNδ))) rfl

theorem homotopic_to_kernel_of_relative_null
    (p : D →* R) (hp : Continuous p) {V : Set R} (hV : IsOpen V) (h₁ : (1 : R) ∈ V)
    (s : C(V, D)) (hs : ∀ v, p (s v) = v.val) (hs₁ : s ⟨1, h₁⟩ = 1)
    (a : C(Z, D)) (E : Set Z) (h : (ContinuousMap.comp ⟨p, hp⟩ a).HomotopyRel
      (ContinuousMap.const Z 1) E) :
    ∃ b : C(Z, p.ker), Nonempty (a.HomotopyRel (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ b) E) := by
  let f : C(I × Z, R) := ⟨h, h.continuous⟩
  have ha : ∀ z, p (a z) = f (0, z) := fun z => (h.apply_zero z).symm
  obtain ⟨F, h₀, hmap, hrel⟩ := lift_compact_homotopy p hV h₁ s hs hs₁ f a ha
  have hF (z : Z) : p (F (1, z)) = 1 := (hmap (1, z)).trans (h.apply_one z)
  let b : C(Z, p.ker) := ⟨fun z => ⟨F (1, z), hF z⟩,
    (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨b, ⟨?_⟩⟩
  exact {
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := h₀
    map_one_left := fun _ => rfl
    prop' := fun t z hz => hrel z (fun t => (h.eq_fst t hz).trans (ha z)) t }

section HomotopyGroups

variable {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y] {w : W} {y : Y}
variable {N : Type*}

def basedCubeMap (f : C(W, Y)) (hf : f w = y) (a : GenLoop N W w) : GenLoop N Y y :=
  ⟨f.comp a.val, fun z hz => (congrArg f (a.property z hz)).trans hf⟩

def basedHomotopyMap (f : C(W, Y)) (hf : f w = y) : HomotopyGroup N W w → HomotopyGroup N Y y :=
  Quotient.map (basedCubeMap f hf) fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f

@[simp] theorem basedCubeMap_const (f : C(W, Y)) (hf : f w = y) :
    basedCubeMap (N := N) f hf GenLoop.const = GenLoop.const := GenLoop.ext _ _ fun _ => hf

theorem homotopyGroups_exact_of_localSection
    (p : D →* R) (hp : Continuous p) {V : Set R} (hV : IsOpen V) (h₁ : (1 : R) ∈ V)
    (s : C(V, D)) (hs : ∀ v, p (s v) = v.val) (hs₁ : s ⟨1, h₁⟩ = 1)
    (a : HomotopyGroup N D 1) :
    basedHomotopyMap ⟨p, hp⟩ (map_one p) a = Quotient.mk _ GenLoop.const ↔
      a ∈ Set.range (basedHomotopyMap (w := (1 : p.ker)) (y := (1 : D))
        ⟨Subtype.val, continuous_subtype_val⟩ rfl) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    constructor
    · intro h
      obtain ⟨H⟩ := Quotient.exact h
      obtain ⟨b, ⟨Hb⟩⟩ := homotopic_to_kernel_of_relative_null p hp hV h₁ s hs hs₁ a.val _ H
      have hb : ∀ z ∈ Cube.boundary N, b z = 1 := fun z hz =>
        Subtype.ext ((Hb.eq_snd 0 hz).symm.trans ((Hb.apply_zero z).trans (a.property z hz)))
      refine ⟨Quotient.mk _ ⟨b, hb⟩, ?_⟩
      exact Quotient.sound ⟨Hb.symm⟩
    · rintro ⟨b, hb⟩
      rw [← hb]
      induction b using Quotient.inductionOn with
      | _ b =>
        apply congrArg (Quotient.mk _)
        exact GenLoop.ext _ _ fun z => (b z).property

end HomotopyGroups

section BanachUnits

variable {E Q : Type*} [NormedRing E] [NormedRing Q] [HasSummableGeomSeries E] [HasSummableGeomSeries Q]

omit [HasSummableGeomSeries Q] in
theorem unitHomotopyGroups_exact_of_splitQuotient {N : Type*} (q : E →+* Q) (hq : Continuous q)
    (s : Q → E) (hs : Continuous s) (hs₀ : s 0 = 0) (hsq : ∀ v, q (s v) = v)
    (a : HomotopyGroup N Eˣ 1) :
    basedHomotopyMap ⟨Units.map q.toMonoidHom, hq.units_map⟩ (map_one (Units.map q.toMonoidHom)) a =
      Quotient.mk _ GenLoop.const ↔
        a ∈ Set.range (basedHomotopyMap (w := (1 : (Units.map q.toMonoidHom).ker)) (y := (1 : Eˣ))
          ⟨Subtype.val, continuous_subtype_val⟩ rfl) := by
  obtain ⟨hV, h₁, hcont, hright⟩ := units_locally_split q s hs hs₀ hsq
  have hunit : liftUnitNearOne s ⟨1, h₁⟩ = 1 := by
    apply Units.ext
    simp only [liftUnitNearOne_val, Units.val_one, sub_self, hs₀, add_zero]
  exact homotopyGroups_exact_of_localSection (Units.map q.toMonoidHom) hq.units_map hV h₁
    ⟨liftUnitNearOne s, hcont⟩ hright hunit a

end BanachUnits

end Bost.Analytic
