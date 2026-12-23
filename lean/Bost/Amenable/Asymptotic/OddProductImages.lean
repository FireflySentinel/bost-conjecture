module

public import Bost.Amenable.Asymptotic.OddProductPositivity
public import Bost.Amenable.Asymptotic.OddProductIdentities

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction CStarAlgebra

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G} (E : HilbertObj B)
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance oddImagesCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "D" => E.module.hilbert.adjointable
local notation "W" => E.suspension.suspension.module.hilbert.adjointable

theorem oddProduct_images {Q : Type*} [CStarAlgebra Q] [PartialOrder Q]
    [StarOrderedRing Q] (q : W →⋆ₐ[ℂ] Q)
    (hq0 : ∀ z : W, z.val ∈ E.suspension.suspension.module.hilbert.compactOperators → q z = 0)
    {R T M N P S : D} {α β : W}
    (hw : SelectedWeights E.suspension.suspension.module (squareRepresentation E π)
      (annihilatedSet E R T) (commutingSet E R T M N) α β)
    (hC : CalkinRelations E π M N R T P S) :
    (∀ k, q (cycleCoefficient E α β R T k) =
      ![q α * q (outerField E R), q α * q (outerSine E), q β * q (innerField E T),
        q β * q (innerSine E)] k) ∧
    (∀ k, q (liftCoefficient E R k) = ![q (outerField E R), q (outerSine E), 0, 0] k) ∧
    ∀ k, q (targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) k) =
      ![q (doubleField E (M * R)), q (outerSine E), q (doubleField E (N * T)),
        q (outerCosine E) * q (innerSine E)] k := by
  have hzero {z w : W} (e : (z - w).val ∈ E.suspension.suspension.module.hilbert.compactOperators) :
      q z = q w := by
    have h0 := hq0 _ e
    rwa [map_sub, sub_eq_zero] at h0
  have hcentralTerms (V : W) (hV : V ∈ commutingSet E R T M N) :
      Commute (q α) (q V) ∧ Commute (q β) (q V) := by
    refine ⟨?_, ?_⟩
    · have h0 := hzero (hw.central_left V hV)
      rwa [map_mul, map_mul] at h0
    · have h0 := hzero (hw.central_right V hV)
      rwa [map_mul, map_mul] at h0
  have hXsC := hcentralTerms _ (Or.inl rfl)
  have hTrC := hcentralTerms _ (Or.inr (Or.inl rfl))
  have hhalf (a x : Q) (c : Commute a x) : (2⁻¹ : ℂ) • (a * x + x * a) = a * x := by
    rw [← c.eq, ← two_smul ℂ (a * x), smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      one_smul]
  have hX (k : Fin 4) : q (cycleCoefficient E α β R T k) =
      ![q α * q (outerField E R), q α * q (outerSine E), q β * q (innerField E T),
        q β * q (innerSine E)] k := by
    fin_cases k
    · change q ((2⁻¹ : ℂ) • (α * outerField E R + outerField E R * α)) = _
      rw [map_smul, map_add, map_mul, map_mul]
      exact hhalf _ _ hXsC.1
    · exact map_mul q _ _
    · change q ((2⁻¹ : ℂ) • (β * innerField E T + innerField E T * β)) = _
      rw [map_smul, map_add, map_mul, map_mul]
      exact hhalf _ _ hTrC.2
    · exact map_mul q _ _
  have hL (k : Fin 4) : q (liftCoefficient E R k) =
      ![q (outerField E R), q (outerSine E), 0, 0] k := by
    fin_cases k
    · rfl
    · rfl
    · exact map_zero q
    · exact map_zero q
  have hreal : q (doubleField E ((2⁻¹ : ℂ) • ((M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) +
      star (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1)))))) = q (doubleField E (M * R)) := by
    refine hzero ?_
    rw [doubleField_sub]
    exact doubleField_mem_compact E hC.real_part
  have himaginary : q (doubleField E ((-(Complex.I * 2⁻¹) : ℂ) •
      ((M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) -
        star (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1)))))) =
      q (doubleField E (N * T)) := by
    refine hzero ?_
    rw [doubleField_sub]
    exact doubleField_mem_compact E hC.imaginary_part
  have hY (k : Fin 4) :
      q (targetCoefficient E (M * (2 * P - 1) + Complex.I • (N * (2 * S - 1))) k) =
        ![q (doubleField E (M * R)), q (outerSine E), q (doubleField E (N * T)),
          q (outerCosine E) * q (innerSine E)] k := by
    fin_cases k
    · exact hreal
    · rfl
    · exact himaginary
    · exact map_mul q _ _
  exact ⟨hX, hL, hY⟩

theorem oddProduct_translate {Q : Type*} [CStarAlgebra Q] [PartialOrder Q]
    [StarOrderedRing Q] (q : W →⋆ₐ[ℂ] Q)
    (hq0 : ∀ z : W, z.val ∈ E.suspension.suspension.module.hilbert.compactOperators → q z = 0)
    {R T M N : D} {α β : W} (h : OddProductInput E π R T M N)
    (hw : SelectedWeights E.suspension.suspension.module (squareRepresentation E π)
      (annihilatedSet E R T) (commutingSet E R T M N) α β) (g : G) (k : Fin 4) :
    q (E.suspension.suspension.module.translate g (cycleCoefficient E α β R T k)) =
      q (cycleCoefficient E α β R T k) := by
  have hzero {z w : W} (e : (z - w).val ∈ E.suspension.suspension.module.hilbert.compactOperators) :
      q z = q w := by
    have h0 := hq0 _ e
    rwa [map_sub, sub_eq_zero] at h0
  have hcentralTerms (V : W) (hV : V ∈ commutingSet E R T M N) :
      Commute (q α) (q V) ∧ Commute (q β) (q V) := by
    refine ⟨?_, ?_⟩
    · have h0 := hzero (hw.central_left V hV)
      rwa [map_mul, map_mul] at h0
    · have h0 := hzero (hw.central_right V hV)
      rwa [map_mul, map_mul] at h0
  have hXsC := hcentralTerms _ (Or.inl rfl)
  have hTrC := hcentralTerms _ (Or.inr (Or.inl rfl))
  obtain ⟨αs, hαs⟩ := hw.positive_left
  obtain ⟨βs, hβs⟩ := hw.positive_right
  have hαa : star α = α := by rw [hαs, star_mul, star_star]
  have hβa : star β = β := by rw [hβs, star_mul, star_star]
  have hkill (f : A.susp.alg.carrier) : q α * q (squareRepresentation E π f) = 0 := by
    rw [← map_mul]
    exact hq0 _ (hw.kills f)
  have hkill' (f : A.susp.alg.carrier) : q (squareRepresentation E π f) * q α = 0 := by
    have h0 := congrArg star (hkill (star f))
    simp only [star_mul, star_zero, ← map_star, star_star, hαa] at h0
    exact h0
  have hann (z : W) (hz : z ∈ annihilatedSet E R T) : q β * q z = 0 := by
    rw [← map_mul]
    exact hq0 _ (hw.annihilates z hz)
  have htα (g : G) : q (E.suspension.suspension.module.translate g α) = q α :=
    hzero (hw.invariant_left g)
  have htβ (g : G) : q (E.suspension.suspension.module.translate g β) = q β :=
    hzero (hw.invariant_right g)
  have htm (g : G) (V Z : W) : E.suspension.suspension.module.translate g (V * Z) =
      E.suspension.suspension.module.translate g V *
        E.suspension.suspension.module.translate g Z :=
    map_mul (multiplierAction E.suspension.suspension.module g) V Z
  have hta (g : G) (V Z : W) : E.suspension.suspension.module.translate g (V + Z) =
      E.suspension.suspension.module.translate g V +
        E.suspension.suspension.module.translate g Z :=
    map_add (multiplierAction E.suspension.suspension.module g) V Z
  have hts (g : G) (c : ℂ) (V : W) : E.suspension.suspension.module.translate g (c • V) =
      c • E.suspension.suspension.module.translate g V :=
    (multiplierAction E.suspension.suspension.module).smul_toMonoidHom g c V
  have htos (g : G) : E.suspension.suspension.module.translate g (outerSine E) = outerSine E := by
    refine (translate_biHom E g _).trans (congrArg (biHom E) ?_)
    exact translateSquare_outerScalar E g sineWeight
  have htis (g : G) : E.suspension.suspension.module.translate g (innerSine E) = innerSine E := by
    refine (translate_biHom E g _).trans (congrArg (biHom E) ?_)
    exact translateSquare_innerScalar E g sineWeight
  have htX (g : G) : q (E.suspension.suspension.module.translate g (outerField E R)) *
        q α = q (outerField E R) * q α ∧
      q α * q (E.suspension.suspension.module.translate g (outerField E R)) =
        q α * q (outerField E R) := by
    obtain ⟨a, ha⟩ := h.source.translate g
    obtain ⟨f, hf⟩ := outerField_representation E π a
    have e : E.suspension.suspension.module.translate g (outerField E R) =
        outerField E R + squareRepresentation E π f := by
      rw [translate_outerField, ← hf, ← ha, ← outerField_sub]
      abel
    have e' : q (E.suspension.suspension.module.translate g (outerField E R)) =
        q (outerField E R) + q (squareRepresentation E π f) :=
      (congrArg q e).trans (map_add q _ _)
    have h0 := hkill f
    have h0' := hkill' f
    rw [e']
    generalize q (squareRepresentation E π f) = k at h0 h0' ⊢
    generalize q (outerField E R) = i
    generalize q α = a at h0 h0' ⊢
    rw [add_mul, mul_add, h0, h0', add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have htT (g : G) : q β * q (E.suspension.suspension.module.translate g (innerField E T)) =
        q β * q (innerField E T) ∧
      q (E.suspension.suspension.module.translate g (innerField E T)) * q β =
        q (innerField E T) * q β := by
    have e : E.suspension.suspension.module.translate g (innerField E T) =
        innerField E T + annihilatedTranslate E T g := by
      rw [translate_innerField, annihilatedTranslate, ← innerField_sub]
      abel
    have h0 := hann _ (Or.inr ⟨g, rfl⟩ : annihilatedTranslate E T g ∈ annihilatedSet E R T)
    have hsa : star (annihilatedTranslate E T g) = annihilatedTranslate E T g := by
      refine star_innerField E ?_
      have h1 : star (E.module.translate g T) = E.module.translate g T := by
        refine (IsometricAction.PreservesStar.map_star
          (α := multiplierAction E.module) g T).symm.trans ?_
        rw [h.operator_star]
        rfl
      rw [star_sub, h1, h.operator_star]
    have h0' : q (annihilatedTranslate E T g) * q β = 0 := by
      have h1 := congrArg star h0
      simp only [star_mul, star_zero, ← map_star, hsa, hβa] at h1
      exact h1
    have e' : q (E.suspension.suspension.module.translate g (innerField E T)) =
        q (innerField E T) + q (annihilatedTranslate E T g) :=
      (congrArg q e).trans (map_add q _ _)
    rw [e']
    generalize q (annihilatedTranslate E T g) = k at h0 h0' ⊢
    generalize q (innerField E T) = i
    generalize q β = b at h0 h0' ⊢
    rw [mul_add, add_mul, h0, h0', add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have hform (a x : W) : q ((2⁻¹ : ℂ) • (a * x + x * a)) =
      (2⁻¹ : ℂ) • (q a * q x + q x * q a) := by
    refine (map_smul q _ _).trans (congrArg _ ?_)
    exact (map_add q _ _).trans (congrArg₂ (· + ·) (map_mul q _ _) (map_mul q _ _))
  have hfirst (a x : W) : E.suspension.suspension.module.translate g
        ((2⁻¹ : ℂ) • (a * x + x * a)) =
      (2⁻¹ : ℂ) • (E.suspension.suspension.module.translate g a *
          E.suspension.suspension.module.translate g x +
        E.suspension.suspension.module.translate g x *
          E.suspension.suspension.module.translate g a) :=
    (hts g _ _).trans (congrArg _ ((hta g _ _).trans
      (congrArg₂ (· + ·) (htm g _ _) (htm g _ _))))
  have hsecond (a x : W) (e : E.suspension.suspension.module.translate g x = x)
      (ea : q (E.suspension.suspension.module.translate g a) = q a) :
      q (E.suspension.suspension.module.translate g (a * x)) = q (a * x) := by
    refine (congrArg q ((htm g a x).trans (congrArg _ e))).trans ?_
    refine (map_mul q _ _).trans (Eq.trans ?_ (map_mul q a x).symm)
    exact congrArg (· * q x) ea
  have htranslate (k : Fin 4) :
      q (E.suspension.suspension.module.translate g (cycleCoefficient E α β R T k)) =
        q (cycleCoefficient E α β R T k) := by
    fin_cases k
    · refine (congrArg q (hfirst α (outerField E R))).trans ?_
      refine (hform _ _).trans (Eq.trans ?_ (hform α (outerField E R)).symm)
      rw [htα g, (htX g).1, (htX g).2]
    · exact hsecond α (outerSine E) (htos g) (htα g)
    · refine (congrArg q (hfirst β (innerField E T))).trans ?_
      refine (hform _ _).trans (Eq.trans ?_ (hform β (innerField E T)).symm)
      rw [htβ g, (htT g).1, (htT g).2]
    · exact hsecond β (innerSine E) (htis g) (htβ g)
  exact htranslate k

theorem continuous_cycleCoefficient {R T M N : D} {α β : W} (h : OddProductInput E π R T M N)
    (hw : SelectedWeights E.suspension.suspension.module (squareRepresentation E π)
      (annihilatedSet E R T) (commutingSet E R T M N) α β) (k : Fin 4) :
    Continuous fun g : G =>
      E.suspension.suspension.module.translate g (cycleCoefficient E α β R T k) := by
  have htm (g : G) (V Z : W) : E.suspension.suspension.module.translate g (V * Z) =
      E.suspension.suspension.module.translate g V *
        E.suspension.suspension.module.translate g Z :=
    map_mul (multiplierAction E.suspension.suspension.module g) V Z
  have hta (g : G) (V Z : W) : E.suspension.suspension.module.translate g (V + Z) =
      E.suspension.suspension.module.translate g V +
        E.suspension.suspension.module.translate g Z :=
    map_add (multiplierAction E.suspension.suspension.module g) V Z
  have hts (g : G) (c : ℂ) (V : W) : E.suspension.suspension.module.translate g (c • V) =
      c • E.suspension.suspension.module.translate g V :=
    (multiplierAction E.suspension.suspension.module).smul_toMonoidHom g c V
  have htos (g : G) : E.suspension.suspension.module.translate g (outerSine E) = outerSine E := by
    refine (translate_biHom E g _).trans (congrArg (biHom E) ?_)
    exact translateSquare_outerScalar E g sineWeight
  have htis (g : G) : E.suspension.suspension.module.translate g (innerSine E) = innerSine E := by
    refine (translate_biHom E g _).trans (congrArg (biHom E) ?_)
    exact translateSquare_innerScalar E g sineWeight
  have hα : Continuous fun g : G => E.suspension.suspension.module.translate g α :=
    hw.continuous_left
  have hβ : Continuous fun g : G => E.suspension.suspension.module.translate g β :=
    hw.continuous_right
  have hXc : Continuous fun g : G =>
      E.suspension.suspension.module.translate g (outerField E R) :=
    (continuous_outerField E h.source.continuous).congr fun g =>
      (translate_outerField E g R).symm
  have hTc : Continuous fun g : G =>
      E.suspension.suspension.module.translate g (innerField E T) :=
    (continuous_innerField E h.operator_continuous).congr fun g =>
      (translate_innerField E g T).symm
  fin_cases k
  · exact (((hα.mul hXc).add (hXc.mul hα)).const_smul (2⁻¹ : ℂ)).congr fun g =>
      ((hts g _ _).trans (congrArg _ ((hta g _ _).trans
        (congrArg₂ (· + ·) (htm g _ _) (htm g _ _))))).symm
  · exact (hα.mul continuous_const).congr fun g =>
      ((htm g _ _).trans (congrArg _ (htos g))).symm
  · exact (((hβ.mul hTc).add (hTc.mul hβ)).const_smul (2⁻¹ : ℂ)).congr fun g =>
      ((hts g _ _).trans (congrArg _ ((hta g _ _).trans
        (congrArg₂ (· + ·) (htm g _ _) (htm g _ _))))).symm
  · exact (hβ.mul continuous_const).congr fun g =>
      ((htm g _ _).trans (congrArg _ (htis g))).symm

end Bost.Asymptotic
