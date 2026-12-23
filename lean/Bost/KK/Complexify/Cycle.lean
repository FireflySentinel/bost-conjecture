module

public import Bost.KK.Complexify.Operators
public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section

namespace Bost.KK.Complexify

open Complex Bost.Analytic

universe w


variable {G : Type*} [Group G]

section Action

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] (D : CplxData B B')

def IsCompat (β : IsometricAction ℝ G B) (β' : IsometricAction ℂ G B') : Prop :=
  ∀ g b, β' g (D.j b) = D.j (β g b)

variable {D} {β : IsometricAction ℝ G B} {β' : IsometricAction ℂ G B'}

theorem IsCompat.apply_mk (h : IsCompat D β β') (g : G) (a b : B) :
    β' g (D.j a + I • D.j b) = D.j (β g a) + I • D.j (β g b) := by
  rw [map_add, IsometricAction.map_smul, h, h]

theorem IsCompat.apply_eq (h : IsCompat D β β') (g : G) (z : B') :
    β' g z = D.j (β g (D.re z)) + I • D.j (β g (D.im z)) := by
  conv_lhs => rw [← D.mk_re_im z]
  exact h.apply_mk g _ _

theorem IsCompat.re_apply (h : IsCompat D β β') (g : G) (z : B') :
    D.re (β' g z) = β g (D.re z) := by
  rw [h.apply_eq, D.re_mk]

theorem IsCompat.im_apply (h : IsCompat D β β') (g : G) (z : B') :
    D.im (β' g z) = β g (D.im z) := by
  rw [h.apply_eq, D.im_mk]

theorem continuous_j : Continuous D.j :=
  (AddMonoidHomClass.isometry_of_norm D.j D.norm_j).continuous

theorem IsCompat.stronglyContinuous [TopologicalSpace G] (h : IsCompat D β β')
    [hβ : β.StronglyContinuous] : β'.StronglyContinuous where
  continuous_orbit z := by
    simp only [h.apply_eq]
    exact ((continuous_j (D := D)).comp (hβ.continuous_orbit _)).add
      (((continuous_j (D := D)).comp (hβ.continuous_orbit _)).const_smul I)

end Action

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B]
  [StarModule ℝ B] {B' : Type*} [NonUnitalCStarAlgebra B'] {D : CplxData B B'}
  {β : IsometricAction ℝ G B} {β' : IsometricAction ℂ G B'}

namespace EquivModule

variable (E : EquivariantHilbertModule.{w} β)

def actL (g : G) : E.hilbert.V →L[ℝ] E.hilbert.V := (E.act g).toLinearIsometry.toContinuousLinearMap

omit [StarModule ℝ B] in
@[simp] theorem actL_apply (g : G) (x : E.hilbert.V) : actL E g x = E.act g x := rfl

omit [StarModule ℝ B] in
theorem inner_cmap_act (hc : IsCompat D β β') (g : G) (u w : (hilbert D E.hilbert).V) :
    (hilbert D E.hilbert).inner (cmap (actL E g) u) (cmap (actL E g) w) =
      β' g ((hilbert D E.hilbert).inner u w) := by
  simp only [hinner_def, hre_cmap, him_cmap, actL_apply, E.act_inner, hc.apply_mk]
  simp only [map_add, map_sub]

omit [StarModule ℝ B] in
theorem norm_cmap_act (hc : IsCompat D β β') (g : G) (u : (hilbert D E.hilbert).V) :
    ‖cmap (actL E g) u‖ = ‖u‖ := by
  have h : ‖cmap (D := D) (actL E g) u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← (hilbert D E.hilbert).inner_norm, ← (hilbert D E.hilbert).inner_norm,
      inner_cmap_act E hc, IsometricAction.norm_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

omit [StarModule ℝ B] in
theorem cmap_act_mul (g h : G) (u : (hilbert D E.hilbert).V) :
    cmap (actL E (g * h)) u = cmap (D := D) (actL E g) (cmap (actL E h) u) :=
  hext (by simp [E.act_mul]) (by simp [E.act_mul])

omit [StarModule ℝ B] in
theorem cmap_act_one (u : (hilbert D E.hilbert).V) : cmap (D := D) (actL E 1) u = u :=
  hext (by simp [E.act_one]) (by simp [E.act_one])

def cact (hc : IsCompat D β β') (g : G) :
    (hilbert D E.hilbert).V ≃ₗᵢ[ℂ] (hilbert D E.hilbert).V where
  toFun := cmap (actL E g)
  invFun := cmap (actL E g⁻¹)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv u := by rw [← cmap_act_mul, inv_mul_cancel, cmap_act_one]
  right_inv u := by rw [← cmap_act_mul, mul_inv_cancel, cmap_act_one]
  norm_map' := norm_cmap_act E hc g

omit [StarModule ℝ B] in
@[simp] theorem cact_apply (hc : IsCompat D β β') (g : G) (u : (hilbert D E.hilbert).V) :
    cact E hc g u = cmap (actL E g) u := rfl

abbrev complexify (hc : IsCompat D β β') : EquivariantHilbertModule.{w} β' where
  hilbert := hilbert D E.hilbert
  act := cact E hc
  act_one u := cmap_act_one E u
  act_mul g h u := cmap_act_mul E g h u
  act_right g u b := hext (by simp [E.act_right, hc.re_apply, hc.im_apply])
    (by simp [E.act_right, hc.re_apply, hc.im_apply])
  act_inner g u w := inner_cmap_act E hc g u w

omit [StarModule ℝ B] in
@[simp] theorem complexify_hilbert (hc : IsCompat D β β') :
    (complexify E hc).hilbert = hilbert D E.hilbert := rfl

omit [StarModule ℝ B] in
theorem complexify_translateMap (hc : IsCompat D β β') (g : G) (T : E.hilbert.V →L[ℝ] E.hilbert.V) :
    (complexify E hc).translateMap g (cmap (D := D) T) = cmap (D := D) (E.translateMap g T) :=
  cext (fun _ => rfl) (fun _ => rfl)

theorem complexify_translate (hc : IsCompat D β β') (g : G) (T : E.hilbert.adjointable) :
    (complexify E hc).translate g (cadj T) = cadj (E.translate g T) :=
  Subtype.ext (complexify_translateMap E hc g T.val)

instance complexify_stronglyContinuous [TopologicalSpace G] (hc : IsCompat D β β')
    [hE : E.StronglyContinuous] : (complexify E hc).StronglyContinuous where
  continuous_orbit u := by
    have h : Continuous fun g : G => (htoProdL (D := D) (M := E.hilbert)).symm (E.act g (hre u), E.act g (him u)) :=
      (htoProdL (D := D) (M := E.hilbert)).symm.continuous.comp ((hE.continuous_orbit _).prodMk (hE.continuous_orbit _))
    exact h

end EquivModule

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  {A' : Type*} [NonUnitalCStarAlgebra A'] {DA : CplxData A A'}
  {α : IsometricAction ℝ G A} {α' : IsometricAction ℂ G A'}

section Rep

variable {M : HilbertModule ℝ B} (π : A →ₙₐ[ℝ] (M.V →L[ℝ] M.V))

omit [CStarRing A] [StarModule ℝ B] in
theorem cmap_mul_crep (T : M.V →L[ℝ] M.V) (z : A') :
    cmap T * crep (D := D) DA π z = cmap (T * π (DA.re z)) + I • cmap (T * π (DA.im z)) := by
  rw [crep_apply, mul_add, mul_smul_comm, cmap_mul, cmap_mul]

omit [CStarRing A] [StarModule ℝ B] in
theorem crep_mul_cmap (T : M.V →L[ℝ] M.V) (z : A') :
    crep (D := D) DA π z * cmap T = cmap (π (DA.re z) * T) + I • cmap (π (DA.im z) * T) := by
  rw [crep_apply, add_mul, smul_mul_assoc, cmap_mul, cmap_mul]

omit [CStarRing A] [StarModule ℝ B] in
theorem cmap_mul_crep_mem {T : M.V →L[ℝ] M.V} (h : ∀ a, T * π a ∈ M.compactOperators) (z : A') :
    cmap T * crep (D := D) DA π z ∈ (hilbert D M).compactOperators := by
  rw [cmap_mul_crep]
  exact add_mem (cmap_mem_compact (h _)) (Submodule.smul_mem _ _ (cmap_mem_compact (h _)))

omit [CStarRing A] [StarModule ℝ B] in
theorem commutator_crep_mem {T : M.V →L[ℝ] M.V}
    (h : ∀ a, T * π a - π a * T ∈ M.compactOperators) (z : A') :
    cmap T * crep (D := D) DA π z - crep DA π z * cmap T ∈ (hilbert D M).compactOperators := by
  have e : cmap T * crep (D := D) DA π z - crep DA π z * cmap T =
      cmap (T * π (DA.re z) - π (DA.re z) * T) + I • cmap (T * π (DA.im z) - π (DA.im z) * T) := by
    rw [cmap_mul_crep, crep_mul_cmap, cmap_sub, cmap_sub, smul_sub]
    abel
  rw [e]
  exact add_mem (cmap_mem_compact (h _)) (Submodule.smul_mem _ _ (cmap_mem_compact (h _)))

end Rep

namespace KCycle

variable (hα : IsCompat DA α α') (hβ : IsCompat D β β')

omit [StarModule ℝ B] in
theorem countablyGenerated {M : HilbertModule ℝ B} (h : M.CountablyGenerated) :
    (hilbert D M).CountablyGenerated := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun n => hmk (x n) 0, ?_⟩
  set S := Submodule.span ℝ {z : M.V | ∃ n b, M.right b (x n) = z}
  set S' := Submodule.span ℂ {z : (hilbert D M).V | ∃ n b, (hilbert D M).right b (hmk (x n) 0) = z}
  have h0 : ∀ s ∈ S, hmk (D := D) s 0 ∈ S' := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨n, b, rfl⟩ := hs
      refine Submodule.subset_span ⟨n, D.j b, hext ?_ ?_⟩
      · simp
      · simp
    | zero => exact S'.zero_mem
    | add s t _ _ hs ht =>
      have : hmk (D := D) (s + t) 0 = hmk s 0 + hmk t 0 := hext (by simp) (by simp)
      rw [this]
      exact S'.add_mem hs ht
    | smul r s _ hs =>
      have : hmk (D := D) (r • s) 0 = (r : ℂ) • hmk s 0 := hext (by simp) (by simp)
      rw [this]
      exact S'.smul_mem _ hs
  have hsub : htoProdL.symm '' ((S : Set M.V) ×ˢ (S : Set M.V)) ⊆ (S' : Set (hilbert D M).V) := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    rw [htoProdL_symm_apply, hmk_eq]
    exact S'.add_mem (h0 s hs) (S'.smul_mem _ (h0 t ht))
  exact (htoProdL.symm.surjective.denseRange.dense_image htoProdL.symm.continuous
    (hx.prod hx)).mono hsub

def complexify (c : KasparovCycle.{w} α β) : KasparovCycle.{w} α' β' where
  E := EquivModule.complexify c.E hβ
  countablyGenerated := countablyGenerated c.countablyGenerated
  grading := cadj (D := D) c.grading
  grading_star := by rw [star_cadj, c.grading_star]
  grading_square := by rw [← cadj_mul, c.grading_square, cadj_one]
  grading_equivariant g := by
    rw [EquivModule.complexify_translate, c.grading_equivariant]
  representation := crep (D := D) DA c.representation
  representation_star := isAdjoint_crep (D := D) DA c.representation_star
  representation_bound := norm_crep_le DA c.representation_star
  representation_even z := by
    change cmap (D := D) c.grading.val * crep (D := D) DA c.representation z =
      crep (D := D) DA c.representation z * cmap (D := D) c.grading.val
    rw [cmap_mul_crep, crep_mul_cmap, c.representation_even, c.representation_even]
  representation_equivariant g z := by
    change (EquivModule.complexify c.E hβ).translateMap g (crep (D := D) DA c.representation z) = _
    rw [crep_apply, crep_apply, map_add, map_smul, EquivModule.complexify_translateMap,
      EquivModule.complexify_translateMap, c.representation_equivariant,
      c.representation_equivariant, hα.re_apply, hα.im_apply]
  operator := cadj (D := D) c.operator
  operator_odd := by rw [← cadj_mul, ← cadj_mul, c.operator_odd, cadj_neg]
  compact_commutator z := commutator_crep_mem (D := D) (DA := DA) c.representation
    c.compact_commutator z
  compact_square z := by
    change (cmap (D := D) c.operator.val * cmap (D := D) c.operator.val - 1) * crep (D := D) DA c.representation z ∈ _
    rw [← cmap_mul, ← cmap_one, ← cmap_sub]
    exact cmap_mul_crep_mem (D := D) (DA := DA) c.representation c.compact_square z
  compact_adjoint z := by
    change (cmap (D := D) c.operator.val - (star (cadj (D := D) c.operator)).val) *
      crep (D := D) DA c.representation z ∈ _
    rw [star_cadj, cadj_val, ← cmap_sub]
    exact cmap_mul_crep_mem (D := D) (DA := DA) c.representation c.compact_adjoint z
  compact_equivariance g z := by
    change ((EquivModule.complexify c.E hβ).translateMap g (cmap (D := D) c.operator.val) -
      cmap (D := D) c.operator.val) * crep (D := D) DA c.representation z ∈ _
    rw [EquivModule.complexify_translateMap, ← cmap_sub]
    exact cmap_mul_crep_mem (D := D) (DA := DA) c.representation (c.compact_equivariance g) z

omit [CStarRing A] in
@[simp] theorem complexify_E (c : KasparovCycle.{w} α β) :
    (complexify hα hβ c).E = EquivModule.complexify c.E hβ := rfl

omit [CStarRing A] in
@[simp] theorem complexify_grading (c : KasparovCycle.{w} α β) :
    (complexify hα hβ c).grading = cadj (D := D) c.grading := rfl

omit [CStarRing A] in
@[simp] theorem complexify_operator (c : KasparovCycle.{w} α β) :
    (complexify hα hβ c).operator = cadj (D := D) c.operator := rfl

omit [CStarRing A] in
@[simp] theorem complexify_representation (c : KasparovCycle.{w} α β) :
    (complexify hα hβ c).representation = crep (D := D) DA c.representation := rfl

end KCycle

namespace CKCycle

variable [TopologicalSpace G] (hα : IsCompat DA α α') (hβ : IsCompat D β β')

def complexify (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) :
    ContinuousKasparovCycle.{_, _, _, _, w} α' β' where
  toKasparovCycle := KCycle.complexify hα hβ c.toKasparovCycle
  continuous_domain := by
    have := c.continuous_domain
    exact hα.stronglyContinuous
  continuous_codomain := by
    have := c.continuous_codomain
    exact hβ.stronglyContinuous
  continuous_module := by
    have := c.continuous_module
    exact EquivModule.complexify_stronglyContinuous c.E hβ
  continuous_equivariance_defect z := by
    change Continuous fun g : G => ((EquivModule.complexify c.E hβ).translateMap g
      (cmap (D := D) c.operator.val) - cmap (D := D) c.operator.val) * crep (D := D) DA c.representation z
    have hr := (continuous_cmap (D := D) (M := c.E.hilbert) (N := c.E.hilbert)).comp
      (c.continuous_equivariance_defect (DA.re z))
    have hi := (continuous_cmap (D := D) (M := c.E.hilbert) (N := c.E.hilbert)).comp
      (c.continuous_equivariance_defect (DA.im z))
    apply Continuous.congr (hr.add (hi.const_smul I))
    intro g
    rw [EquivModule.complexify_translateMap, ← cmap_sub, cmap_mul_crep]
    rfl

omit [CStarRing A] in
@[simp] theorem complexify_toKasparovCycle (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) :
    (complexify hα hβ c).toKasparovCycle = KCycle.complexify hα hβ c.toKasparovCycle := rfl

end CKCycle

end Bost.KK.Complexify
