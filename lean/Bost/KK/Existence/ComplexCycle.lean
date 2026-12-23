module

public import Bost.KK.Existence.ComplexAction
public import Bost.Analytic.HilbertModuleComplete

@[expose] public section

noncomputable section

namespace Bost.KK.Existence

open Complex Analytic

universe w

variable {G : Type*} [Group G]
  {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B] [StarModule ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  (RB : RealForm B B')

namespace ComplexModule

open Cx

variable (M : HilbertModule ℝ B)

omit [StarModule ℝ B] in
theorem isAdjoint_smul {T S : (module RB M).V →L[ℂ] (module RB M).V}
    (h : (module RB M).IsAdjoint T S) (c : ℂ) :
    (module RB M).IsAdjoint (c • T) (star c • S) := fun x y => by
  rw [smul_apply, smul_apply,
    (module RB M).inner_smul_left, (module RB M).inner_smul, h]

omit [StarModule ℝ B] in
theorem continuous_realEmbed : Continuous (realEmbed RB M) :=
  (AddMonoidHomClass.isometry_of_norm (realEmbed RB M) (norm_realEmbed RB M)).continuous

omit [StarModule ℝ B] in
theorem complexify_embed_eq (T : M.V →L[ℝ] M.V) (z : Cx M.V) :
    complexify RB M T (embed RB M z) =
      realEmbed RB M (T (fst z)) + I • realEmbed RB M (T (snd z)) := by
  rw [complexify_embed]
  exact embed_mk RB M _ _

theorem complexify_star (T : M.adjointable) :
    star (complexifyAdj RB M T) = complexifyAdj RB M (star T) :=
  Subtype.ext (((module RB M).isAdjoint_star _).unique
    (complexify_isAdjoint RB M (M.isAdjoint_star T)))

theorem complexifyAdj_mul (T S : M.adjointable) :
    complexifyAdj RB M (T * S) = complexifyAdj RB M T * complexifyAdj RB M S :=
  Subtype.ext (complexify_mul RB M T.val S.val)

theorem complexifyAdj_one : complexifyAdj RB M 1 = 1 :=
  Subtype.ext (complexify_one RB M)

theorem complexifyAdj_neg (T : M.adjointable) :
    complexifyAdj RB M (-T) = -complexifyAdj RB M T :=
  Subtype.ext (complexify_neg RB M T.val)

omit [StarModule ℝ B] in
theorem countablyGenerated (h : M.CountablyGenerated) : (module RB M).CountablyGenerated := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun n => realEmbed RB M (x n), ?_⟩
  set S := Submodule.span ℂ
    {z : (module RB M).V | ∃ n b, (module RB M).right b (realEmbed RB M (x n)) = z}
  have h₁ : ∀ v ∈ Submodule.span ℝ {z : M.V | ∃ n b, M.right b (x n) = z},
      realEmbed RB M v ∈ S := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, b, rfl⟩ := hv
      exact Submodule.subset_span ⟨n, RB.ι b, right_realEmbed RB M b (x n)⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add u v _ _ hu hv => rw [map_add]; exact S.add_mem hu hv
    | smul r v _ hv =>
      rw [map_smul, ← Complex.coe_smul]
      exact S.smul_mem (r : ℂ) hv
  have h₂ : ∀ v : M.V, realEmbed RB M v ∈ S.topologicalClosure := by
    intro v
    have hpre : IsClosed {u : M.V | realEmbed RB M u ∈ S.topologicalClosure} :=
      S.isClosed_topologicalClosure.preimage (continuous_realEmbed RB M)
    exact closure_minimal (fun u hu => by
      change realEmbed RB M u ∈ S.topologicalClosure
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact subset_closure (h₁ u hu)) hpre (hx v)
  intro w
  rw [← Submodule.topologicalClosure_coe]
  refine closure_minimal ?_ S.isClosed_topologicalClosure ((denseRange_embed RB M) w)
  rintro _ ⟨z, rfl⟩
  rw [SetLike.mem_coe, ← show mk (fst z) (snd z) = z from rfl, embed_mk]
  exact S.topologicalClosure.add_mem (h₂ _) (S.topologicalClosure.smul_mem I (h₂ _))

end ComplexModule

namespace ComplexCycle

open ComplexModule ComplexAction Cx

variable {β : IsometricAction ℝ G B} [β.PreservesStar] (E : EquivariantHilbertModule.{w} β)

def actCLM (g : G) : E.hilbert.V →L[ℝ] E.hilbert.V :=
  (E.act g).toLinearIsometry.toContinuousLinearMap

omit [StarModule ℝ B] [β.PreservesStar] in
@[simp] theorem actCLM_apply (g : G) (x : E.hilbert.V) : actCLM E g x = E.act g x := rfl

omit [StarModule ℝ B] [β.PreservesStar] in
theorem actCLM_mul (g h : G) : actCLM E (g * h) = actCLM E g * actCLM E h :=
  ContinuousLinearMap.ext fun x => E.act_mul g h x

omit [StarModule ℝ B] [β.PreservesStar] in
theorem actCLM_one : actCLM E 1 = 1 := ContinuousLinearMap.ext fun x => E.act_one x

omit [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem pairFun_act (g : G) (z w : Cx E.hilbert.V) :
    pairFun RB E.hilbert (opFun E.hilbert (actCLM E g) z) (opFun E.hilbert (actCLM E g) w) =
      complexifyAction RB β g (pairFun RB E.hilbert z w) := by
  rw [complexifyAction_apply, actHom_apply, re_pairFun, im_pairFun, pairFun]
  simp only [fst_opFun, snd_opFun, actCLM_apply, E.act_inner, map_add, map_sub]

def actC (g : G) : (module RB E.hilbert).V →L[ℂ] (module RB E.hilbert).V :=
  complexify RB E.hilbert (actCLM E g)

omit [β.PreservesStar] [StarModule ℝ B] in
theorem actC_mul (g h : G) : actC RB E (g * h) = actC RB E g * actC RB E h := by
  rw [actC, actCLM_mul, complexify_mul]; rfl

omit [β.PreservesStar] [StarModule ℝ B] in
theorem actC_one : actC RB E 1 = 1 := by rw [actC, actCLM_one, complexify_one]

omit [StarModule ℝ B] in
theorem inner_actC (g : G) (v w : (module RB E.hilbert).V) :
    (module RB E.hilbert).inner (actC RB E g v) (actC RB E g w) =
      complexifyAction RB β g ((module RB E.hilbert).inner v w) :=
  (preHilbert RB E.hilbert).inner_extend_twist (opFun E.hilbert (actCLM E g)) _ (by positivity)
    (opFun_bound RB E.hilbert (actCLM E g)) (complexifyAction RB β g)
    ((complexifyAction RB β).continuous g) (pairFun_act RB E g) v w

omit [StarModule ℝ B] in
theorem norm_actC (g : G) (v : (module RB E.hilbert).V) : ‖actC RB E g v‖ = ‖v‖ := by
  have h := congrArg norm (inner_actC RB E g v v)
  rw [IsometricAction.norm_apply, (module RB E.hilbert).inner_norm,
    (module RB E.hilbert).inner_norm] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

omit [β.PreservesStar] [StarModule ℝ B] in
theorem actC_inv_actC (g : G) (v : (module RB E.hilbert).V) :
    actC RB E g⁻¹ (actC RB E g v) = v := by
  rw [← mul_apply_eq_comp, ← actC_mul, inv_mul_cancel, actC_one,
    one_apply_eq_self]

omit [β.PreservesStar] [StarModule ℝ B] in
theorem actC_actC_inv (g : G) (v : (module RB E.hilbert).V) :
    actC RB E g (actC RB E g⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← actC_mul, mul_inv_cancel, actC_one,
    one_apply_eq_self]

def actE (g : G) : (module RB E.hilbert).V ≃ₗᵢ[ℂ] (module RB E.hilbert).V where
  toFun := actC RB E g
  invFun := actC RB E g⁻¹
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := actC_inv_actC RB E g
  right_inv := actC_actC_inv RB E g
  norm_map' := norm_actC RB E g

omit [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem opFun_act_rightFun (g : G) (b : B') (z : Cx E.hilbert.V) :
    opFun E.hilbert (actCLM E g) (rightFun RB E.hilbert b z) =
      rightFun RB E.hilbert (complexifyAction RB β g b) (opFun E.hilbert (actCLM E g) z) := by
  ext <;> simp only [fst_opFun, snd_opFun, fst_rightFun, snd_rightFun, actCLM_apply, map_sub,
    map_add, E.act_right, complexifyAction_apply, re_actHom, im_actHom]

omit [StarModule ℝ B] in
theorem actC_right (g : G) (b : B') (v : (module RB E.hilbert).V) :
    actC RB E g ((module RB E.hilbert).right b v) =
      (module RB E.hilbert).right (complexifyAction RB β g b) (actC RB E g v) := by
  have h : (actC RB E g).comp ((module RB E.hilbert).right b) =
      ((module RB E.hilbert).right (complexifyAction RB β g b)).comp (actC RB E g) :=
    ext_embed RB E.hilbert fun z => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, right_embed, actC,
        complexify_embed, complexify_embed, right_embed, opFun_act_rightFun]
  exact congrArg (fun F => F v) h

abbrev equivariant : EquivariantHilbertModule.{w} (complexifyAction RB β) where
  hilbert := module RB E.hilbert
  act := actE RB E
  act_one x := by
    change actC RB E 1 x = x
    rw [actC_one, one_apply_eq_self]
  act_mul g h x := by
    change actC RB E (g * h) x = actC RB E g (actC RB E h x)
    rw [actC_mul]; rfl
  act_right g x b := actC_right RB E g b x
  act_inner := inner_actC RB E

omit [StarModule ℝ B] in
theorem equivariant_act (g : G) (v : (module RB E.hilbert).V) :
    (equivariant RB E).act g v = actC RB E g v := rfl

omit [StarModule ℝ B] in
theorem translateMap_complexify (g : G) (T : E.hilbert.V →L[ℝ] E.hilbert.V) :
    (equivariant RB E).translateMap g (complexify RB E.hilbert T) =
      complexify RB E.hilbert (E.translateMap g T) := by
  have h : E.translateMap g T = actCLM E g * T * actCLM E g⁻¹ :=
    ContinuousLinearMap.ext fun x => rfl
  have he : (equivariant RB E).translateMap g (complexify RB E.hilbert T) =
      actC RB E g * complexify RB E.hilbert T * actC RB E g⁻¹ :=
    ContinuousLinearMap.ext fun v => rfl
  rw [he, h, complexify_mul, complexify_mul]
  rfl

omit [StarModule ℝ B] in
theorem continuous_orbit [TopologicalSpace G] [E.StronglyContinuous]
    (v : (module RB E.hilbert).V) : Continuous fun g : G => actC RB E g v := by
  refine External.continuous_of_dense_isometric (fun g v => actC RB E g v)
    (fun g => AddMonoidHomClass.isometry_of_norm (actC RB E g) (norm_actC RB E g))
    (denseRange_embed RB E.hilbert) ?_ v
  rintro _ ⟨z, rfl⟩
  simp only [actC, complexify_embed_eq, actCLM_apply]
  exact ((continuous_realEmbed RB E.hilbert).comp
      (EquivariantHilbertModule.StronglyContinuous.continuous_orbit _)).add
    (((continuous_realEmbed RB E.hilbert).comp
      (EquivariantHilbertModule.StronglyContinuous.continuous_orbit _)).const_smul I)

instance [TopologicalSpace G] [E.StronglyContinuous] : (equivariant RB E).StronglyContinuous :=
  ⟨continuous_orbit RB E⟩

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [StarModule ℝ A]
  {A' : Type*} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] (RA : RealForm A A')
  {α : IsometricAction ℝ G A} [α.PreservesStar] (c : KasparovCycle.{w} α β)

omit [β.PreservesStar] [CStarRing A] [StarModule ℝ A] [α.PreservesStar] in
theorem liftData_rep :
    RealForm.LiftData (fun a : A => complexify RB c.E.hilbert (c.representation a)) where
  map_add a b := by rw [map_add, complexify_add]
  map_smul r a := by rw [map_smul, complexify_smul]
  map_mul a b := by rw [map_mul, complexify_mul]

def repC : A' →ₙₐ[ℂ] ((module RB c.E.hilbert).V →L[ℂ] (module RB c.E.hilbert).V) :=
  RA.lift (liftData_rep RB c)

omit [β.PreservesStar] [CStarRing A] [StarModule ℝ A] [α.PreservesStar] in
omit [PartialOrder A'] [StarOrderedRing A'] in
theorem repC_apply (x : A') :
    repC RB RA c x = complexify RB c.E.hilbert (c.representation (RA.re x)) +
      I • complexify RB c.E.hilbert (c.representation (RA.im x)) := rfl

omit [PartialOrder A'] [StarOrderedRing A'] [β.PreservesStar] [CStarRing A] [StarModule ℝ A] [α.PreservesStar] in
theorem repC_isAdjoint (x : A') :
    (module RB c.E.hilbert).IsAdjoint (repC RB RA c x) (repC RB RA c (star x)) := by
  have hI : (-I : ℂ) = star I := by rw [Complex.star_def, Complex.conj_I]
  rw [repC_apply, repC_apply, RA.re_star, RA.im_star, map_neg, complexify_neg, smul_neg,
    ← neg_smul, hI]
  exact (complexify_isAdjoint RB c.E.hilbert (c.representation_star _)).add
    (isAdjoint_smul RB c.E.hilbert (complexify_isAdjoint RB c.E.hilbert (c.representation_star _)) I)

def repAdj : A' →⋆ₙₐ[ℂ] (module RB c.E.hilbert).adjointable where
  toFun x := ⟨repC RB RA c x, repC RB RA c (star x), repC_isAdjoint RB RA c x⟩
  map_smul' r x := Subtype.ext (map_smul (repC RB RA c) r x)
  map_zero' := Subtype.ext (map_zero (repC RB RA c))
  map_add' x y := Subtype.ext (map_add (repC RB RA c) x y)
  map_mul' x y := Subtype.ext (map_mul (repC RB RA c) x y)
  map_star' x := Subtype.ext (((module RB c.E.hilbert).isAdjoint_star _).unique
    (repC_isAdjoint RB RA c x)).symm

omit [PartialOrder A'] [StarOrderedRing A'] [β.PreservesStar] [CStarRing A] [StarModule ℝ A] [α.PreservesStar] in
theorem norm_repC_le (x : A') : ‖repC RB RA c x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (repAdj RB RA c) x

omit [PartialOrder A'] [StarOrderedRing A'] [β.PreservesStar] [CStarRing A] [StarModule ℝ A] [α.PreservesStar] in
theorem complexify_mul_repC (T : c.E.hilbert.V →L[ℝ] c.E.hilbert.V) (x : A') :
    complexify RB c.E.hilbert T * repC RB RA c x =
      complexify RB c.E.hilbert (T * c.representation (RA.re x)) +
        I • complexify RB c.E.hilbert (T * c.representation (RA.im x)) := by
  rw [repC_apply, mul_add, mul_smul_comm, complexify_mul, complexify_mul]

omit [PartialOrder A'] [StarOrderedRing A'] [β.PreservesStar] [CStarRing A] [StarModule ℝ A] [α.PreservesStar] in
theorem repC_mul_complexify (T : c.E.hilbert.V →L[ℝ] c.E.hilbert.V) (x : A') :
    repC RB RA c x * complexify RB c.E.hilbert T =
      complexify RB c.E.hilbert (c.representation (RA.re x) * T) +
        I • complexify RB c.E.hilbert (c.representation (RA.im x) * T) := by
  rw [repC_apply, add_mul, smul_mul_assoc, complexify_mul, complexify_mul]

omit [β.PreservesStar] [CStarRing A] [StarModule ℝ A] [PartialOrder A'] [StarOrderedRing A'] [α.PreservesStar] in
theorem mem_compact_of {S : (module RB c.E.hilbert).V →L[ℂ] (module RB c.E.hilbert).V}
    {f : A → c.E.hilbert.V →L[ℝ] c.E.hilbert.V} (hf : ∀ a, f a ∈ c.E.hilbert.compactOperators)
    (x : A') (h : S = complexify RB c.E.hilbert (f (RA.re x)) +
      I • complexify RB c.E.hilbert (f (RA.im x))) :
    S ∈ (module RB c.E.hilbert).compactOperators := by
  rw [h]
  exact Submodule.add_mem _ (complexify_mem_compact RB c.E.hilbert (hf _))
    (Submodule.smul_mem _ _ (complexify_mem_compact RB c.E.hilbert (hf _)))

def cycle : KasparovCycle.{w} (complexifyAction RA α) (complexifyAction RB β) where
  E := equivariant RB c.E
  countablyGenerated := countablyGenerated RB c.E.hilbert c.countablyGenerated
  grading := complexifyAdj RB c.E.hilbert c.grading
  grading_star := by rw [complexify_star, c.grading_star]
  grading_square := by rw [← complexifyAdj_mul, c.grading_square, complexifyAdj_one]
  grading_equivariant g := Subtype.ext (by
    rw [EquivariantHilbertModule.translate_val, complexifyAdj_val, translateMap_complexify,
      ← EquivariantHilbertModule.translate_val, c.grading_equivariant])
  representation := repC RB RA c
  representation_star := repC_isAdjoint RB RA c
  representation_bound := norm_repC_le RB RA c
  representation_even x := by
    rw [complexifyAdj_val, complexify_mul_repC, repC_mul_complexify]
    simp only [c.representation_even]
  representation_equivariant g x := by
    rw [repC_apply, repC_apply, map_add, map_smul, translateMap_complexify,
      translateMap_complexify, c.representation_equivariant, c.representation_equivariant,
      complexifyAction_apply, re_actHom, im_actHom]
  operator := complexifyAdj RB c.E.hilbert c.operator
  operator_odd := by
    rw [← complexifyAdj_mul, ← complexifyAdj_mul, ← complexifyAdj_neg, c.operator_odd]
  compact_commutator x := mem_compact_of RB RA c
    (f := fun a => c.operator.val * c.representation a - c.representation a * c.operator.val)
    c.compact_commutator x (by
      rw [complexifyAdj_val, complexify_mul_repC, repC_mul_complexify, complexify_sub,
        complexify_sub, smul_sub]
      abel)
  compact_square x := mem_compact_of RB RA c
    (f := fun a => (c.operator.val * c.operator.val - 1) * c.representation a)
    c.compact_square x (by
      rw [complexifyAdj_val, ← complexify_mul, ← complexify_one RB c.E.hilbert, ← complexify_sub,
        complexify_mul_repC])
  compact_adjoint x := mem_compact_of RB RA c
    (f := fun a => (c.operator.val - (star c.operator).val) * c.representation a)
    c.compact_adjoint x (by
      rw [complexify_star, complexifyAdj_val, complexifyAdj_val, ← complexify_sub,
        complexify_mul_repC])
  compact_equivariance g x := mem_compact_of RB RA c
    (f := fun a => (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a)
    (c.compact_equivariance g) x (by
      rw [complexifyAdj_val]
      change ((equivariant RB c.E).translateMap g (complexify RB c.E.hilbert c.operator.val) -
        complexify RB c.E.hilbert c.operator.val) * repC RB RA c x = _
      rw [translateMap_complexify, ← complexify_sub, complexify_mul_repC])

section Continuous

variable [TopologicalSpace G]

def continuousCycle (d : ContinuousKasparovCycle.{_, _, _, _, w} α β) :
    ContinuousKasparovCycle.{_, _, _, _, w} (complexifyAction RA α) (complexifyAction RB β) where
  toKasparovCycle := cycle RB RA d.toKasparovCycle
  continuous_domain := by
    let := d.continuous_domain
    exact ComplexAction.stronglyContinuous RA α
  continuous_codomain := by
    let := d.continuous_codomain
    exact ComplexAction.stronglyContinuous RB β
  continuous_module := by
    let := d.continuous_module
    exact ⟨continuous_orbit RB d.E⟩
  continuous_equivariance_defect z := by
    change Continuous fun g : G => ((equivariant RB d.E).translateMap g
      (complexify RB d.E.hilbert d.operator.val)-complexify RB d.E.hilbert d.operator.val)*
      repC RB RA d.toKasparovCycle z
    have h₁ := (continuous_complexify RB d.E.hilbert).comp (d.continuous_equivariance_defect (RA.re z))
    have h₂ := (continuous_complexify RB d.E.hilbert).comp (d.continuous_equivariance_defect (RA.im z))
    refine (h₁.add (h₂.const_smul I)).congr fun g => ?_
    let T := d.E.translateMap g d.operator.val-d.operator.val
    have he : (equivariant RB d.E).translateMap g (complexify RB d.E.hilbert d.operator.val)-
        complexify RB d.E.hilbert d.operator.val=complexify RB d.E.hilbert T := by
      exact (congrArg (fun x => x-complexify RB d.E.hilbert d.operator.val)
        (translateMap_complexify RB d.E g d.operator.val)).trans (complexify_sub RB d.E.hilbert _ _).symm
    exact (complexify_mul_repC RB RA d.toKasparovCycle T z).symm.trans
      (congrArg (fun x => x*repC RB RA d.toKasparovCycle z) he.symm)

omit [CStarRing A] [StarModule ℝ A] [PartialOrder A'] [StarOrderedRing A'] in
theorem continuousCycle_sa (d : ContinuousKasparovCycle.{_, _, _, _, w} α β)
    (h : star d.operator=d.operator) : star (continuousCycle RB RA d).operator=(continuousCycle RB RA d).operator := by
  change star (complexifyAdj RB d.E.hilbert d.operator)=complexifyAdj RB d.E.hilbert d.operator
  rw [complexify_star,h]

end Continuous

end ComplexCycle

end Bost.KK.Existence
