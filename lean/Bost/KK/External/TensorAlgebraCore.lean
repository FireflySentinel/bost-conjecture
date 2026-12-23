module

public import Bost.KK.External.TensorMap
public import Bost.KK.External.CStarShrink
public import Bost.KK.External.TensorContinuity
public import Bost.LocallyCompact.HaarAssociativity
public import Bost.Analytic.CrossedInvolution

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Topology OAI.WeakPureInfiniteness

namespace Bost.KK.External

universe u v

variable {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]


section Action

variable {G : Type v} [Group G] [TopologicalSpace G]
  (α : IsometricAction ℂ G A) (δ : IsometricAction ℂ G D) [α.PreservesStar] [δ.PreservesStar]

def actionHom {B : Type*} [NonUnitalCStarAlgebra B] (β : IsometricAction ℂ G B)
    [β.PreservesStar] (g : G) : B →⋆ₙₐ[ℂ] B where
  toFun := β g
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := map_mul _
  map_smul' := β.map_smul g
  map_star' := IsometricAction.PreservesStar.map_star g

def minimalActionHom (g : G) : MinimalTensor A D →⋆ₙₐ[ℂ] MinimalTensor A D :=
  minimalMapBoth (actionHom α g) (actionHom δ g)

omit [TopologicalSpace G] in
theorem minimalActionHom_one (z : MinimalTensor A D) : minimalActionHom α δ 1 z = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext π
  change (minimalMapBoth (actionHom α 1) (actionHom δ 1) z).val π = z.val π
  rw [minimalMapBoth_component]
  obtain ⟨L,R,p,q⟩ := π
  have hp : p.comp (actionHom α 1) = p := NonUnitalStarAlgHom.ext fun a => by
    change p (α 1 a) = p a
    rw [α.one_apply]
  have hq : q.comp (actionHom δ 1) = q := NonUnitalStarAlgHom.ext fun d => by
    change q (δ 1 d) = q d
    rw [δ.one_apply]
  change z.val ⟨L,R,p.comp (actionHom α 1),q.comp (actionHom δ 1)⟩ = z.val ⟨L,R,p,q⟩
  rw [hp,hq]

omit [TopologicalSpace G] in
theorem minimalActionHom_mul (g h : G) (z : MinimalTensor A D) :
    minimalActionHom α δ (g * h) z = minimalActionHom α δ g (minimalActionHom α δ h z) := by
  apply Subtype.ext
  apply Subtype.ext
  funext π
  change (minimalMapBoth (actionHom α (g * h)) (actionHom δ (g * h)) z).val π =
    (minimalMapBoth (actionHom α g) (actionHom δ g)
      (minimalMapBoth (actionHom α h) (actionHom δ h) z)).val π
  rw [minimalMapBoth_component, minimalMapBoth_component, minimalMapBoth_component]
  obtain ⟨L,R,p,q⟩ := π
  have hp : p.comp (actionHom α (g * h)) = (p.comp (actionHom α g)).comp (actionHom α h) :=
    NonUnitalStarAlgHom.ext fun a => by
      change p (α (g*h) a) = p (α g (α h a))
      rw [α.mul_apply]
  have hq : q.comp (actionHom δ (g * h)) = (q.comp (actionHom δ g)).comp (actionHom δ h) :=
    NonUnitalStarAlgHom.ext fun d => by
      change q (δ (g*h) d) = q (δ g (δ h d))
      rw [δ.mul_apply]
  change z.val ⟨L,R,p.comp (actionHom α (g*h)),q.comp (actionHom δ (g*h))⟩ =
    z.val ⟨L,R,(p.comp (actionHom α g)).comp (actionHom α h),
      (q.comp (actionHom δ g)).comp (actionHom δ h)⟩
  rw [hp,hq]

def minimalActionEquiv (g : G) : MinimalTensor A D ≃+* MinimalTensor A D where
  toFun := minimalActionHom α δ g
  invFun := minimalActionHom α δ g⁻¹
  left_inv z := by rw [← minimalActionHom_mul, inv_mul_cancel, minimalActionHom_one]
  right_inv z := by rw [← minimalActionHom_mul, mul_inv_cancel, minimalActionHom_one]
  map_mul' := map_mul _
  map_add' := map_add _

def minimalAction : IsometricAction ℂ G (MinimalTensor A D) where
  toMonoidHom :=
    { toFun := minimalActionEquiv α δ
      map_one' := RingEquiv.ext (minimalActionHom_one α δ)
      map_mul' g h := RingEquiv.ext (minimalActionHom_mul α δ g h) }
  norm_toMonoidHom g z := by
    apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le (minimalActionHom α δ g) z)
    have h := NonUnitalStarAlgHom.norm_apply_le (minimalActionHom α δ g⁻¹)
      (minimalActionHom α δ g z)
    rw [← minimalActionHom_mul, inv_mul_cancel, minimalActionHom_one] at h
    exact h
  smul_toMonoidHom g := map_smul (minimalActionHom α δ g)

instance : (minimalAction α δ).PreservesStar := ⟨fun g => map_star (minimalActionHom α δ g)⟩

omit [TopologicalSpace G] in
@[simp] theorem minimalAction_elementary (g : G) (a : A) (d : D) :
    minimalAction α δ g (minimalElementary a d) = minimalElementary (α g a) (δ g d) := rfl

theorem dense_minimalElementary :
    Dense (Submodule.span ℂ (Set.range fun p : A × D => minimalElementary p.1 p.2) : Set (MinimalTensor A D)) := by
  let f : MinimalTensor A D →ₗ[ℂ] SpatialAmbient A D := (minimalTensorSubalgebra A D).toSubmodule.subtype
  have hf : (f : MinimalTensor A D → SpatialAmbient A D) = Subtype.val := rfl
  rw [dense_iff_closure_eq, ← Set.preimage_univ (f := f)]
  apply Set.eq_univ_of_forall
  intro z
  rw [IsInducing.closure_eq_preimage_closure_image IsInducing.subtypeVal]
  change z.val ∈ closure (f '' (Submodule.span ℂ (Set.range fun p : A × D => minimalElementary p.1 p.2) : Set (MinimalTensor A D)))
  rw [← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
  change z.val ∈ closure (Submodule.span ℂ (elementarySet A D) : Set (SpatialAmbient A D))
  rw [← adjoin_elementary_eq_span]
  exact z.property

theorem continuous_minimalAction_elem [α.StronglyContinuous] [δ.StronglyContinuous] (a : A) (d : D) :
    Continuous fun g : G => minimalAction α δ g (minimalElementary a d) := by
  have ha : Continuous fun g : G => α g a := IsometricAction.StronglyContinuous.continuous_orbit a
  have hd : Continuous fun g : G => δ g d := IsometricAction.StronglyContinuous.continuous_orbit d
  have h := (spatialBilinear A D).continuous₂.comp (ha.prodMk hd)
  have hm : ∀ g : G, spatialBilinear A D (α g a) (δ g d) ∈ minimalTensorSubalgebra A D :=
    fun g => spatialElementary_mem _ _
  have hh := h.subtype_mk hm
  simp only [minimalAction_elementary]
  exact hh

theorem continuous_minimalAction [α.StronglyContinuous] [δ.StronglyContinuous] :
    (minimalAction α δ).StronglyContinuous := by
  refine ⟨fun x => ?_⟩
  have hi : ∀ g : G, Isometry ((minimalAction α δ).toContinuousLinearMap g) :=
    fun g => (minimalAction α δ).isometry g
  have hs : Dense (Submodule.span ℂ (Set.range fun p : A × D => minimalElementary p.1 p.2) :
        Set (MinimalTensor A D)) := dense_minimalElementary
  have hc : ∀ y ∈ Set.range (fun p : A × D => minimalElementary p.1 p.2),
      Continuous fun g : G => (minimalAction α δ).toContinuousLinearMap g y := by
    rintro _ ⟨⟨a,d⟩,rfl⟩
    exact continuous_minimalAction_elem α δ a d
  have hh := @continuous_of_dense_linear_span G (MinimalTensor A D) _ _ _
    (fun g => (minimalAction α δ).toContinuousLinearMap g) hi _ hs hc x
  exact hh

variable [SeparableSpace A] [SeparableSpace D]

abbrev Tensor (A D : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    [SeparableSpace A] [SeparableSpace D] := SmallCStar.{u} (MinimalTensor A D)

def tensorAction (α : IsometricAction ℂ G A) (δ : IsometricAction ℂ G D)
    [α.PreservesStar] [δ.PreservesStar] : IsometricAction ℂ G (Tensor A D) where
  toMonoidHom :=
    { toFun := fun g => (shrinkRingEquiv.trans (minimalActionEquiv α δ g)).trans shrinkRingEquiv.symm
      map_one' := RingEquiv.ext fun x => by
        change shrinkEquiv.symm (minimalActionHom α δ 1 (shrinkEquiv x)) = x
        rw [minimalActionHom_one, Equiv.symm_apply_apply]
      map_mul' g h := RingEquiv.ext fun x => by
        change shrinkEquiv.symm (minimalActionHom α δ (g * h) (shrinkEquiv x)) =
          shrinkEquiv.symm (minimalActionHom α δ g (shrinkEquiv (shrinkEquiv.symm
            (minimalActionHom α δ h (shrinkEquiv x)))))
        rw [Equiv.apply_symm_apply, minimalActionHom_mul] }
  norm_toMonoidHom g x := by
    change ‖shrinkEquiv (shrinkEquiv.symm (minimalAction α δ g (shrinkEquiv x)))‖ = ‖shrinkEquiv x‖
    rw [Equiv.apply_symm_apply, IsometricAction.norm_apply]
  smul_toMonoidHom g r x := shrinkEquiv.injective (by
    change shrinkEquiv (shrinkEquiv.symm (minimalAction α δ g (shrinkEquiv (r • x)))) =
      shrinkEquiv (r • shrinkEquiv.symm (minimalAction α δ g (shrinkEquiv x)))
    rw [Equiv.apply_symm_apply, shrink_map_smul, shrink_map_smul, Equiv.apply_symm_apply,
      IsometricAction.map_smul])

instance : (tensorAction α δ).PreservesStar := ⟨fun g x => shrinkEquiv.injective (by
  change shrinkEquiv (shrinkEquiv.symm (minimalAction α δ g (shrinkEquiv (star x)))) =
    shrinkEquiv (star (shrinkEquiv.symm (minimalAction α δ g (shrinkEquiv x))))
  rw [Equiv.apply_symm_apply, shrink_map_star, shrink_map_star, Equiv.apply_symm_apply,
    IsometricAction.PreservesStar.map_star])⟩

instance [α.StronglyContinuous] [δ.StronglyContinuous] : (tensorAction α δ).StronglyContinuous :=
  ⟨fun x => (shrinkIsometry.symm.continuous.comp ((continuous_minimalAction α δ).continuous_orbit
    (shrinkEquiv x)))⟩

end Action

section AlgebraMap

variable {A' D' : Type u} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra D']
  [SeparableSpace A] [SeparableSpace D] [SeparableSpace A'] [SeparableSpace D']

def tensorMap (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') : Tensor A D →⋆ₙₐ[ℂ] Tensor A' D' :=
  shrinkUp.comp ((minimalMapBoth f h).comp shrinkDown)

@[simp] theorem tensorMap_elem (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') (a : A) (d : D) :
    tensorMap f h (shrinkUp (minimalElementary a d)) = shrinkUp (minimalElementary (f a) (h d)) := by
  change shrinkEquiv.symm (minimalMapBoth f h (shrinkEquiv (shrinkEquiv.symm (minimalElementary a d)))) = _
  rw [Equiv.apply_symm_apply, minimalMapBoth_elementary]
  rfl

omit [SeparableSpace A] [SeparableSpace D] in
theorem minimalMap_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {f h : MinimalTensor A D →⋆ₙₐ[ℂ] B}
    (H : ∀ a d, f (minimalElementary a d) = h (minimalElementary a d)) : f = h := by
  apply NonUnitalStarAlgHom.ext
  intro z
  have hc := isClosed_eq (nonUnitalStarHom_continuous f) (nonUnitalStarHom_continuous h)
  have hs : (Submodule.span ℂ (Set.range fun p : A × D => minimalElementary p.1 p.2) : Set (MinimalTensor A D))
      ⊆ {x | f x = h x} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨⟨a,d⟩,rfl⟩ := hx; exact H a d
    | zero => change f 0 = h 0; rw [map_zero,map_zero]
    | add x y _ _ hx hy => change f (x+y) = h (x+y); rw [map_add,map_add,hx,hy]
    | smul r x _ hx => change f (r • x) = h (r • x); rw [map_smul,map_smul,hx]
  exact closure_minimal hs hc (dense_minimalElementary z)

omit [SeparableSpace A] [SeparableSpace D] in
theorem minimalMapBoth_id : minimalMapBoth (NonUnitalStarAlgHom.id ℂ A) (NonUnitalStarAlgHom.id ℂ D) =
    NonUnitalStarAlgHom.id ℂ (MinimalTensor A D) :=
  minimalMap_ext fun a d => minimalMapBoth_elementary _ _ a d

omit [SeparableSpace A] [SeparableSpace D] [SeparableSpace A'] [SeparableSpace D'] in
theorem minimalMapBoth_comp {A'' D'' : Type u} [NonUnitalCStarAlgebra A''] [NonUnitalCStarAlgebra D'']
    (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') (g : A' →⋆ₙₐ[ℂ] A'') (k : D' →⋆ₙₐ[ℂ] D'') :
    minimalMapBoth (g.comp f) (k.comp h) = (minimalMapBoth g k).comp (minimalMapBoth f h) := by
  apply minimalMap_ext
  intro a d
  simp only [minimalMapBoth_elementary, NonUnitalStarAlgHom.comp_apply]

theorem tensorMap_id : tensorMap (NonUnitalStarAlgHom.id ℂ A) (NonUnitalStarAlgHom.id ℂ D) =
    NonUnitalStarAlgHom.id ℂ (Tensor A D) := by
  apply NonUnitalStarAlgHom.ext
  intro x
  change shrinkEquiv.symm (minimalMapBoth (NonUnitalStarAlgHom.id ℂ A)
    (NonUnitalStarAlgHom.id ℂ D) (shrinkEquiv x)) = x
  rw [minimalMapBoth_id]
  exact Equiv.symm_apply_apply _ _

theorem tensorMap_comp {A'' D'' : Type u} [NonUnitalCStarAlgebra A''] [NonUnitalCStarAlgebra D'']
    [SeparableSpace A''] [SeparableSpace D'']
    (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D') (g : A' →⋆ₙₐ[ℂ] A'') (k : D' →⋆ₙₐ[ℂ] D'') :
    tensorMap (g.comp f) (k.comp h) = (tensorMap g k).comp (tensorMap f h) := by
  apply NonUnitalStarAlgHom.ext
  intro x
  change shrinkEquiv.symm (minimalMapBoth (g.comp f) (k.comp h) (shrinkEquiv x)) =
    shrinkEquiv.symm (minimalMapBoth g k (shrinkEquiv (shrinkEquiv.symm (minimalMapBoth f h (shrinkEquiv x)))))
  rw [Equiv.apply_symm_apply, minimalMapBoth_comp]
  rfl

theorem tensorMap_equivariant {G : Type v} [Group G] [TopologicalSpace G]
    (α : IsometricAction ℂ G A) (δ : IsometricAction ℂ G D)
    (α' : IsometricAction ℂ G A') (δ' : IsometricAction ℂ G D')
    [α.PreservesStar] [δ.PreservesStar] [α'.PreservesStar] [δ'.PreservesStar]
    (f : A →⋆ₙₐ[ℂ] A') (h : D →⋆ₙₐ[ℂ] D')
    (hf : ∀ g a, f (α g a) = α' g (f a)) (hh : ∀ g d, h (δ g d) = δ' g (h d))
    (g : G) (x : Tensor A D) :
    tensorMap f h (tensorAction α δ g x) = tensorAction α' δ' g (tensorMap f h x) := by
  apply shrinkEquiv.injective
  change shrinkEquiv (shrinkEquiv.symm (minimalMapBoth f h (shrinkEquiv
    (shrinkEquiv.symm (minimalAction α δ g (shrinkEquiv x)))))) =
    shrinkEquiv (shrinkEquiv.symm (minimalAction α' δ' g (shrinkEquiv
      (shrinkEquiv.symm (minimalMapBoth f h (shrinkEquiv x))))))
  simp only [Equiv.apply_symm_apply]
  change minimalMapBoth f h (minimalMapBoth (actionHom α g) (actionHom δ g) (shrinkEquiv x)) =
    minimalMapBoth (actionHom α' g) (actionHom δ' g) (minimalMapBoth f h (shrinkEquiv x))
  have he₁ : f.comp (actionHom α g) = (actionHom α' g).comp f := NonUnitalStarAlgHom.ext (hf g)
  have he₂ : h.comp (actionHom δ g) = (actionHom δ' g).comp h := NonUnitalStarAlgHom.ext (hh g)
  have heq := congrArg₂ (fun p q => minimalMapBoth p q (shrinkEquiv x)) he₁ he₂
  rw [minimalMapBoth_comp, minimalMapBoth_comp] at heq
  exact heq

end AlgebraMap

end Bost.KK.External
