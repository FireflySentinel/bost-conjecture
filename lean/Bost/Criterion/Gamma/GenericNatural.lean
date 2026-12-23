module

public import Bost.Criterion.Gamma.TensorInduction
public import Bost.Analytic.HilbertModuleComplete

@[expose] public noncomputable section

open TopologicalSpace ContinuousLinearMap

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement KK KK.External OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G]

def tensorSndHom (A : Obj.{u} ℂ G) {Q Q' : Obj.{u} ℂ G} (r : EquivHom Q Q') :
    EquivHom (A.tensor Q) (A.tensor Q') :=
  ⟨tensorMap (NonUnitalStarAlgHom.id ℂ A.alg.carrier) r.toHom,
    tensorMap_equivariant A.alg.action Q.alg.action A.alg.action Q'.alg.action
      (NonUnitalStarAlgHom.id ℂ A.alg.carrier) r.toHom (fun _ _ => rfl) r.equivariant⟩

variable (X Q Q' : Obj.{max u v} ℂ G) (r : EquivHom Q Q')
  (D D' : Obj.{max u v} ℂ G)
  (M : HilbertModule.{0,max u v,max u v} ℂ D.alg.carrier)
  (M' : HilbertModule.{0,max u v,max u v} ℂ D'.alg.carrier)
  (T₀ : M.V →L[ℂ] M'.V)
  (ρ : X.alg.carrier →⋆ₙₐ[ℂ] M.adjointable) (π : Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
  (ρ' : X.alg.carrier →⋆ₙₐ[ℂ] M'.adjointable) (π' : Q'.alg.carrier →⋆ₙₐ[ℂ] M'.adjointable)
  (φ : (X.tensor Q).alg.carrier →⋆ₙₐ[ℂ] M.adjointable)
  (φ' : (X.tensor Q').alg.carrier →⋆ₙₐ[ℂ] M'.adjointable)
  (hφ : ∀ a q, φ (External.shrinkUp (minimalElementary a q)) = ρ a * π q)
  (hφ' : ∀ a q, φ' (External.shrinkUp (minimalElementary a q)) = ρ' a * π' q)
  (hρ : ∀ a x b, (ρ' a).val (M'.right b (T₀ x)) = M'.right b (T₀ ((ρ a).val x)))
  (hπ : ∀ q x b, (π' (r.toHom q)).val (M'.right b (T₀ x)) = M'.right b (T₀ ((π q).val x)))

def imageSpan : Submodule ℂ M'.V :=
  (Submodule.span ℂ (Set.range fun p : M.V × D'.alg.carrier =>
    M'.right p.2 (T₀ p.1))).topologicalClosure

include hφ' in
theorem lift_tensorSnd_elementary (a : X.alg.carrier) (q : Q.alg.carrier) :
    φ' ((tensorSndHom X r).toHom (External.shrinkUp (minimalElementary a q))) =
      ρ' a * π' (r.toHom q) := by
  change φ' (tensorMap (NonUnitalStarAlgHom.id ℂ X.alg.carrier) r.toHom
    (External.shrinkUp (minimalElementary a q))) = _
  rw [External.tensorMap_elem]
  exact hφ' a (r.toHom q)

include hφ hφ' hρ hπ in
theorem lift_push (z : (X.tensor Q).alg.carrier) (x : M.V) (b : D'.alg.carrier) :
    (φ' ((tensorSndHom X r).toHom z)).val (M'.right b (T₀ x)) =
      M'.right b (T₀ ((φ z).val x)) := by
  let L : External.Tensor X.alg.carrier Q.alg.carrier →⋆ₙₐ[ℂ] M.adjointable := φ
  let L' : External.Tensor X.alg.carrier Q.alg.carrier →⋆ₙₐ[ℂ] M'.adjointable :=
    φ'.comp (tensorSndHom X r).toHom
  have hL : Continuous L := AddMonoidHomClass.continuous_of_bound L 1 fun y => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le L y
  have hL' : Continuous L' := AddMonoidHomClass.continuous_of_bound L' 1 fun y => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le L' y
  change (L' z).val (M'.right b (T₀ x)) = M'.right b (T₀ ((L z).val x))
  refine tensor_closed_induction (A := X.alg.carrier) (B := Q.alg.carrier)
    (p := fun z => (L' z).val (M'.right b (T₀ x)) = M'.right b (T₀ ((L z).val x)))
    (isClosed_eq
      ((ContinuousLinearMap.apply ℂ M'.V (M'.right b (T₀ x))).continuous.comp
        (continuous_subtype_val.comp hL'))
      ((M'.right b).continuous.comp (T₀.continuous.comp
        ((ContinuousLinearMap.apply ℂ M.V x).continuous.comp (continuous_subtype_val.comp hL)))))
    ?_ ?_ ?_ (fun a q => ?_) z
  · rw [map_zero, map_zero]
    change (0 : M'.V) = M'.right b (T₀ 0)
    rw [map_zero, map_zero]
  · intro y z hy hz
    rw [map_add, map_add]
    change (L' y).val _ + (L' z).val _ = M'.right b (T₀ ((L y).val x + (L z).val x))
    rw [hy, hz, map_add, map_add]
  · intro c y hy
    rw [map_smul, map_smul]
    change c • (L' y).val _ = M'.right b (T₀ (c • (L y).val x))
    rw [hy, map_smul, map_smul]
  · rw [show L' (External.shrinkUp (minimalElementary a q)) = ρ' a * π' (r.toHom q) from
        lift_tensorSnd_elementary X Q Q' r D' M' ρ' π' φ' hφ' a q,
      show L (External.shrinkUp (minimalElementary a q)) = ρ a * π q from hφ a q]
    change (ρ' a).val ((π' (r.toHom q)).val (M'.right b (T₀ x))) =
      M'.right b (T₀ ((ρ a).val ((π q).val x)))
    rw [hπ, hρ]

include hφ' hρ in
theorem lift_mem (hrange : ∀ q y, (π' (r.toHom q)).val y ∈ imageSpan D D' M M' T₀)
    (z : (X.tensor Q).alg.carrier) (y : M'.V) :
    (φ' ((tensorSndHom X r).toHom z)).val y ∈ imageSpan D D' M M' T₀ := by
  let L' : External.Tensor X.alg.carrier Q.alg.carrier →⋆ₙₐ[ℂ] M'.adjointable :=
    φ'.comp (tensorSndHom X r).toHom
  have hL' : Continuous L' := AddMonoidHomClass.continuous_of_bound L' 1 fun w => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le L' w
  have hcl : IsClosed (imageSpan D D' M M' T₀ : Set M'.V) :=
    Submodule.isClosed_topologicalClosure _
  have hmul (a : X.alg.carrier) (w : M'.V) (hw : w ∈ imageSpan D D' M M' T₀) :
      (ρ' a).val w ∈ imageSpan D D' M M' T₀ := by
    have hs : Submodule.span ℂ (Set.range fun p : M.V × D'.alg.carrier => M'.right p.2 (T₀ p.1)) ≤
        (imageSpan D D' M M' T₀).comap ((ρ' a).val : M'.V →ₗ[ℂ] M'.V) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x, b⟩, rfl⟩
      change (ρ' a).val (M'.right b (T₀ x)) ∈ imageSpan D D' M M' T₀
      rw [hρ]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨((ρ a).val x, b), rfl⟩)
    exact closure_minimal hs (hcl.preimage (ρ' a).val.continuous) hw
  change (L' z).val y ∈ imageSpan D D' M M' T₀
  refine tensor_closed_induction (A := X.alg.carrier) (B := Q.alg.carrier)
    (p := fun z => (L' z).val y ∈ imageSpan D D' M M' T₀)
    (hcl.preimage ((ContinuousLinearMap.apply ℂ M'.V y).continuous.comp
      (continuous_subtype_val.comp hL'))) ?_ ?_ ?_ (fun a q => ?_) z
  · rw [map_zero]
    exact zero_mem _
  · intro w w' hw hw'
    rw [map_add]
    exact add_mem hw hw'
  · intro c w hw
    rw [map_smul]
    exact Submodule.smul_mem _ c hw
  · rw [show L' (External.shrinkUp (minimalElementary a q)) = ρ' a * π' (r.toHom q) from
      lift_tensorSnd_elementary X Q Q' r D' M' ρ' π' φ' hφ' a q]
    exact hmul a _ (hrange q y)

end Bost.Criterion.Gamma.Regular
