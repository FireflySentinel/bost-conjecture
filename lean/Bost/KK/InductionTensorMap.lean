module

public import Bost.KK.InductionTensorFaithful
public import Bost.KK.InductionTensorEvaluation
public import Definitions.CrossedProduct.Subgroup

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac
open OAI.WeakPureInfiniteness Set Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace Bost.KK.External

set_option Elab.async false

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G)
  {P Q : Type (max u v)} [NonUnitalCStarAlgebra P] [NonUnitalCStarAlgebra Q]
  (α : IsometricAction ℂ G P) (β : IsometricAction ℂ K Q)
  [α.PreservesStar] [β.PreservesStar] [α.StronglyContinuous]

local instance inducedTensorRestrictPreservesStar : (α.restrict K.subtype).PreservesStar :=
  ⟨fun k a => IsometricAction.PreservesStar.map_star (α := α) (k : G) a⟩

attribute [local instance] inducedTensorEvaluationCStar
attribute [local irreducible] spatialAmbientCStar

local notation "D" => Induced (C := Q) K β

local notation "S" => MinimalTensor P D
local notation "M" => MinimalTensor P Q

variable {R : Type w} [NonUnitalCStarAlgebra R] (j : MinimalTensor P Q →⋆ₙₐ[ℂ] R)

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem inducedTensorEval_add (g : G) (x y : S) :
    inducedTensorEval K α β j g (x + y) = inducedTensorEval K α β j g x + inducedTensorEval K α β j g y :=
  (congrArg j (map_add (inducedTensorFiber K α β g) x y)).trans (map_add j _ _)

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem inducedTensorEval_smul (g : G) (r : ℂ) (x : S) :
    inducedTensorEval K α β j g (r • x) = r • inducedTensorEval K α β j g x :=
  (congrArg j (map_smul (inducedTensorFiber K α β g) r x)).trans (map_smul j _ _)

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem inducedTensorEval_zero (g : G) : inducedTensorEval K α β j g 0 = 0 :=
  (congrArg j (map_zero (inducedTensorFiber K α β g))).trans (map_zero j)

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem inducedTensorEval_mul (g : G) (x y : S) :
    inducedTensorEval K α β j g (x * y) = inducedTensorEval K α β j g x * inducedTensorEval K α β j g y :=
  (congrArg j (map_mul (inducedTensorFiber K α β g) x y)).trans (map_mul j _ _)

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem inducedTensorEval_star (g : G) (x : S) :
    inducedTensorEval K α β j g (star x) = star (inducedTensorEval K α β j g x) :=
  (congrArg j (map_star (inducedTensorFiber K α β g) x)).trans (map_star j _)

omit [α.PreservesStar] in
theorem continuous_minimalElementary_induced (a : P) (f : D) :
    Continuous fun g : G => minimalElementary (α g⁻¹ a) (f.val g) := by
  have hα := (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).comp continuous_inv
  have h := (spatialBilinear P Q).continuous₂.comp (hα.prodMk f.val.continuous)
  exact h.subtype_mk (fun g => spatialElementary_mem (α g⁻¹ a) (f.val g))

theorem continuous_inducedTensorEval_elementary (a : P) (f : D) :
    Continuous fun g : G => (inducedTensorEval K α β j g (minimalElementary a f) : R) := by
  have h₁ := continuous_minimalElementary_induced K α β a f
  have h₂ : Continuous fun g : G => j (minimalElementary (α g⁻¹ a) (f.val g)) :=
    (nonUnitalStarHom_continuous j).comp h₁
  exact h₂.congr (fun g => (inducedTensorEval_elementary K α β j g a f).symm)

def inducedTensorEvalCLM (g : G) : S →L[ℂ] R :=
  LinearMap.mkContinuous
    { toFun := inducedTensorEval K α β j g
      map_add' := inducedTensorEval_add K α β j g
      map_smul' := inducedTensorEval_smul K α β j g }
    1 (fun z => (norm_inducedTensorEval_le K α β j g z).trans_eq (one_mul _).symm)

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem inducedTensorEvalCLM_apply (g : G) (z : S) :
    inducedTensorEvalCLM K α β j g z = inducedTensorEval K α β j g z := rfl

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem norm_inducedTensorEvalCLM_le (g : G) : ‖inducedTensorEvalCLM K α β j g‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem continuous_inducedTensorEval (z : S) :
    Continuous fun g : G => (inducedTensorEval K α β j g z : R) := by
  have hd : Dense (Submodule.span ℂ (Set.range fun p : P × D => minimalElementary p.1 p.2) : Set S) :=
    dense_minimalElementary
  have hy : ∀ y ∈ Set.range (fun p : P × D => minimalElementary p.1 p.2),
      Continuous fun g : G => inducedTensorEvalCLM K α β j g y := by
    rintro _ ⟨⟨a,f⟩,rfl⟩
    have h := continuous_inducedTensorEval_elementary K α β j a f
    exact h
  exact ContinuousKasparovCycle.continuous_of_dense_bounded_span
    (inducedTensorEvalCLM K α β j) 1 zero_le_one (norm_inducedTensorEvalCLM_le K α β j) hd hy z

def inducedTensorBCF (z : S) : G →ᵇ R :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => inducedTensorEval K α β j g z) (continuous_inducedTensorEval K α β j z) ‖z‖
    (fun g => norm_inducedTensorEval_le K α β j g z)

def inducedTensorBCFHom : S →⋆ₙₐ[ℂ] (G →ᵇ R) where
  toFun := inducedTensorBCF K α β j
  map_zero' := BoundedContinuousFunction.ext fun g => inducedTensorEval_zero K α β j g
  map_add' z w := BoundedContinuousFunction.ext fun g => inducedTensorEval_add K α β j g z w
  map_mul' z w := BoundedContinuousFunction.ext fun g => inducedTensorEval_mul K α β j g z w
  map_smul' r z := BoundedContinuousFunction.ext fun g => inducedTensorEval_smul K α β j g r z
  map_star' z := BoundedContinuousFunction.ext fun g => inducedTensorEval_star K α β j g z

variable (γ : IsometricAction ℂ K R) [γ.PreservesStar]
  (hj : ∀ k z, j (minimalAction (α.restrict K.subtype) β k z) = γ k (j z))

omit [α.StronglyContinuous] [γ.PreservesStar] [IsTopologicalGroup G] in
include hj in
theorem inducedTensorEval_elementary_mul (a : P) (f : D) (g : G) (k : K) :
    inducedTensorEval K α β j (g*k) (minimalElementary a f) =
      γ k⁻¹ (inducedTensorEval K α β j g (minimalElementary a f)) := by
  have hα : α (g*(k:G))⁻¹ a = α (k:G)⁻¹ (α g⁻¹ a) := by
    rw [mul_inv_rev,α.mul_apply]
  have h₁ := inducedTensorEval_elementary K α β j (g*k) a f
  rw [hα, f.apply_mul] at h₁
  have h₂ := hj k⁻¹ (minimalElementary (α g⁻¹ a) (f.val g))
  have h₃ := congrArg (γ k⁻¹) (inducedTensorEval_elementary K α β j g a f)
  exact h₁.trans (h₂.trans h₃.symm)

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem inducedTensorEval_elementary_vanishes (a : P) (f : D) :
    VanishesModulo K fun g => ‖inducedTensorEval K α β j g (minimalElementary a f)‖ := by
  refine (f.vanishes.const_mul ‖a‖ (norm_nonneg _) fun _ => norm_nonneg _).mono fun g => ?_
  rw [inducedTensorEval_elementary]
  exact (NonUnitalStarAlgHom.norm_apply_le j _).trans
    ((norm_spatialElementary_le _ _).trans_eq (by rw [α.norm_apply]))

theorem inducedTensorBCF_apply (z : S) (g : G) :
    inducedTensorBCF K α β j z g = inducedTensorEval K α β j g z := rfl

omit [γ.PreservesStar] in
include hj in
theorem inducedTensorBCF_mul (a : P) (f : D) (g : G) (k : K) :
    inducedTensorBCF K α β j (minimalElementary a f) (g*k) =
      γ k⁻¹ (inducedTensorBCF K α β j (minimalElementary a f) g) := by
  have h₁ := inducedTensorBCF_apply K α β j (minimalElementary a f) (g*k)
  have h₂ := inducedTensorEval_elementary_mul K α β j γ hj a f g k
  have h₃ := congrArg (γ k⁻¹) (inducedTensorBCF_apply K α β j (minimalElementary a f) g)
  exact h₁.trans (h₂.trans h₃.symm)

theorem inducedTensorBCF_vanishes (a : P) (f : D) :
    VanishesModulo K fun g => ‖inducedTensorBCF K α β j (minimalElementary a f) g‖ := by
  simp only [inducedTensorBCF_apply]
  exact inducedTensorEval_elementary_vanishes K α β j a f

include hj in
theorem inducedTensorBCF_elementary_mem (a : P) (f : D) :
    inducedTensorBCF K α β j (minimalElementary a f) ∈ inducedSubalgebra K γ :=
  (mem_inducedSubalgebra K γ).mpr
    ⟨inducedTensorBCF_mul K α β j γ hj a f, inducedTensorBCF_vanishes K α β j a f⟩

include hj in
theorem inducedTensorBCFHom_mem (z : S) :
    inducedTensorBCFHom K α β j z ∈ inducedSubalgebra K γ := by
  let F : S →⋆ₙₐ[ℂ] (G →ᵇ R) := inducedTensorBCFHom K α β j
  let L : S →ₗ[ℂ] (G →ᵇ R) := { toFun := F, map_add' := F.map_add', map_smul' := F.map_smul' }
  let U : Submodule ℂ S := (inducedSubalgebra K γ).toSubmodule.comap L
  have hU : IsClosed (U : Set S) := by
    change IsClosed (F ⁻¹' (inducedSubalgebra K γ : Set (G →ᵇ R)))
    exact (isClosed_inducedSubalgebra K γ).preimage (nonUnitalStarHom_continuous F)
  have hspan : Submodule.span ℂ (Set.range fun p : P × D => minimalElementary p.1 p.2) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,f⟩,rfl⟩
    exact inducedTensorBCF_elementary_mem K α β j γ hj a f
  change z ∈ U
  exact closure_minimal hspan hU (dense_minimalElementary z)

def inducedTensorRawHom : S →⋆ₙₐ[ℂ] Induced K γ :=
  NonUnitalStarAlgHom.codRestrict (inducedTensorBCFHom K α β j) (inducedSubalgebra K γ)
    (inducedTensorBCFHom_mem K α β j γ hj)

@[simp] theorem inducedTensorRawHom_apply (z : S) (g : G) :
    (inducedTensorRawHom K α β j γ hj z).val g = inducedTensorEval K α β j g z := rfl

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem inducedTensorEval_sub (g : G) (x y : S) :
    inducedTensorEval K α β j g (x - y) = inducedTensorEval K α β j g x - inducedTensorEval K α β j g y :=
  (congrArg j (map_sub (inducedTensorFiber K α β g) x y)).trans (map_sub j _ _)

omit [α.StronglyContinuous] [IsTopologicalGroup G] in
theorem eq_zero_of_inducedTensorEval_eq_zero (hj_inj : Function.Injective j) (z : S)
    (h : ∀ g, inducedTensorEval K α β j g z = 0) : z = 0 := by
  apply minimalMapBoth_jointly_injective_right («D» := fun _ : G => Q) (inducedEvaluation K β)
    (fun f C hC h => by
      change ‖f.val‖ ≤ C
      exact (BoundedContinuousFunction.norm_le hC).mpr h) z
  intro g
  have h' : minimalMapBoth (actionHom α g⁻¹) (inducedEvaluation K β g) z = 0 :=
    hj_inj ((h g).trans (map_zero j).symm)
  have hα : (actionHom α g).comp (actionHom α g⁻¹) = NonUnitalStarAlgHom.id ℂ P :=
    NonUnitalStarAlgHom.ext fun a => by change α g (α g⁻¹ a) = a; rw [← α.mul_apply,mul_inv_cancel,α.one_apply]
  have hid : (NonUnitalStarAlgHom.id ℂ Q).comp (inducedEvaluation K β g) = inducedEvaluation K β g := rfl
  rw [← hα, ← hid, minimalMapBoth_comp]
  rw [NonUnitalStarAlgHom.comp_apply,h',map_zero]

theorem inducedTensorRawHom_injective (hj_inj : Function.Injective j) :
    Function.Injective fun z : S => inducedTensorRawHom K α β j γ hj z := by
  intro x y h
  refine sub_eq_zero.mp (eq_zero_of_inducedTensorEval_eq_zero K α β j hj_inj (x - y) fun g => ?_)
  have hg : inducedTensorEval K α β j g x = inducedTensorEval K α β j g y :=
    congrArg (fun f : Induced K γ => f.val g) h
  exact (inducedTensorEval_sub K α β j g x y).trans (sub_eq_zero.mpr hg)

omit [α.StronglyContinuous] in
theorem inducedTensorFiber_minimalAction (g x : G) (z : S) :
    inducedTensorFiber K α β x (minimalAction α (inducedAction K β) g z) =
      inducedTensorFiber K α β (g⁻¹*x) z := by
  have h₁ : (actionHom α x⁻¹).comp (actionHom α g) = actionHom α (g⁻¹*x)⁻¹ :=
    NonUnitalStarAlgHom.ext fun a => by
      change α x⁻¹ (α g a) = α (g⁻¹*x)⁻¹ a
      rw [mul_inv_rev,inv_inv,α.mul_apply]
  have h₂ : (inducedEvaluation K β x).comp (actionHom (inducedAction K β) g) = inducedEvaluation K β (g⁻¹*x) :=
    NonUnitalStarAlgHom.ext fun _ => rfl
  have h := congrArg₂ (fun p q => minimalMapBoth p q z) h₁ h₂
  rw [minimalMapBoth_comp] at h
  exact h

theorem inducedTensorRawHom_equivariant (g : G) (z : S) :
    inducedTensorRawHom K α β j γ hj (minimalAction α (inducedAction K β) g z) =
      inducedAction K γ g (inducedTensorRawHom K α β j γ hj z) := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  exact congrArg j (inducedTensorFiber_minimalAction K α β g x z)

end Bost.KK.External
