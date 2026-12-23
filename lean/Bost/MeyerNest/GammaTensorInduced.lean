module

public import Bost.MeyerNest.GammaTensorNaturality

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.KK.Orbit Bost.Analytic Bost.Statement Bost.Criterion.Haar
open Bost.Lafforgue.Dirac OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

section Induced

variable (K : Subgroup G) [hK : IsClosed (K : Set G)]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

variable (B : Obj.{max u v} ℂ K)

attribute [local instance] inducedTensorRestrictPreservesStar inducedTensorEvaluationCStar
attribute [local irreducible] spatialAmbientCStar inducedTensorRawHom inducedTensorEquivHom minimalAction

attribute [local irreducible] Obj.pullback Obj.tensor in
theorem inducedTensorComparison_naturality [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsHaarMeasure μ] {A A' : Obj.{max u v} ℂ G} (x : A ⟶ A') :
    (tensorRight (B.ind K)).map x ≫ inducedTensorComparison K B μ A' =
      inducedTensorComparison K B μ A ≫ (fixedFunctor K B μ).map x :=
  Criterion.naturality (U := tensorRight (B.ind K)) (V := fixedFunctor K B μ)
    (inducedTensorComparison K B μ) (fun g => inducedTensorComparison_natural K B μ g) x

theorem tensorClassMap_ind_eq_id (γ : (Obj.unit : Obj.{max u v} ℂ G) ⟶ Obj.unit)
    (hγ : (KK.res K).map γ = 𝟙 _) : tensorClassMap (B.ind K) γ = 𝟙 _ := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := haarMeasure (Classical.choice (PositiveCompacts.nonempty' (α := K)))
  have hθ := inducedTensorComparison_naturality K B μ γ
  have hV : (fixedFunctor K B μ).map γ = 𝟙 _ := by
    unfold fixedFunctor
    rw [CategoryTheory.Functor.comp_map,CategoryTheory.Functor.comp_map,hγ,CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  have : IsIso (inducedTensorComparison K B μ Obj.unit) := by
    have h₁ : IsIso (ofHom (Obj.unitTensorOut (B.ind K))) := (tensorUnitIso (B.ind K)).isIso_hom
    have h₂ : IsIso (ofHom (ClosedInduction.indHom K (Obj.unitTensorIn B))) := by
      have : IsIso (ofHom (Obj.unitTensorIn B)) := (tensorUnitIso B).isIso_inv
      exact ClosedInduction.isIso_indHom_of_isIso K μ (Obj.unitTensorIn B)
    have h : IsIso (ofHom (inducedTensorEquivHom K Obj.unit B)) := by
      rw [inducedTensorEquivHom_unit,unitRight,ofHom_comp]
      infer_instance
    exact h
  exact (cancel_mono (inducedTensorComparison K B μ Obj.unit)).mp
    (hθ.trans ((congrArg (inducedTensorComparison K B μ Obj.unit ≫ ·) hV).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

end Induced

end Bost.MeyerNest
