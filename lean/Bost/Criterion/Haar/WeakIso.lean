module

public import Bost.Criterion.Haar.SuspensionIso
public import Bost.Criterion.Haar.LiftObj
public import Bost.Criterion.Haar.ConeRotation
public import Bost.Criterion.Haar.WeakCondition
public import Bost.MeyerNest.WeakMap

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest
open scoped Classical

universe u v w


attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] (j : ℤ)


theorem lift_subsingleton (h : WeakVanishingAt.{u,v} 𝕜 μ)
    (N : Obj.{u} 𝕜 G) (hN : WeaklyContractible N) :
    Subsingleton ((lift μ j).obj N) := by
  have hv := h N hN j
  let a : (algebra μ N).A →ₙₐ[𝕜] HaarCrossedProduct N.alg.action μ :=
    { toFun := fun x => x, map_smul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
      map_mul' := fun _ _ => rfl }
  let b : HaarCrossedProduct N.alg.action μ →ₙₐ[𝕜] (algebra μ N).A :=
    { toFun := fun x => x, map_smul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
      map_mul' := fun _ _ => rfl }
  have ha : Continuous a := continuous_id
  have hb : Continuous b := continuous_id
  have hi : Function.Injective (nonUnitalKComparisonMap a ha j) :=
    Function.LeftInverse.injective (g := nonUnitalKComparisonMap b hb j)
      (kComparison_inverse j a b ha hb fun _ => rfl)
  rw [lift_obj_eq]
  dsimp only [BanachAlgebraObject.kFunctor]
  exact hi.subsingleton

theorem lift_weak_injective (h : WeakVanishingAt.{u,v} 𝕜 μ)
    (f : EquivHom X Y) (hf : WeakMap (ofHom f)) :
    Function.Injective ((lift μ j).map (ofHom f)) :=
  injective_of_cone (lift μ j) (lift_cone_exact μ j) f (lift_subsingleton μ j h _ hf.cone)

theorem lift_weak_surjective (h : WeakVanishingAt.{u,v} 𝕜 μ)
    (f : EquivHom X Y) (hf : WeakMap (ofHom f)) :
    Function.Surjective ((lift μ j).map (ofHom f)) := by
  suffices ∀ k : ℤ, Function.Surjective ((lift μ (k+1)).map (ofHom f)) by
    exact Eq.mp (congrArg (fun k : ℤ => Function.Surjective ((lift μ k).map (ofHom f)))
      (sub_add_cancel j 1)) (this (j-1))
  intro k y
  obtain ⟨y', rfl⟩ := (shift_bijective μ k Y).2 y
  obtain ⟨x, rfl⟩ := surjective_susp_of_cone (lift μ k) (lift_cone_exact μ k) f
    (lift_subsingleton μ k h _ hf.cone) y'
  exact ⟨shift μ k X x, (ConcreteCategory.congr_hom (shift_natural_hom μ k f) x).symm⟩

theorem lift_weak_iso (h : WeakVanishingAt.{u,v} 𝕜 μ) {f : X ⟶ Y} (hf : WeakMap f) :
    IsIso ((lift μ j).map f) := by
  refine map_weak_of_hom (lift μ j) ?_ hf
  intro A B g hg
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨lift_weak_injective μ j h g hg, lift_weak_surjective μ j h g hg⟩

end Bost.Criterion.Haar
