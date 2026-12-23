module

public import Bost.Criterion.Haar.WeakIso
public import Bost.Criterion.Haar.Assembly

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

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]


variable (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] Top.group

omit [MeasurableSpace G] [BorelSpace G] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] in
theorem Top.Family.bijective_of_map {F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v}}
    [F.Additive] (e : Top.Family S F) (D : X ⟶ Y)
    (hX : Function.Bijective (e.assemble X)) (ht : Function.Bijective (Top.map S D))
    (hf : IsIso (F.map D)) : Function.Bijective (e.assemble Y) := by
  have hb := (ConcreteCategory.isIso_iff_bijective (F.map D)).mp hf
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := ht.2 a
    obtain ⟨y, rfl⟩ := ht.2 b
    rw [e.naturality, e.naturality] at hab
    exact congrArg (Top.map S D) (hX.1 (hb.1 hab))
  · intro b
    obtain ⟨z, rfl⟩ := hb.2 b
    obtain ⟨x, rfl⟩ := hX.2 z
    exact ⟨Top.map S D x, e.naturality D x⟩

variable [ProperSMul G S]

theorem liftValue_bijective (A : Obj.{u} 𝕜 G) : Function.Bijective (liftValue μ A) := by
  have h₁ : Function.Bijective (eqToHom (lift_obj_eq μ 0 A)).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have h₂ : Function.Bijective (kOut.{max u v} (C := algebra μ A)
      (toCrossed μ A.alg A.admissible) (continuous_toCrossed μ A.alg A.admissible)) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨kIn.{max u v} (B := algebra μ A) (fromCrossed μ A.alg A.admissible)
        (continuous_fromCrossed μ A.alg A.admissible),
      fun x => kComparison_inverse.{max u v} 0 (toCrossed μ A.alg A.admissible)
        (fromCrossed μ A.alg A.admissible) (continuous_toCrossed μ A.alg A.admissible)
        (continuous_fromCrossed μ A.alg A.admissible) (fun _ => rfl)
        (show NonUnitalK.{max u v} 𝕜 (I := (algebra μ A).A) 0 from x),
      fun y => kComparison_inverse.{max u v} 0 (fromCrossed μ A.alg A.admissible)
        (toCrossed μ A.alg A.admissible) (continuous_fromCrossed μ A.alg A.admissible)
        (continuous_toCrossed μ A.alg A.admissible) (fun _ => rfl) y⟩
  exact h₂.comp h₁

theorem assembly_of_weak_map (h : WeakVanishingAt.{u,v} 𝕜 μ) (D : X ⟶ Y)
    (hd : WeakMap D) (ht : Function.Bijective (Top.map S D))
    (hX : Function.Bijective (assembly μ S X)) :
    Function.Bijective (assembly μ S Y) := by
  have h₁ := Top.Family.bijective_of_map S (family μ S) D
  have h₂ := lift_weak_iso μ 0 h hd
  have h₃ : Function.Bijective ((family μ S).assemble X) :=
    (Function.Bijective.of_comp_iff' (liftValue_bijective μ X) _).mp hX
  exact (liftValue_bijective μ Y).comp (h₁ h₃ ht h₂)

end Bost.Criterion.Haar
