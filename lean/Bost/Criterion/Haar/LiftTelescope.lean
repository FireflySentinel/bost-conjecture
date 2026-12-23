module

public import Bost.Criterion.Haar.Telescope
public import Bost.Criterion.Haar.LiftCofiber
public import Bost.Criterion.Haar.Coproduct
public import Bost.Criterion.Haar.WeakIso

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

open Analytic.Approximation KK.Orbit

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]


theorem lift_telescope (h : WeakVanishingAt.{u,v} 𝕜 μ) (T : Sequence X)
    (hs : ∀ U : CompactOpenStage G, ∃ m, T.SplitAfter (restrictions U) m) :
    Function.Surjective ((lift μ 0).map T.evaluate) ∧
      Exact ((lift μ 0).map (telescopeMap T.X T.r)) ((lift μ 0).map T.evaluate) := by
  have := lift_preserves μ (-1) T.X
  have hw : ∀ {A B : Obj.{u} 𝕜 G} (f : A ⟶ B), StageEquivalence f →
      IsIso ((lift μ ((-1 : ℤ)+1)).map f) := fun _ hf =>
    lift_weak_iso μ _ h hf.weak
  have he := exact_evaluate (F := lift μ (-1)) (L := lift μ ((-1 : ℤ)+1))
    (lift_exact μ (-1)) (shiftedHom μ (-1)) (shiftedHom_bijective μ (-1))
    (shiftedHom_natural μ (-1)) hw T hs
  exact he

theorem lift_telescope_compact (h : WeakVanishingAt.{u,v} 𝕜 μ) (T : Sequence X)
    (hc : ∀ (K : Subgroup G) (hK : IsCompact (K : Set G)),
      letI : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
      ∃ m, T.SplitAfter (res K) m) :
    Function.Surjective ((lift μ 0).map T.evaluate) ∧
      Exact ((lift μ 0).map (telescopeMap T.X T.r)) ((lift μ 0).map T.evaluate) := by
  have := lift_preserves μ (-1) T.X
  have hw : ∀ {A B : Obj.{u} 𝕜 G} (f : A ⟶ B), WeakMap f →
      IsIso ((lift μ ((-1 : ℤ)+1)).map f) := fun _ hf =>
    lift_weak_iso μ _ h hf
  have he := exact_evaluate_compact (F := lift μ (-1)) (L := lift μ ((-1 : ℤ)+1))
    (lift_exact μ (-1)) (shiftedHom μ (-1)) (shiftedHom_bijective μ (-1))
    (shiftedHom_natural μ (-1)) T hw hc
  exact he

end Bost.Criterion.Haar
