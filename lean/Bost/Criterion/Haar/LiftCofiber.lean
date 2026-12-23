module

public import Bost.Criterion.Haar.ShiftCofiber
public import Bost.Criterion.Haar.SuspensionIso

@[expose] public noncomputable section
attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.shift

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

open KKCone

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def shiftedHom (j : ℤ) (A : Obj.{u} 𝕜 G) :
    (lift μ j).obj (S.obj A) ⟶ (lift μ (j+1)).obj A := by
  have h := shift μ j A
  exact h

theorem shiftedHom_bijective (j : ℤ) (A : Obj.{u} 𝕜 G) :
    Function.Bijective (shiftedHom μ j A) := by
  have h := shift_bijective μ j A
  exact h

theorem shiftedHom_natural (j : ℤ) (a : X ⟶ Y) :
    (lift μ j).map (S.map a) ≫ shiftedHom μ j Y = shiftedHom μ j X ≫ (lift μ (j+1)).map a := by
  have h := shift_natural μ j a
  exact h

theorem lift_exact (j : ℤ) : ConeExact (lift.{u,v} (𝕜 := 𝕜) μ j) :=
  fun f => lift_cone_exact μ j f


end Bost.Criterion.Haar
