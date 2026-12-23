module

public import Bost.KTheory.SuspensionNaturality
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public noncomputable section
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open Analytic KTheory LocallyCompact.CellBoundary


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {A B P Q : Type*}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [NonUnitalNormedRing P] [NormedSpace 𝕜 P] [IsScalarTower 𝕜 P P] [SMulCommClass 𝕜 P P]
  [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q] [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]
  (j : ℤ)

local notation "T" E:arg => C₀(cubeInterior (Fin 1), E)

def shiftMap (i : P →ₙₐ[𝕜] T A) (hi : Continuous i) :
    NonUnitalK 𝕜 (I := P) j →+ NonUnitalK 𝕜 (I := A) (j+1) :=
  (suspensionK 1 j).toAddMonoidHom.comp (nonUnitalKComparisonMap i hi j)

theorem shiftMap_bijective (i : P →ₙₐ[𝕜] T A) (hi : Continuous i)
    (hb : Function.Bijective (nonUnitalKComparisonMap i hi j)) :
    Function.Bijective (shiftMap j i hi) :=
  (suspensionK (𝕜 := 𝕜) (A := A) 1 j).bijective.comp hb

theorem shiftMap_bijective_of_isometry [CompleteSpace P] (i : P →ₙₐ[𝕜] T A)
    (hi : Isometry i) (hs : Function.Surjective i) :
    Function.Bijective (shiftMap j i hi.continuous) :=
  shiftMap_bijective j i hi.continuous
    (nonUnitalKComparisonMap_bijective i hi.isEmbedding hs hi.continuous j)

theorem shiftMap_natural (f : A →ₙₐ[𝕜] B) (g : P →ₙₐ[𝕜] Q)
    (i : P →ₙₐ[𝕜] T A) (e : Q →ₙₐ[𝕜] T B)
    (hf : Continuous f) (hg : Continuous g) (hi : Continuous i) (he : Continuous e)
    (h : e.comp g = (suspensionMap f hf 1).comp i) :
    (shiftMap j e he).comp (nonUnitalKComparisonMap g hg j) =
      (nonUnitalKComparisonMap f hf (j+1)).comp (shiftMap j i hi) := by
  have hn := nonUnitalKComparisonMap_natural j g (suspensionMap f hf 1) i e hg
    (continuous_suspensionMap f hf 1) hi he h
  unfold shiftMap
  rw [AddMonoidHom.comp_assoc, hn, ← AddMonoidHom.comp_assoc, suspensionK_natural,
    AddMonoidHom.comp_assoc]
  rfl

end Bost.Criterion.Haar
