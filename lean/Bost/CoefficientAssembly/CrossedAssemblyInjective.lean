module

public import Bost.CoefficientAssembly.CrossedLift
public import Bost.CoefficientAssembly.CrossedNullApproximation
public import Bost.CoefficientAssembly.CrossedExponentialNull
public import Bost.CoefficientAssembly.CrossedAssemblySurjective
public import Bost.CoefficientAssembly.SubgroupSystem

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator Topology.Homotopy unitInterval
open Bost.Spec Bost.TopK Bost.Telescope GenLoop

namespace Bost.CoefficientAssembly

open CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G A : Type} [Group G] [NormedRing A] [CompleteSpace A] [NormOneClass A]
  [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A]

theorem crossedAssembly_injective (α : IsometricAction 𝕜 G A) (j : ℤ) :
    Function.Injective (crossedAssembly α j) := by
  let b := (Proper.center (⊥ : Subgroup G)).val
  let S := crossedSystem α b
  apply S.injective_of_null j
  intro a p hp
  obtain ⟨U, hU, hhom⟩ := exists_positionedCube b p
  let Uc : S.Family j a := positionedCube b U (fun x hx => congrArg Prod.snd (hU x hx))
  have hUc : S.image Uc = unpositionedCube b U hU := GenLoop.ext _ _ fun _ => rfl
  have hmap := post_congr (S.forget a) (S.continuous_forget a) (S.forget_base a) hhom
  change GenLoop.Homotopic (S.image p) (S.image Uc) at hmap
  have hnull : GenLoop.Homotopic (unpositionedCube b U hU) GenLoop.const := by
    rw [← hUc]
    exact hmap.symm.trans hp
  obtain ⟨H⟩ := hnull
  obtain ⟨d, F, hF, h₁, hb⟩ := exists_nullApproximation H
  let β := α.restrict d.subgroup.subtype
  let b' := (Proper.center (⊥ : Subgroup d.subgroup)).val
  let S' := crossedSystem β b'
  have hF₀ (x) (hx : x ∈ Cube.boundary _) : (F x).val.2 = reference _ _ :=
    Subtype.ext ((hF x).1.trans (hb 0 x hx))
  let Fc : S'.Family j a := positionedCube b' F hF₀
  let P : C(I × (axis 𝕜 j (a + 1) → I), Idempotent (CrossedProduct β) (Width 𝕜 a ⊕ Width 𝕜 a)) :=
    ⟨fun w => ⟨d.family w, d.idempotent_family w⟩, d.continuous_family.subtype_mk _⟩
  have hFzero : crossedClassOf Fc = 0 := by
    refine (crossedClassAt_family (j := j) a Fc).symm.trans ?_
    exact crossedClassAt_zero_of_exponentialNull (j := j) b' F hF₀ P
      (fun x => Subtype.ext (hF x).1.symm) (fun x => Subtype.ext (h₁ x))
      (fun t x hx => Subtype.ext (hb t x hx)) d.length d.exponent_pos d.exponentialMoment
  let m := subgroupSystemMap α d.subgroup b' b
  have hm : m.onFamily Fc = Uc := by
    apply GenLoop.ext
    intro x
    exact congrArg (Quotient.mk _) (hF x).2
  have hUzero : crossedClassOf Uc = 0 := by
    have he : m.map j (crossedClassOf Fc) = crossedClassOf Uc := by
      unfold crossedClassOf BottSystem.CoeffMap.map
      rw [AddCommGroup.DirectLimit.map_apply_of]
      change (AddCommGroup.DirectLimit.of _ (S.transition j) a) (S.element (m.onFamily Fc)) = _
      rw [hm]
    rw [← he, hFzero, map_zero]
  exact (crossedClassOf_hom hhom).trans hUzero

theorem crossedAssembly_bijective (α : IsometricAction 𝕜 G A) (j : ℤ) :
    Function.Bijective (crossedAssembly α j) :=
  ⟨crossedAssembly_injective α j, crossedAssembly_surjective α j⟩

end Bost.CoefficientAssembly
