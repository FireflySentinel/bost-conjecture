module

public import Bost.Analytic.NonUnitalAssemblySurjective
public import Bost.CoefficientAssembly.CrossedAssemblyInjective

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G A : Type} [Group G] [NormedRing A] [CompleteSpace A] [NormedAlgebra 𝕜 A]

omit [NeZero (BottData.c 𝕜)] in
private theorem crossedAssembly_injective_subsingleton [Subsingleton A]
    (α : IsometricAction 𝕜 G A) (j : ℤ) : Function.Injective (crossedAssembly α j) := by
  let : Subsingleton (CrossedProduct α) :=
    ⟨fun p q => CrossedProduct.ext fun _ => Subsingleton.elim _ _⟩
  let b := (Proper.center (⊥ : Subgroup G)).val
  let S := crossedSystem α b
  apply S.injective_of_null j
  intro a p _
  have hp : p = GenLoop.const := by
    refine GenLoop.ext _ _ fun x => ?_
    change p x = crossedBasepoint b
    induction p x using Quotient.inductionOn with
    | _ v =>
      exact crossedMk_eq_basepoint b v (Subtype.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _))
  rw [hp]
  exact (AddCommGroup.DirectLimit.of _ _ a).map_zero

theorem crossedAssembly_injective_cstar [StarRing A] [CStarRing A]
    (α : IsometricAction 𝕜 G A) (j : ℤ) : Function.Injective (crossedAssembly α j) := by
  rcases subsingleton_or_nontrivial A with hs | hn
  · let : Subsingleton A := hs
    exact crossedAssembly_injective_subsingleton α j
  · let : Nontrivial A := hn
    let := NormedAlgebra.restrictScalars ℝ 𝕜 A
    exact crossedAssembly_injective α j

def crossedAssemblyEquiv_cstar [StarRing A] [CStarRing A]
    (α : IsometricAction 𝕜 G A) (j : ℤ) :
    (crossedSystem α (Proper.center (⊥ : Subgroup G)).val).Limit j ≃+
      TopK.K 𝕜 (CrossedProduct α) j := by
  letI := NormedAlgebra.restrictScalars ℝ 𝕜 A
  exact AddEquiv.ofBijective (crossedAssembly α j)
    ⟨crossedAssembly_injective_cstar α j, crossedAssembly_surjective_cstar α j⟩

@[simp] theorem crossedAssemblyEquiv_cstar_apply [StarRing A] [CStarRing A]
    (α : IsometricAction 𝕜 G A) (j : ℤ)
    (x : (crossedSystem α (Proper.center (⊥ : Subgroup G)).val).Limit j) :
    crossedAssemblyEquiv_cstar α j x = crossedAssembly α j x := rfl

end Bost.CoefficientAssembly

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G A : Type} [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]

def nonUnitalCrossedAssemblyEquiv (α : IsometricAction 𝕜 G A) (j : ℤ) :
    NonUnitalAssemblySource α j ≃+ NonUnitalK 𝕜 (I := CrossedProduct α) j := by
  letI := NormedAlgebra.restrictScalars ℝ 𝕜 (BanachUnitization 𝕜 A)
  exact nonUnitalCrossedAssemblyEquiv_of_unitization α j
    (CoefficientAssembly.crossedAssembly_injective (unitizationAction α) j)

@[simp] theorem nonUnitalCrossedAssemblyEquiv_apply
    (α : IsometricAction 𝕜 G A) (j : ℤ) (x : NonUnitalAssemblySource α j) :
    nonUnitalCrossedAssemblyEquiv α j x = nonUnitalCrossedAssembly α j x := rfl

end Bost.Analytic
