module

public import Bost.Analytic.RelativeIdealK
public import Bost.CoefficientAssembly.CrossedCoefficientMap
public import Bost.CoefficientAssembly.FixedPoint

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy

namespace Bost.Analytic

open CoefficientAssembly
variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A)

def crossedAssemblyQuotient :=
  crossedSystemMap (crossedScalarQuotient α) (fun a g h => by
    rw [crossedScalarQuotient_apply, h, map_zero]) (Proper.center (⊥ : Subgroup G)).val

def crossedAssemblySection :=
  crossedSystemMap (crossedScalarSection α) (fun a g h => by
    rw [crossedScalarSection_apply, h, map_zero]) (Proper.center (⊥ : Subgroup G)).val

theorem crossedAssemblyQuotient_section (j : ℤ) :
    ((crossedAssemblyQuotient α).map j).comp ((crossedAssemblySection α).map j) =
      AddMonoidHom.id _ :=
  (crossedAssemblySection α).map_comp_eq_id (crossedAssemblyQuotient α)
    (fun _ => crossedProjectionMap_comp_eq_id _ _ _ _ (crossedScalarQuotient_section α)) j

abbrev NonUnitalAssemblySource (j : ℤ) := ((crossedAssemblyQuotient α).map j).ker

def crossedAssemblySourceSplit (j : ℤ) :=
  splitAddEquiv ((crossedAssemblyQuotient α).map j) ((crossedAssemblySection α).map j)
    (crossedAssemblyQuotient_section α j)

variable [NeZero (BottData.c 𝕜)]

def nonUnitalCrossedAssembly (j : ℤ) :=
  (crossedIdealKEquiv α j).symm.toAddMonoidHom.comp
    (kernelMap ((crossedAssemblyQuotient α).map j) (TopK.map (crossedScalarQuotient α) j)
      (crossedAssembly (unitizationAction α) j)
      (crossedAssembly (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜) j)
      ((crossedAssemblyQuotient α).map_evaluate j).symm)

theorem crossedIdealKEquiv_nonUnitalCrossedAssembly (j : ℤ) (x : NonUnitalAssemblySource α j) :
    ((crossedIdealKEquiv α j) (nonUnitalCrossedAssembly α j x)).val =
      crossedAssembly (unitizationAction α) j x.val := by
  change ((crossedIdealKEquiv α j) ((crossedIdealKEquiv α j).symm _)).val = _
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem nonUnitalCrossedAssembly_surjective_of_unitization (j : ℤ)
    (h : Function.Surjective (crossedAssembly (unitizationAction α) j)) :
    Function.Surjective (nonUnitalCrossedAssembly α j) := by
  apply (crossedIdealKEquiv α j).symm.surjective.comp
  exact kernelMap_surjective_of_split _ _ _ _ _
    ((crossedAssemblySection α).map j) (TopK.map (crossedScalarSection α) j)
    (crossedAssemblyQuotient_section α j) ((crossedAssemblySection α).map_evaluate j) h

theorem nonUnitalCrossedAssembly_injective_of_unitization (j : ℤ)
    (h : Function.Injective (crossedAssembly (unitizationAction α) j)) :
    Function.Injective (nonUnitalCrossedAssembly α j) := by
  intro x y hxy
  exact Subtype.ext (h (congrArg Subtype.val ((crossedIdealKEquiv α j).symm.injective hxy)))

def finiteNonUnitalAssemblyEquiv [Finite G] (j : ℤ) :=
  let h := finite_assembly_bijective (unitizationAction α) j
  AddEquiv.ofBijective (nonUnitalCrossedAssembly α j)
    ⟨nonUnitalCrossedAssembly_injective_of_unitization α j h.1,
      nonUnitalCrossedAssembly_surjective_of_unitization α j h.2⟩

end Bost.Analytic
