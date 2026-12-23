module

public import Bost.CoefficientAssembly.FiniteOrbitAssembly

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.Spec Bost.TopK GenLoop

namespace Bost.CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A D : Type*} [Group G]
  [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
  [NormedRing D] [NormedAlgebra 𝕜 D] [CompleteSpace D]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G D}
  {ι : Type} [Fintype ι] [DecidableEq ι]

variable (f : CrossedProduct α →A[𝕜] CrossedProduct β) (hf : ∀ a g, a g = 0 → f a g = 0)

def finiteOrbitCoefficientMap : FiniteOrbitCoend α (Proper.Simplex G) ι →
    FiniteOrbitCoend β (Proper.Simplex G) ι :=
  finiteOrbitRepresent ∘ crossedProjectionMap f hf ∘ finiteOrbitEval

theorem finiteOrbitCoefficientMap_rep {T : FiniteOrbits G} (w : FiniteOrbitWeight T (Proper.Simplex G))
    (p : CrossedPositioned α T.T (ι ⊕ ι)) :
    finiteOrbitCoefficientMap f hf (finiteOrbitRep w p) = finiteOrbitRep w (crossedPositionedMap f hf p) := by
  apply (finiteOrbitHomeomorph (α := β)).injective
  change finiteOrbitEval (finiteOrbitRepresent (crossedProjectionMap f hf (finiteOrbitEval (finiteOrbitRep w p)))) =
    finiteOrbitEval (finiteOrbitRep w (crossedPositionedMap f hf p))
  rw [finiteOrbitEval_represent, finiteOrbitEval_rep, finiteOrbitEval_rep]
  rfl

def finiteOrbitSystemMap (b : Proper.Simplex G) :
    BottSystem.CoeffMap f (finiteOrbitSystem α b) (finiteOrbitSystem β b) where
  stage _ := finiteOrbitCoefficientMap f hf
  continuous_stage _ := continuous_finiteOrbitRepresent.comp
    (continuous_crossedProjectionMap f hf |>.comp continuous_finiteOrbitEval)
  stage_base _ := by
    change finiteOrbitRepresent (crossedProjectionMap f hf
      (finiteOrbitEval (finiteOrbitRepresent (crossedBasepoint b)))) = finiteOrbitRepresent (crossedBasepoint b)
    rw [finiteOrbitEval_represent, crossedProjectionMap_base]
  stage_bott _ v p := by
    change finiteOrbitRepresent (crossedProjectionMap f hf (finiteOrbitEval (finiteOrbitRepresent
      (crossedBott v (finiteOrbitEval p))))) = finiteOrbitRepresent
      (crossedBott v (finiteOrbitEval (finiteOrbitRepresent (crossedProjectionMap f hf (finiteOrbitEval p)))))
    rw [finiteOrbitEval_represent, finiteOrbitEval_represent, crossedProjectionMap_bott]
  stage_forget _ p := by
    change crossedUnposition (finiteOrbitEval (finiteOrbitRepresent (crossedProjectionMap f hf (finiteOrbitEval p)))) = _
    rw [finiteOrbitEval_represent, crossedProjectionMap_forget]
    rfl

variable [NeZero (BottData.d 𝕜)]

theorem finiteOrbitPositionEquiv_natural (b : Proper.Simplex G) (j : ℤ) :
    ((crossedSystemMap f hf b).map j).comp (finiteOrbitPositionEquiv α b j).toAddMonoidHom =
      (finiteOrbitPositionEquiv β b j).toAddMonoidHom.comp ((finiteOrbitSystemMap f hf b).map j) := by
  apply AddMonoidHom.ext
  intro z
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih a z =>
    obtain ⟨p, rfl⟩ := (finiteOrbitSystem α b).represents z
    change ((crossedSystemMap f hf b).map j) (((finiteOrbitPositionMap α b).map j)
      (AddCommGroup.DirectLimit.of _ _ a ((finiteOrbitSystem α b).element p))) =
      ((finiteOrbitPositionMap β b).map j) (((finiteOrbitSystemMap f hf b).map j)
        (AddCommGroup.DirectLimit.of _ _ a ((finiteOrbitSystem α b).element p)))
    simp only [BottSystem.CoeffMap.map, AddCommGroup.DirectLimit.map_apply_of]
    apply congrArg (AddCommGroup.DirectLimit.of _ _ a ∘ (crossedSystem β b).element)
    exact GenLoop.ext _ _ fun w => (finiteOrbitEval_represent (crossedProjectionMap f hf (finiteOrbitEval (p w)))).symm

end Bost.CoefficientAssembly

namespace Bost.Analytic

open CoefficientAssembly

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G A : Type} [Group G] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] (α : IsometricAction 𝕜 G A)

def finiteOrbitAssemblyQuotient :=
  finiteOrbitSystemMap (crossedScalarQuotient α) (fun a g h => by
    rw [crossedScalarQuotient_apply, h, map_zero]) (Proper.center (⊥ : Subgroup G)).val

abbrev NonUnitalFiniteOrbitSource (j : ℤ) := ((finiteOrbitAssemblyQuotient α).map j).ker

def nonUnitalFiniteOrbitPositionEquiv (j : ℤ) : NonUnitalFiniteOrbitSource α j ≃+ NonUnitalAssemblySource α j := by
  let b := (Proper.center (⊥ : Subgroup G)).val
  let h := finiteOrbitPositionEquiv_natural (crossedScalarQuotient α) (fun a g h => by
    rw [crossedScalarQuotient_apply, h, map_zero]) b j
  let F := finiteOrbitPositionEquiv (unitizationAction α) b j
  let S := finiteOrbitPositionEquiv (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜) b j
  exact AddEquiv.ofBijective (kernelMap _ _ F.toAddMonoidHom S.toAddMonoidHom h)
    (kernelMap_bijective _ _ _ _ h F.bijective S.injective)

variable [NeZero (BottData.c 𝕜)]

def nonUnitalFiniteOrbitAssembly (j : ℤ) : NonUnitalFiniteOrbitSource α j →+
    NonUnitalK 𝕜 (I := CrossedProduct α) j :=
  let b := (Proper.center (⊥ : Subgroup G)).val
  (crossedIdealKEquiv α j).symm.toAddMonoidHom.comp
    (kernelMap ((finiteOrbitAssemblyQuotient α).map j) (TopK.map (crossedScalarQuotient α) j)
      ((finiteOrbitSystem (unitizationAction α) b).evaluate j)
      ((finiteOrbitSystem (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜) b).evaluate j)
      ((finiteOrbitAssemblyQuotient α).map_evaluate j).symm)

def nonUnitalFiniteOrbitAssemblyEquiv (j : ℤ) :
    NonUnitalFiniteOrbitSource α j ≃+ NonUnitalK 𝕜 (I := CrossedProduct α) j :=
  (nonUnitalFiniteOrbitPositionEquiv α j).trans (nonUnitalCrossedAssemblyEquiv α j)

@[simp] theorem nonUnitalFiniteOrbitAssemblyEquiv_apply (j : ℤ) (p : NonUnitalFiniteOrbitSource α j) :
    nonUnitalFiniteOrbitAssemblyEquiv α j p = nonUnitalFiniteOrbitAssembly α j p := by
  let b := (Proper.center (⊥ : Subgroup G)).val
  change nonUnitalCrossedAssembly α j (nonUnitalFiniteOrbitPositionEquiv α j p) =
    nonUnitalFiniteOrbitAssembly α j p
  apply (crossedIdealKEquiv α j).injective
  apply Subtype.ext
  rw [crossedIdealKEquiv_nonUnitalCrossedAssembly]
  have h : ((crossedIdealKEquiv α j) (nonUnitalFiniteOrbitAssembly α j p)).val =
      (finiteOrbitSystem (unitizationAction α) b).evaluate j p.val := by
    unfold nonUnitalFiniteOrbitAssembly
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    rfl
  rw [h]
  exact finiteOrbitPositionEquiv_assembly (unitizationAction α) b j p.val

end Bost.Analytic
