module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open Set Topology
open scoped OnePoint ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem toZeroAtInfty_mul (f g : C(OnePoint X,ℂ)) :
    (f*g).toZeroAtInfty = f.toZeroAtInfty*g.toZeroAtInfty + f ∞ • g.toZeroAtInfty + g ∞ • f.toZeroAtInfty := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change f x * g x - f ∞ * g ∞ = (f x-f ∞)*(g x-g ∞) + f ∞*(g x-g ∞) + g ∞*(f x-f ∞)
  ring

def compactificationAlgebra (S : NonUnitalStarSubalgebra ℂ C₀(X,ℂ)) : StarSubalgebra ℂ C(OnePoint X,ℂ) where
  carrier := {f | f.toZeroAtInfty ∈ S}
  mul_mem' := by
    intro f g hf hg
    change (f*g).toZeroAtInfty ∈ S
    rw [toZeroAtInfty_mul]
    exact S.add_mem (S.add_mem (S.mul_mem hf hg) (S.smul_mem _ hg)) (S.smul_mem _ hf)
  add_mem' := by
    intro f g hf hg
    change (f+g).toZeroAtInfty ∈ S
    rw [ContinuousMap.toZeroAtInfty_add]
    exact S.add_mem hf hg
  algebraMap_mem' c := by
    change (ContinuousMap.const (OnePoint X) c).toZeroAtInfty ∈ S
    rw [ContinuousMap.toZeroAtInfty_const]
    exact S.zero_mem
  star_mem' := by
    intro f hf
    change (star f).toZeroAtInfty ∈ S
    rw [ContinuousMap.toZeroAtInfty_star]
    exact star_mem hf

theorem toZeroAtInfty_toOnePoint (f : C₀(X,ℂ)) : f.toOnePoint.toZeroAtInfty = f := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [ContinuousMap.toZeroAtInfty_apply,ZeroAtInftyContinuousMap.toOnePoint_coe,
    ZeroAtInftyContinuousMap.toOnePoint_infty,sub_zero]

theorem toOnePoint_mem_compactificationAlgebra (S : NonUnitalStarSubalgebra ℂ C₀(X,ℂ))
    {f : C₀(X,ℂ)} (hf : f ∈ S) : f.toOnePoint ∈ compactificationAlgebra S := by
  change f.toOnePoint.toZeroAtInfty ∈ S
  rwa [toZeroAtInfty_toOnePoint]

theorem continuous_toZeroAtInfty : Continuous (ContinuousMap.toZeroAtInfty (X:=X) (R:=ℂ)) := by
  have hb (f : C(OnePoint X,ℂ)) : ‖f.toZeroAtInfty‖ ≤ 2*‖f‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖f x-f ∞‖ ≤ 2*‖f‖
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm ∞))
  exact ((ContinuousMap.toZeroAtInftyLinearMap X ℂ ℂ).mkContinuous 2 hb).continuous

variable [LocallyCompactSpace X]

theorem dense_nonunitalStarSubalgebra (S : NonUnitalStarSubalgebra ℂ C₀(X,ℂ))
    (hsep : ∀ ⦃x y : X⦄, x ≠ y → ∃ f ∈ S, (f : C₀(X,ℂ)) x ≠ f y)
    (hnz : ∀ x : X, ∃ f ∈ S, (f : C₀(X,ℂ)) x ≠ 0) : Dense (S : Set C₀(X,ℂ)) := by
  let U := compactificationAlgebra S
  have hU : U.toSubalgebra.SeparatesPoints := by
    intro x y hxy
    cases x using OnePoint.rec with
    | infty =>
      cases y using OnePoint.rec with
      | infty => exact (hxy rfl).elim
      | coe y =>
        obtain ⟨f,hf,hf'⟩ := hnz y
        exact ⟨f.toOnePoint,⟨f.toOnePoint,toOnePoint_mem_compactificationAlgebra S hf,rfl⟩,hf'.symm⟩
    | coe x =>
      cases y using OnePoint.rec with
      | infty =>
        obtain ⟨f,hf,hf'⟩ := hnz x
        exact ⟨f.toOnePoint,⟨f.toOnePoint,toOnePoint_mem_compactificationAlgebra S hf,rfl⟩,hf'⟩
      | coe y =>
        obtain ⟨f,hf,hf'⟩ := hsep (fun h => hxy (congrArg OnePoint.some h))
        exact ⟨f.toOnePoint,⟨f.toOnePoint,toOnePoint_mem_compactificationAlgebra S hf,rfl⟩,hf'⟩
  have hcl : closure (U : Set C(OnePoint X,ℂ)) = univ := by
    rw [← U.topologicalClosure_coe,ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hU]
    rfl
  intro f
  have hf : f.toOnePoint ∈ closure (U : Set C(OnePoint X,ℂ)) := hcl ▸ mem_univ _
  have he : f.toOnePoint.toZeroAtInfty ∈ closure (S : Set C₀(X,ℂ)) :=
    map_mem_closure continuous_toZeroAtInfty hf (fun _ h => h)
  rwa [toZeroAtInfty_toOnePoint] at he

end Bost.Amenable.HigsonKasparov
