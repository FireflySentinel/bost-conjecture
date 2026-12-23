module

public import Bost.KK.BottProductCreationDensity
public import Bost.KK.BottProductCreationProperties
public import Bost.KK.BottDirac.CoefficientRep

@[expose] public noncomputable section

open ContinuousLinearMap Set TopologicalSpace
open scoped ZeroAtInfty InnerProductSpace BoundedContinuousFunction Matrix.Norms.L2Operator

namespace Bost.KK.BottProduct

open Analytic Statement Criterion.Universal Suspension BottClifford BottDirac BottOscillator
open BottTensor BottConnection

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)


local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 Spin
local notation "D" => HS 𝕜
local notation "K" => ActualSpace 𝕜
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "L" => HilbertTensor.hilb M H
local notation "N" => HilbertTensor.hilb M D
local notation "P" => HilbertTensor.hilb M K
local notation "B" => C₀(openCube 8,A)
local notation "W" => C₀(openCube 8,HilbertModule.V L)
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

theorem sectionRep_mul (f g : B) : sectionRep X (f*g) = sectionRep X f * sectionRep X g := by
  have h : chartCLM X (f*g) = chartCLM X f * chartCLM X g := by ext t; rfl
  simp only [sectionRep,comp_apply,h,coefficientRepCLM_mul]

theorem sectionRep_adjoint (f : B) : (N).IsAdjoint (sectionRep X f) (sectionRep X (star f)) := by
  have h : chartCLM X (star f) = star (chartCLM X f) := by ext t; rfl
  simp only [sectionRep,comp_apply,h]
  exact coefficientRepCLM_adjoint A (chartCLM X f)

theorem creation_inner (e f : W) (x y : (N).V) :
    (P).inner (creation X e x) (creation X f y) =
      (N).inner x (sectionRep X (inner0 L (openCube 8) e f) y) := by
  rw [creation_apply,creation_apply,section_inner_coord,map_sum,sum_apply]
  let a := fun i : Spin => spinInjectAmp X i (sectionRep X (sectionCoord X i e) x)
  let b := fun i : Spin => spinInjectAmp X i (sectionRep X (sectionCoord X i f) y)
  change (P).inner (∑ i, a i) (∑ j, b j) =
    (N).inner x (∑ i, sectionRep X (star (sectionCoord X i e) * sectionCoord X i f) y)
  calc
    _ = ∑ i : Spin, ∑ j : Spin, (P).inner (a i) (b j) := by
      rw [← (P).inner_star]
      change star ((P).innerCLM (∑ j, b j) (∑ i, a i)) = _
      rw [map_sum,star_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (P).innerCLM (∑ j, b j) (a i) = (P).inner (∑ j, b j) (a i) from rfl,(P).inner_star]
      change (P).innerCLM (a i) (∑ j, b j) = _
      rw [map_sum]
      rfl
    _ = ∑ i : Spin, (N).inner (sectionRep X (sectionCoord X i e) x)
        (sectionRep X (sectionCoord X i f) y) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [a,b,spinInjectAmp_orthogonal]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    _ = _ := by
      change _ = (N).innerCLM x (∑ i : Spin, sectionRep X (star (sectionCoord X i e) * sectionCoord X i f) y)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [sectionRep_mul]
      exact sectionRep_adjoint X (sectionCoord X i e) x (sectionRep X (sectionCoord X i f) y)

end Bost.KK.BottProduct
