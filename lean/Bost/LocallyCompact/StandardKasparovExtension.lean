module

public import Bost.Analytic.StandardKasparovExtension
public import Bost.LocallyCompact.InternalTensorContinuity

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [CStarRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} [γ.PreservesStar]
    [γ.StronglyContinuous]
    (φ : B →⋆ₙₐ[ℂ] C) (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) (hφ₁ : φ 1 = 1)
    (he : ∀ g b, φ (β g b) = γ g (φ b)) (d : ContinuousKasparovCycle α β)

open KasparovCycle

def continuousHomomorphismCycle [β.StronglyContinuous] : ContinuousKasparovCycle β γ where
  toKasparovCycle := homomorphismCycle γ φ hφ he
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := ⟨fun x => by
    let y : C := x
    exact IsometricAction.StronglyContinuous.continuous_orbit (α := γ) y⟩
  continuous_equivariance_defect a := by
    let c := homomorphismCycle γ φ hφ he
    change Continuous fun g : G => (c.E.translateMap g 0 - 0) * c.representation a
    simp only [map_zero, sub_zero, zero_mul]
    exact continuous_const

def extendScalarsContinuous : ContinuousKasparovCycle α γ where
  toKasparovCycle := extendScalarsCycle φ hφ hφ₁ he d.toKasparovCycle
  continuous_domain := d.continuous_domain
  continuous_codomain := inferInstance
  continuous_module := by
    let c := homomorphismCycle γ φ hφ he
    let u := extension_representation_one φ hφ hφ₁ he
    letI : β.StronglyContinuous := d.continuous_codomain
    letI : c.E.StronglyContinuous := (continuousHomomorphismCycle φ hφ he).continuous_module
    letI : d.E.StronglyContinuous := d.continuous_module
    exact c.equivariantInternalTensor_stronglyContinuous u d.E
  continuous_equivariance_defect a := by
    let c := homomorphismCycle γ φ hφ he
    let u := extension_representation_one φ hφ hφ₁ he
    let R : d.E.hilbert.adjointable := ⟨d.representation a, d.representation (star a), d.representation_star a⟩
    let L (g : G) := (d.E.translate g d.operator - d.operator) * R
    have hL : Continuous L := by
      have h : Continuous (fun g => (L g).val) := d.continuous_equivariance_defect a
      exact h.subtype_mk (fun g => (L g).property)
    refine ((c.completedAmplificationCLM u d.E.hilbert).continuous.comp hL).congr (fun g => ?_)
    exact (extendScalarsCycle_equivariance_defect φ hφ hφ₁ he d.toKasparovCycle g a).symm

end Bost.Analytic.ContinuousKasparovCycle
