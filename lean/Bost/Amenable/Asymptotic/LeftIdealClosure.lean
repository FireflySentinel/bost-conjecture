module

public import Bost.Analytic.KasparovAnnihilatorIdeal

@[expose] public section

noncomputable section
open Set

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {A D : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra D] (φ : A →⋆ₙₐ[ℂ] D)
  (J : ClosedStarIdeal D)

def leftIdealClosure : ClosedRightIdeal D where
  submodule := (Submodule.span ℂ
    (range (fun p : A × D => φ p.1 * p.2) ∪ (J.ideal : Set D))).topologicalClosure
  isClosed := Submodule.isClosed_topologicalClosure _
  mul_mem_right {x} hx y := by
    let V := (Submodule.span ℂ
      (range (fun p : A × D => φ p.1 * p.2) ∪ (J.ideal : Set D))).topologicalClosure
    let R : D →L[ℂ] D := (ContinuousLinearMap.mul ℂ D).flip y
    have h : (Submodule.span ℂ (range (fun p : A × D => φ p.1 * p.2) ∪ (J.ideal : Set D))) ≤
        V.comap R.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro z (⟨⟨a, d⟩, rfl⟩ | hz)
      · refine Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨(a, d * y), ?_⟩))
        exact (mul_assoc _ _ _).symm
      · exact Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inr (J.ideal.mul_mem_right _ _ hz)))
    exact Submodule.topologicalClosure_minimal _ h
      ((Submodule.isClosed_topologicalClosure _).preimage R.continuous) hx

theorem mul_mem_leftIdealClosure (a : A) (d : D) :
    φ a * d ∈ (leftIdealClosure φ J).submodule :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨(a, d), rfl⟩))

theorem mem_leftIdealClosure_of_mem {x : D} (hx : x ∈ J.ideal) :
    x ∈ (leftIdealClosure φ J).submodule :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr hx))

theorem normalizes_leftIdealClosure {r : D}
    (hr : ∀ a, r * φ a ∈ (leftIdealClosure φ J).submodule) :
    (leftIdealClosure φ J).Normalizes r := by
  intro y hy
  have h : (Submodule.span ℂ (range (fun p : A × D => φ p.1 * p.2) ∪ (J.ideal : Set D))) ≤
      (leftIdealClosure φ J).submodule.comap (ContinuousLinearMap.mul ℂ D r).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro z (⟨⟨a, d⟩, rfl⟩ | hz)
    · change r * (φ a * d) ∈ (leftIdealClosure φ J).submodule
      rw [← mul_assoc]
      exact (leftIdealClosure φ J).mul_mem_right (hr a) d
    · exact mem_leftIdealClosure_of_mem φ J (J.ideal.mul_mem_left _ _ hz)
  exact Submodule.topologicalClosure_minimal _ h
    ((leftIdealClosure φ J).isClosed.preimage (ContinuousLinearMap.mul ℂ D r).continuous) hy

theorem mul_mem_of_star_mem_leftIdealClosure (hJ : ∀ (c : ℂ) x, x ∈ J.ideal → c • x ∈ J.ideal)
    (s x : D) (hs : ∀ a, φ a * s ∈ J.ideal) (hx : star x ∈ (leftIdealClosure φ J).submodule) :
    x * s ∈ J.ideal := by
  let V : Submodule ℂ D :=
    { carrier := {y | star y * s ∈ J.ideal}
      add_mem' := fun {y z} hy hz => by
        change star (y + z) * s ∈ J.ideal
        rw [star_add, add_mul]
        exact J.ideal.add_mem hy hz
      zero_mem' := by
        change star (0 : D) * s ∈ J.ideal
        rw [star_zero, zero_mul]
        exact J.ideal.zero_mem
      smul_mem' := fun c y hy => by
        change star (c • y) * s ∈ J.ideal
        rw [star_smul, smul_mul_assoc]
        exact hJ _ _ hy }
  have hV : IsClosed (V : Set D) := J.isClosed.preimage (continuous_star.mul continuous_const)
  have h : (Submodule.span ℂ (range (fun p : A × D => φ p.1 * p.2) ∪ (J.ideal : Set D))) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro z (⟨⟨a, d⟩, rfl⟩ | hz)
    · change star (φ a * d) * s ∈ J.ideal
      rw [star_mul, ← map_star, mul_assoc]
      exact J.ideal.mul_mem_left _ _ (hs _)
    · exact J.ideal.mul_mem_right _ _ (J.star_mem hz)
  have := Submodule.topologicalClosure_minimal _ h hV hx
  change star (star x) * s ∈ J.ideal at this
  rwa [star_star] at this

end Bost.Asymptotic
