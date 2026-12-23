module

public import Bost.Analytic.KasparovAnnihilatorIdeal

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic ContinuousLinearMap

variable {D X : Type*} [CStarAlgebra D] (T : X → D)

def creationSpan : Submodule ℂ D := Submodule.span ℂ (Set.range fun p : X × D => T p.1*p.2)

private theorem creationSpan_mul_right {y : D} (hy : y ∈ creationSpan T) (z : D) :
    y*z ∈ creationSpan T := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i,a⟩,rfl⟩ := hy
    rw [mul_assoc]
    exact Submodule.subset_span ⟨(i,a*z),rfl⟩
  | zero => rw [zero_mul]; exact (creationSpan T).zero_mem
  | add a b ha hb hA hB => rw [add_mul]; exact (creationSpan T).add_mem hA hB
  | smul a y hy hY => rw [smul_mul_assoc]; exact (creationSpan T).smul_mem _ hY

def creationRightIdeal : ClosedRightIdeal D where
  submodule := (creationSpan T).topologicalClosure
  isClosed := Submodule.isClosed_topologicalClosure _
  mul_mem_right {y} hy z := by
    let L := (ContinuousLinearMap.mul ℂ D).flip z
    refine closure_minimal (fun w hw => ?_)
      ((Submodule.isClosed_topologicalClosure (creationSpan T)).preimage L.continuous) hy
    exact Submodule.le_topologicalClosure _ (creationSpan_mul_right T hw z)

theorem mem_creationRightIdeal (i : X) : T i ∈ (creationRightIdeal T).submodule := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨(i,1),mul_one _⟩

theorem creationRightIdeal_le (J : ClosedRightIdeal D) (h : ∀ i, T i ∈ J.submodule) :
    (creationRightIdeal T).submodule ≤ J.submodule := by
  have hSpan : creationSpan T ≤ J.submodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,z⟩,rfl⟩
    exact J.mul_mem_right (h i) z
  exact closure_minimal hSpan J.isClosed

theorem creationRightIdeal_normalizes {a : D} (h : ∀ i, a*T i ∈ (creationRightIdeal T).submodule) :
    (creationRightIdeal T).Normalizes a := by
  intro y hy
  let L := ContinuousLinearMap.mul ℂ D a
  have hS : creationSpan T ≤ (creationRightIdeal T).submodule.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,z⟩,rfl⟩
    change a*(T i*z) ∈ (creationRightIdeal T).submodule
    rw [← mul_assoc]
    exact (creationRightIdeal T).mul_mem_right (h i) z
  exact closure_minimal hS ((creationRightIdeal T).isClosed.preimage L.continuous) hy

theorem creationRightIdeal_mem_normalizer {a : D}
    (h : ∀ i, a*T i ∈ (creationRightIdeal T).submodule)
    (hs : ∀ i, star a*T i ∈ (creationRightIdeal T).submodule) :
    a ∈ (creationRightIdeal T).normalizer :=
  ⟨creationRightIdeal_normalizes T h,creationRightIdeal_normalizes T hs⟩

theorem creationRightIdeal_annihilated {a : D} (h : ∀ i, a*T i=0)
    {y : D} (hy : y ∈ (creationRightIdeal T).submodule) : a*y=0 := by
  let L := ContinuousLinearMap.mul ℂ D a
  have hClosed : IsClosed ((L.toLinearMap).ker : Set D) := isClosed_singleton.preimage L.continuous
  refine closure_minimal (Submodule.span_le.mpr ?_) hClosed hy
  rintro _ ⟨⟨i,z⟩,rfl⟩
  change a*(T i*z)=0
  rw [← mul_assoc,h,zero_mul]

theorem creationRightIdeal_map {a : D →⋆ₐ[ℂ] D} (h : ∀ i, a (T i) ∈ (creationRightIdeal T).submodule)
    {y : D} (hy : y ∈ (creationRightIdeal T).submodule) : a y ∈ (creationRightIdeal T).submodule :=
  creationRightIdeal_le T ((creationRightIdeal T).comap a) h hy

end Bost.KK.Associativity
