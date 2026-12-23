module

public import Bost.Criterion.Gamma.DescentData

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {D : Obj.{u} ℂ G} {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

namespace CentralAction

variable (β : CentralAction D Y)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem eq_of_forall_mul_left {a b : D.alg.carrier} (h : ∀ z, z * a = z * b) : a = b := by
  have h0 := h (star (a - b))
  rw [← sub_eq_zero, ← mul_sub] at h0
  exact sub_eq_zero.mp (star_mul_self_eq_zero.mp h0)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem hom_mul (f : C₀(Y,ℂ)) (x y : D.alg.carrier) : (β.hom f).fst (x * y) = (β.hom f).fst x * y := by
  apply eq_of_forall_mul_left
  intro z
  rw [← (β.hom f).central, ← mul_assoc, ← mul_assoc, (β.hom f).central]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem mul_hom (f : C₀(Y,ℂ)) (x d : D.alg.carrier) : x * (β.hom f).fst d = (β.hom f).fst (x * d) := by
  rw [← (β.hom f).central, ← β.central, β.hom_mul]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem star_hom (f : C₀(Y,ℂ)) (d : D.alg.carrier) :
    star ((β.hom f).fst d) = (β.hom (star f)).fst (star d) := by
  rw [show β.hom (star f) = star (β.hom f) from map_star β.hom f, DoubleCentralizer.star_fst,
    star_star, ← β.central]

def supportSet (U : SubMulAction G Y) : Set D.alg.carrier :=
  {x | ∃ f : C₀(Y,ℂ), (∀ y ∉ U, f y = 0) ∧ ∃ d, (β.hom f).fst d = x}

def localSupport (U : SubMulAction G Y) : NonUnitalStarSubalgebra ℂ D.alg.carrier where
  toSubmodule := Submodule.span ℂ (β.supportSet U)
  mul_mem' := by
    intro a b _ hb
    change b ∈ Submodule.span ℂ (β.supportSet U) at hb
    change a * b ∈ Submodule.span ℂ (β.supportSet U)
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, d, rfl⟩ := hx
      exact Submodule.subset_span ⟨f, hf, _, (β.mul_hom f a d).symm⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  star_mem' := by
    intro a ha
    change a ∈ Submodule.span ℂ (β.supportSet U) at ha
    change star a ∈ Submodule.span ℂ (β.supportSet U)
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, d, rfl⟩ := hx
      exact Submodule.subset_span ⟨star f, fun y hy => by simp [hf y hy], _, (β.star_hom f d).symm⟩
    | zero => rw [star_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

end CentralAction

end Bost.Criterion.Gamma
