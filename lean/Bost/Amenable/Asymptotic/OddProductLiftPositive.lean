module

public import Bost.Amenable.Asymptotic.OddProductCoefficients
public import Bost.Amenable.Asymptotic.OddProductCycle

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance oddLiftPositiveCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem mem_compact_of_sum {C : Type*} [NonUnitalCStarAlgebra C] (M : HilbertModule ℂ C)
    (a s t : M.adjointable) (h1 : (a - s).val ∈ M.compactOperators)
    (h2 : (s - t).val ∈ M.compactOperators) : a.val - t.val ∈ M.compactOperators := by
  have h3 : (a - s).val + (s - t).val ∈ M.compactOperators := M.compactOperators.add_mem h1 h2
  have e : (a - s).val + (s - t).val = a.val - t.val := by
    change (a.val - s.val) + (s.val - t.val) = a.val - t.val
    exact sub_add_sub_cancel _ _ _
  rwa [e] at h3

theorem isPositive_lift (e : E.suspension.suspension.module.hilbert.adjointable) :
    KasparovCycle.IsPositiveOperator (M := cliffordModule E)
      ((cliffordSlots E).lift (star e * e)).val := fun v => by
  obtain ⟨w, hw⟩ := (cliffordModule E).inner_positive (((cliffordSlots E).lift e).val v)
  refine ⟨w, ?_⟩
  rw [← hw]
  have h0 : (cliffordModule E).IsAdjoint ((cliffordSlots E).lift e).val
      ((cliffordSlots E).matMap (Matrix.diagonal fun _ => e).conjTranspose) :=
    (cliffordSlots E).matMap_isAdjoint (Matrix.diagonal fun _ => e)
  have h1 : ((cliffordSlots E).lift (star e * e)).val v =
      (cliffordSlots E).matMap (Matrix.diagonal fun _ => e).conjTranspose
        (((cliffordSlots E).lift e).val v) := by
    rw [map_mul]
    have h2 : ((cliffordSlots E).lift (star e)).val =
        (cliffordSlots E).matMap (Matrix.diagonal fun _ => e).conjTranspose := by
      rw [Matrix.diagonal_conjTranspose]
      rfl
    rw [← h2]
    rfl
  rw [h1]
  exact (h0 _ _).symm

theorem lift_anticommutator_mem (α : E.suspension.suspension.module.hilbert.adjointable)
    (hα : ∃ b, α = star b * b)
    (X Y L : Fin 4 → E.suspension.suspension.module.hilbert.adjointable)
    (hX : OddProductCoefficients E α X Y L) :
    ∃ e : E.suspension.suspension.module.hilbert.adjointable,
      (((cliffordSlots E).clifford L * (cliffordSlots E).clifford X +
        (cliffordSlots E).clifford X * (cliffordSlots E).clifford L).val -
          ((cliffordSlots E).lift (star e * e)).val) ∈ (cliffordModule E).compactOperators := by
  obtain ⟨αs, hαs⟩ := hα
  let c : ℂ := (Real.sqrt 2 : ℝ)
  have hc : star c * c = 2 := by
    have h0 : star c = c := Complex.conj_ofReal _
    rw [h0, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
  have hd : star (c • αs) * (c • αs) = α + α := by
    rw [star_smul, smul_mul_smul_comm, hc, ← hαs, two_smul]
  refine ⟨c • αs, ?_⟩
  rw [hd]
  have h1 := (cliffordSlots E).clifford_anticommutator_mem L X hX.lift_commute
  have h2 := (cliffordSlots E).lift_mem_compact hX.lift_positive
  rw [map_sub] at h2
  exact mem_compact_of_sum (cliffordModule E) _ _ _ h1 h2

theorem target_anticommutator_mem (α : E.suspension.suspension.module.hilbert.adjointable)
    (X Y L : Fin 4 → E.suspension.suspension.module.hilbert.adjointable)
    (hX : OddProductCoefficients E α X Y L) :
    ∃ e : E.suspension.suspension.module.hilbert.adjointable,
      (((cliffordSlots E).clifford X * (cliffordSlots E).clifford Y +
        (cliffordSlots E).clifford Y * (cliffordSlots E).clifford X).val -
          ((cliffordSlots E).lift (star e * e)).val) ∈ (cliffordModule E).compactOperators := by
  obtain ⟨d, hd⟩ := hX.target_positive
  refine ⟨d, ?_⟩
  have h1 := (cliffordSlots E).clifford_anticommutator_mem X Y hX.target_commute
  have h2 := (cliffordSlots E).lift_mem_compact hd
  rw [map_sub] at h2
  exact mem_compact_of_sum (cliffordModule E) _ _ _ h1 h2

end Bost.Asymptotic
