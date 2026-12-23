module

public import Bost.Amenable.Asymptotic.OddProductTarget
public import Bost.Analytic.HilbertModule

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B : Obj.{u} ℂ G}
  (E : HilbertObj B) (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F)

local instance oddTransferCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem targetCycle_hilbert :
    (targetCycle E F h).toKasparovCycle.E.hilbert = cliffordModule E := rfl

theorem targetCycle_representation_scalar
    (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    (targetCycle E F h).toKasparovCycle.representation a =
      (Obj.unitDown (G := G) a : ℂ) •
        ContinuousLinearMap.id ℂ (targetCycle E F h).toKasparovCycle.E.hilbert.V :=
  ContinuousLinearMap.ext fun z => targetCycle_representation E F h a z

theorem targetCycle_positive (S P : (cliffordModule E).V →L[ℂ] (cliffordModule E).V)
    (hP : KasparovCycle.IsPositiveOperator (M := cliffordModule E) P)
    (hS : S - P ∈ (cliffordModule E).compactOperators)
    (a : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier) :
    ∃ k : (cliffordModule E).V →L[ℂ] (cliffordModule E).V,
      k ∈ (cliffordModule E).compactOperators ∧
      KasparovCycle.IsPositiveOperator (M := cliffordModule E)
        ((show (cliffordModule E).V →L[ℂ] (cliffordModule E).V from
            (targetCycle E F h).representation a) * S *
          (show (cliffordModule E).V →L[ℂ] (cliffordModule E).V from
            (targetCycle E F h).representation (star a)) + k) := by
  let c : ℂ := Obj.unitDown (G := G) a
  let R : (cliffordModule E).V →L[ℂ] (cliffordModule E).V :=
    c • ContinuousLinearMap.id ℂ (cliffordModule E).V
  let R' : (cliffordModule E).V →L[ℂ] (cliffordModule E).V :=
    star c • ContinuousLinearMap.id ℂ (cliffordModule E).V
  have hR : (show (cliffordModule E).V →L[ℂ] (cliffordModule E).V from
      (targetCycle E F h).representation a) = R :=
    ContinuousLinearMap.ext fun z => targetCycle_representation E F h a z
  have hR' : (show (cliffordModule E).V →L[ℂ] (cliffordModule E).V from
      (targetCycle E F h).representation (star a)) = R' :=
    ContinuousLinearMap.ext fun z => (targetCycle_representation E F h (star a) z).trans
      (congrArg (fun w : ℂ => w • z) (map_star (Obj.unitDown (G := G)) a))
  refine ⟨R * (P - S) * R', ?_, ?_⟩
  · have h0 : P - S ∈ (cliffordModule E).compactOperators := by
      rw [← neg_sub]
      exact (cliffordModule E).compactOperators.neg_mem hS
    have e : R * (P - S) * R' = (c * star c) • (P - S) := by
      refine ContinuousLinearMap.ext fun z => ?_
      change c • (P - S) (star c • z) = (c * star c) • (P - S) z
      rw [map_smul, smul_smul]
    rw [e]
    exact (cliffordModule E).compactOperators.smul_mem _ h0
  · have e : R * S * R' + R * (P - S) * R' = R * P * R' := by
      rw [mul_sub, sub_mul, add_sub_cancel]
    rw [hR, hR', e]
    intro v
    obtain ⟨w, hw⟩ := hP (star c • v)
    refine ⟨w, ?_⟩
    rw [← hw]
    change (cliffordModule E).inner v (c • P (star c • v)) =
      (cliffordModule E).inner (star c • v) (P (star c • v))
    rw [(cliffordModule E).inner_smul, (cliffordModule E).inner_smul_left, star_star]

end Bost.Asymptotic
