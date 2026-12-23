module

public import Bost.KK.Orbit.CompactCorrespondenceBase

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap

namespace Bost.KK.Orbit

open Analytic Statement Associativity Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] ProductWith

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : Obj.{u} 𝕜 G} (c : X.Cycle Y) (d : Y.Cycle Z) (e : X.Cycle Z)

local instance compactCorrProdYReal : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance compactCorrProdZReal : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩

variable {T : c.E.hilbert.V →L[𝕜] d.E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hT : ProductWith c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle T)

local notation "N" => d.E.hilbert
local notation "P" => e.E.hilbert
local notation "M₀" => c.E.hilbert
local notation "amp" => ampHom (And.left hT) (And.left (And.right hT))

include hT in
theorem compactCorr_odd (hdg : d.grading = 1) :
    e.grading * (amp c.operator) = -((amp c.operator) * e.grading) := by
  have h := congrArg (amp) c.operator_odd
  simpa only [map_mul,map_neg,compactCorr_amp_grade c d e hT hdg] using h

include hT in
theorem compactCorr_commutator (hd : ∀ b, d.representation b ∈ (N).compactOperators)
    (a : X.alg.carrier) :
    (amp c.operator).val * e.representation a - e.representation a * (amp c.operator).val ∈ (P).compactOperators := by
  have h := compact_amp_of_compact_rep c d e hT hd
      (c.operator * repAdj c.toKasparovCycle a - repAdj c.toKasparovCycle a * c.operator)
      (c.compact_commutator a)
  let F := (amp)
  let R := repAdj c.toKasparovCycle a
  let S := repAdj e.toKasparovCycle a
  have hR : F R = S := compactCorr_amp_rep c d e hT a
  have he : F (c.operator * R - R * c.operator) = F c.operator * S - S * F c.operator :=
    calc
      _ = F (c.operator * R) - F (R * c.operator) := map_sub F _ _
      _ = F c.operator * F R - F R * F c.operator := congrArg₂ (· - ·) (map_mul F _ _) (map_mul F _ _)
      _ = _ := congrArg (fun x => F c.operator * x - x * F c.operator) hR
  have he' : (amp (c.operator * repAdj c.toKasparovCycle a - repAdj c.toKasparovCycle a * c.operator)).val =
      (amp c.operator).val * e.representation a - e.representation a * (amp c.operator).val := congrArg Subtype.val he
  exact he' ▸ h

include hT in
theorem compactCorr_square (hd : ∀ b, d.representation b ∈ (N).compactOperators)
    (a : X.alg.carrier) :
    ((amp c.operator).val * (amp c.operator).val - 1) * e.representation a ∈ (P).compactOperators := by
  have h := compact_amp_of_compact_rep c d e hT hd
      ((c.operator * c.operator - 1) * repAdj c.toKasparovCycle a) (c.compact_square a)
  let F := (amp)
  let R := repAdj c.toKasparovCycle a
  let S := repAdj e.toKasparovCycle a
  have hR : F R = S := compactCorr_amp_rep c d e hT a
  have he : F ((c.operator * c.operator - 1) * R) = (F c.operator * F c.operator - 1) * S :=
    calc
      _ = F (c.operator * c.operator - 1) * F R := map_mul F _ _
      _ = (F (c.operator * c.operator) - F 1) * F R := congrArg (fun x => x * F R) (map_sub F _ _)
      _ = _ := congrArg₂ (· * ·) (congrArg₂ (· - ·) (map_mul F _ _) (map_one F)) hR
  have he' : (amp ((c.operator * c.operator - 1) * repAdj c.toKasparovCycle a)).val =
      ((amp c.operator).val * (amp c.operator).val - 1) * e.representation a := congrArg Subtype.val he
  exact he' ▸ h

include hT in
theorem compactCorr_star (hc : star c.operator = c.operator) : star (amp c.operator) = amp c.operator := by
  rw [← map_star,hc]

include hT in
theorem compactCorr_equivariance (hd : ∀ b, d.representation b ∈ (N).compactOperators)
    (g : G) (a : X.alg.carrier) :
      (e.E.translateMap g (amp c.operator).val - (amp c.operator).val) * e.representation a ∈ (P).compactOperators :=
  compactCorr_amp_defect c d e hT a g ▸
    compact_amp_of_compact_rep c d e hT hd _ (c.compact_equivariance g a)

include hT in
theorem compactCorr_admissible (hc : star c.operator = c.operator) (hdg : d.grading = 1)
    (hd : ∀ b, d.representation b ∈ (N).compactOperators) :
    e.toKasparovCycle.admissibleOperator (amp c.operator) := by
  refine ⟨compactCorr_odd c d e hT hdg, compactCorr_commutator c d e hT hd,
    compactCorr_square c d e hT hd, fun a => ?_, compactCorr_equivariance c d e hT hd⟩
  rw [compactCorr_star c d e hT hc, sub_self, zero_mul]
  exact (P).compactOperators.zero_mem

include hT in
theorem compactCorr_continuous_defect (a : X.alg.carrier) :
    Continuous fun g : G => (e.E.translateMap g (amp c.operator).val - (amp c.operator).val) * e.representation a := by
  let L (g : G) : (M₀).adjointable := (c.E.translate g c.operator - c.operator) * repAdj c.toKasparovCycle a
  have hL : Continuous L := Continuous.subtype_mk (c.continuous_equivariance_defect a) _
  exact (continuous_subtype_val.comp ((ampHom_continuous hT.1 hT.2.1).comp hL)).congr
    (fun g => compactCorr_amp_defect c d e hT a g)

def compactCorrProduct (hc : star c.operator = c.operator) (hdg : d.grading = 1)
    (hd : ∀ b, d.representation b ∈ (N).compactOperators) : X.Cycle Z :=
  withOperator e ⟨amp c.operator, compactCorr_admissible c d e hT hc hdg hd⟩
    (compactCorr_continuous_defect c d e hT)

include hT in
theorem compactCorr_positive : PositiveAnticommutator e e.operator.val (amp c.operator).val := by
  obtain ⟨Q,hQ,hpos⟩ := hT.2.2.2.2.2.2
  have hEq : Q = amp c.operator := by
    apply Subtype.ext
    apply amp_ext hT.2.1
    intro x y
    rw [hQ, ampHom_apply]
  have hEq' : Q.val = (amp c.operator).val := congrArg Subtype.val hEq
  intro a
  obtain ⟨k,hk,hkpos⟩ := hpos a
  refine ⟨k,hk,?_⟩
  rw [hEq',add_comm ((amp c.operator).val * e.operator.val)] at hkpos
  exact hkpos

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local instance compactCorrProdXReal : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩

include hT in
theorem compactCorrProduct_cls (hc : star c.operator = c.operator) (he : star e.operator = e.operator)
    (hdg : d.grading = 1) (hd : ∀ b, d.representation b ∈ (N).compactOperators) :
    cls (compactCorrProduct c d e hT hc hdg hd) = cls e := by
  let F : e.toKasparovCycle.Operator := ⟨amp c.operator,compactCorr_admissible c d e hT hc hdg hd⟩
  have hF : star F.val = F.val := compactCorr_star c d e hT hc
  have hpos : PositiveAnticommutator e e.operator.val F.val.val := compactCorr_positive c d e hT
  have hEq := cl_eq_of_positiveAnticommutator e he F (compactCorr_continuous_defect c d e hT) hF hpos
  exact hEq.symm

end Bost.KK.Orbit
