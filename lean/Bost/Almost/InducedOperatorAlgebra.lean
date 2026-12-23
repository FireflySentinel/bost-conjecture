module

public import Bost.Almost.InducedCompact

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open Set Filter Topology ContinuousLinearMap
open Bost.Analytic

namespace Bost.Lafforgue.Dirac.InducedOperatorField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {B : Type*} [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B} [β.PreservesStar]
    {E : EquivariantHilbertModule β}

def identity : InducedOperatorField K E where
  operator _ := 1
  continuous_apply := continuous_snd
  normBound := 1
  normBound_nonneg := zero_le_one
  norm_le _ := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by change ‖x‖ ≤ 1*‖x‖; rw [one_mul])
  covariance _ _ _ := rfl

def add (T S : InducedOperatorField K E) : InducedOperatorField K E where
  operator g := T.operator g+S.operator g
  continuous_apply := T.continuous_apply.add S.continuous_apply
  normBound := T.normBound+S.normBound
  normBound_nonneg := add_nonneg T.normBound_nonneg S.normBound_nonneg
  norm_le g := (norm_add_le _ _).trans (add_le_add (T.norm_le g) (S.norm_le g))
  covariance g k x := by
    change T.operator (g*k) (E.act k⁻¹ x)+S.operator (g*k) (E.act k⁻¹ x) = E.act k⁻¹ (T.operator g x+S.operator g x)
    rw [T.covariance,S.covariance,map_add]

def sub (T S : InducedOperatorField K E) : InducedOperatorField K E where
  operator g := T.operator g-S.operator g
  continuous_apply := T.continuous_apply.sub S.continuous_apply
  normBound := T.normBound+S.normBound
  normBound_nonneg := add_nonneg T.normBound_nonneg S.normBound_nonneg
  norm_le g := (norm_sub_le _ _).trans (add_le_add (T.norm_le g) (S.norm_le g))
  covariance g k x := by
    change T.operator (g*k) (E.act k⁻¹ x)-S.operator (g*k) (E.act k⁻¹ x) = E.act k⁻¹ (T.operator g x-S.operator g x)
    rw [T.covariance,S.covariance,map_sub]

def mul (T S : InducedOperatorField K E) : InducedOperatorField K E where
  operator g := T.operator g * S.operator g
  continuous_apply := T.continuous_apply.comp (continuous_fst.prodMk S.continuous_apply)
  normBound := T.normBound*S.normBound
  normBound_nonneg := mul_nonneg T.normBound_nonneg S.normBound_nonneg
  norm_le g := (norm_mul_le _ _).trans (mul_le_mul (T.norm_le g) (S.norm_le g) (norm_nonneg _) T.normBound_nonneg)
  covariance g k x := by
    change T.operator (g*k) (S.operator (g*k) (E.act k⁻¹ x)) = E.act k⁻¹ (T.operator g (S.operator g x))
    rw [S.covariance,T.covariance]

omit [β.PreservesStar] in
omit [IsTopologicalGroup G] in
@[simp] theorem identity_toCLM : (identity : InducedOperatorField K E).toCLM = 1 :=
  ContinuousLinearMap.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

omit [β.PreservesStar] in
omit [IsTopologicalGroup G] in
@[simp] theorem add_toCLM (T S : InducedOperatorField K E) : (T.add S).toCLM = T.toCLM+S.toCLM :=
  ContinuousLinearMap.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

omit [β.PreservesStar] in
omit [IsTopologicalGroup G] in
@[simp] theorem sub_toCLM (T S : InducedOperatorField K E) : (T.sub S).toCLM = T.toCLM-S.toCLM :=
  ContinuousLinearMap.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

omit [β.PreservesStar] in
omit [IsTopologicalGroup G] in
@[simp] theorem mul_toCLM (T S : InducedOperatorField K E) : (T.mul S).toCLM = T.toCLM*S.toCLM :=
  ContinuousLinearMap.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

omit [IsTopologicalGroup G] [β.PreservesStar] in
theorem continuous_add (T S : InducedOperatorField K E) (hT : Continuous T.operator) (hS : Continuous S.operator) :
    Continuous (T.add S).operator := hT.add hS

omit [IsTopologicalGroup G] [β.PreservesStar] in
theorem continuous_sub (T S : InducedOperatorField K E) (hT : Continuous T.operator) (hS : Continuous S.operator) :
    Continuous (T.sub S).operator := hT.sub hS

omit [IsTopologicalGroup G] [β.PreservesStar] in
theorem continuous_mul (T S : InducedOperatorField K E) (hT : Continuous T.operator) (hS : Continuous S.operator) :
    Continuous (T.mul S).operator := hT.mul hS

def translate (T : InducedOperatorField K E) (g : G) : InducedOperatorField K E where
  operator x := T.operator (g⁻¹*x)
  continuous_apply := T.continuous_apply.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  normBound := T.normBound
  normBound_nonneg := T.normBound_nonneg
  norm_le x := T.norm_le _
  covariance x k v := by

    rw [← mul_assoc,T.covariance]

theorem translate_toCLM (T : InducedOperatorField K E) (g : G) :
    (T.translate g).toCLM = (inducedEquivariantModule K E).translateMap g T.toCLM := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro y
  simp only [toCLM_apply]
  change T.operator (g⁻¹*y) (x.val y) = T.operator (g⁻¹*y) (x.val (g⁻¹⁻¹*(g⁻¹*y)))
  rw [inv_inv,mul_inv_cancel_left]

end Bost.Lafforgue.Dirac.InducedOperatorField
