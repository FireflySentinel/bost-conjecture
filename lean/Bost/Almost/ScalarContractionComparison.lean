module

public import Bost.Lafforgue.Homotopy.Perturb
public import Bost.Almost.ScalarCovariance

@[expose] public section

noncomputable section
open Set Topology Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

private theorem scalarCompact_localized_continuous {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {len : ContinuousLength G} {E : BanachPair ℂ ℂ}
    (W : WeightedPairedCovariance (IsometricAction.trivial : IsometricAction ℂ G ℂ)
      (IsometricAction.trivial : IsometricAction ℂ G ℂ) len E)
    (hsrc : ∀ a : ℂ, W.sourceOperator a=a • operatorId E)
    {T : E.Operator} (hT : T ∈ E.compactOperators) (a : ℂ) :
    Continuous fun g : G => composeOperator (W.group.translate g T-T) (W.sourceOperator a) := by
  rw [hsrc]
  have h := W.group.continuous_translate_compact hT
  refine ((h.sub (continuous_const (y := T))).const_smul a).congr fun g => ?_
  rw [compose_smul_right,compose_id_right]
  rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {len : ContinuousLength G}
    (x : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) len)
    (hsrc : ∀ a : ℂ, x.cov.sourceOperator a=a • operatorId x.E)

variable {T : x.E.Operator}

include hsrc in
theorem scalarCompact_negligible (hT : T ∈ x.E.compactOperators) : Negligible x.cov T where
  defects := by
    constructor
    · intro a
      rw [hsrc,compose_smul_left,compose_smul_right,compose_id_left,compose_id_right,sub_self]
      exact Submodule.zero_mem _
    · intro g a
      rw [hsrc,compose_smul_right,compose_id_right]
      exact Submodule.smul_mem _ a (Submodule.sub_mem _ (x.cov.group.translate_mem_compact g hT) hT)
    · intro a
      exact scalarCompact_localized_continuous x.cov hsrc hT a
  left a := by rw [hsrc,compose_smul_right,compose_id_right]; exact Submodule.smul_mem _ a hT
  right a := by rw [hsrc,compose_smul_left,compose_id_left]; exact Submodule.smul_mem _ a hT

variable (D J : x.E.Operator) (hD : x.InD D) (hDJ : x.op=D+J)
    (hD₂ : composeOperator D D=0) (hJ₂ : composeOperator J J=0)

include hsrc hD hDJ hD₂ hJ₂ in
theorem canonicalContraction_inE : x.InE D J := by
  have hX : x.InD x.op := ⟨x.op_module,x.op_odd,x.defects⟩
  have hj : J=x.op-D := by rw [hDJ,add_sub_cancel_left]
  refine ⟨hj.symm ▸ hX.sub hD,?_⟩
  apply scalarCompact_negligible x hsrc
  have h := x.square 1
  rw [hsrc,one_smul,compose_id_right,hDJ,compose_add_left,compose_add_right,compose_add_right,hD₂,hJ₂,zero_add,add_zero] at h
  exact h

include hsrc hD hDJ hD₂ hJ₂ in
theorem canonicalContraction_compare (J' : x.E.Operator) (hJ' : x.InE D J') :
    let hs : Negligible x.cov (composeOperator D D) := hD₂.symm ▸ negligible_zero x.cov
    (x.ofE D (composeOperator J' (composeOperator D J')) hD hs (hJ'.tst hD hs) (tst_sq hD hs hJ')).toKK=x.toKK := by
  dsimp only
  let hs : Negligible x.cov (composeOperator D D) := hD₂.symm ▸ negligible_zero x.cov
  let hc := canonicalContraction_inE x hsrc D J hD hDJ hD₂ hJ₂
  have h := x.toKK_ofE_tst_eq hD hs hJ' hc
  let N := composeOperator D J + composeOperator J D - operatorId x.E
  have hN : x.E.IsModuleOperator N :=
    isModuleOperator_sub (isModuleOperator_add (compose_isModuleOperator hD.module hc.base.module)
      (compose_isModuleOperator hc.base.module hD.module)) (isModuleOperator_id x.E)
  have hJtr : composeOperator J (composeOperator D J) - J = composeOperator J N := by
    dsimp only [N]
    rw [compose_sub_right,compose_add_right,← compose_assoc J J D,hJ₂,compose_zero_left,add_zero,compose_id_right]
  exact h.trans (by
    have he : Negligible x.cov (composeOperator J (composeOperator D J)-J) := by
      rw [hJtr]
      exact negligible_compose_right x.cov hN hc.base.module hc.unit hc.base.defects
    let J₀ := composeOperator J (composeOperator D J)
    have hj : x.InE D J₀ := hc.tst hD hs
    have ht := hD.add hj.base
    have hsq : Negligible x.cov (composeOperator (D+J₀) (D+J₀)-operatorId x.E) :=
      square_negligible hs hj (tst_sq hD hs hc)
    have hu : Negligible x.cov (D+J₀-x.op) := by
      rw [hDJ,add_sub_add_left_eq_sub]
      exact he
    exact x.toKK_withOp_of_negligible ht.module ht.odd ht.defects hsq.left hu)

end Bost.Lafforgue
