module

public import Bost.Lafforgue.Homotopy.Path
public import Bost.Almost.ScalarCovariance

@[expose] public section

noncomputable section
open Set Topology Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped unitInterval

namespace Bost.Lafforgue

variable {G : Type} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    (x : BanachCycle (IsometricAction.trivial : IsometricAction ℂ G ℂ) (IsometricAction.trivial : IsometricAction ℂ G ℂ) L)
    (hsrc : ∀ a : ℂ, x.cov.sourceOperator a=a • operatorId x.E)
    (T : C(I,x.E.Operator)) (hTm : ∀ t, x.E.IsModuleOperator (T t))
    (hodd : ∀ t, composeOperator x.grading (T t)= -composeOperator (T t) x.grading)
    (hK : ∀ t g, x.cov.group.translate g (T t)-T t ∈ x.E.compactOperators)
    (hC : Continuous fun z : G × I => x.cov.group.translate z.1 (T z.2)-T z.2)
    (hSq : ∀ t, composeOperator (T t) (T t)-operatorId x.E ∈ x.E.compactOperators)

def scalarOpPath : x.OpPath where
  op := T
  module := hTm
  odd := hodd
  commutator t a := by rw [hsrc,compose_smul_right,compose_smul_left,compose_id_right,compose_id_left,sub_self]; exact Submodule.zero_mem _
  conj t g a := by rw [hsrc,compose_smul_right,compose_id_right]; exact x.E.compactOperators.smul_mem a (hK t g)
  conj_continuous a := by
    refine (hC.const_smul a).congr fun z => ?_
    change a • (x.cov.group.translate z.1 (T z.2)-T z.2) = composeOperator (x.cov.group.translate z.1 (T z.2)-T z.2) (x.cov.sourceOperator a)
    rw [hsrc,compose_smul_right,compose_id_right]
  square t a := by rw [hsrc,compose_smul_right,compose_id_right]; exact x.E.compactOperators.smul_mem a (hSq t)

end Bost.Lafforgue
