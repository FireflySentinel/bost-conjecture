module

public import Bost.KK.Excision.Transport
public import Bost.KK.BottNaturalityBridge

@[expose] public noncomputable section

open ContinuousLinearMap CategoryTheory

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

def comparison : PushComparison (clifCycle (J := J)) E.diagonalCycle
    (EquivHom.id (J.suspN 8)) where
  T := E.diagonalCycle.E.hilbert.right.flip.comp E.transport
  inner x y b b' := by
    change E.diagonalCycle.E.hilbert.inner
        (E.diagonalCycle.E.hilbert.right b (E.transport x))
        (E.diagonalCycle.E.hilbert.right b' (E.transport y)) =
      star b * ((clifCycle (J := J)).E.hilbert.inner x y * b')
    exact (E.diagonalCycle.E.hilbert.inner_right_left _ _ _).trans
      (congrArg (star b * ·) ((E.diagonalCycle.E.hilbert.inner_right _ _ _).trans
        (congrArg (· * b') (E.transport_inner x y))))
  rep a x b := by
    change E.diagonalCycle.representation a
        (E.diagonalCycle.E.hilbert.right b (E.transport x)) =
      E.diagonalCycle.E.hilbert.right b
        (E.transport ((clifCycle (J := J)).representation a x))
    exact ((E.diagonalCycle.representation_star a).rightLinear _ _).trans
      (congrArg _ (E.transport_rep a x))
  grading x b := by
    change E.diagonalCycle.grading.val
        (E.diagonalCycle.E.hilbert.right b (E.transport x)) =
      E.diagonalCycle.E.hilbert.right b (E.transport ((clifCycle (J := J)).grading.val x))
    exact ((E.diagonalCycle.E.hilbert.isAdjoint_star E.diagonalCycle.grading).rightLinear _ _).trans
      (congrArg _ (E.transport_grading x))
  act k x b := by
    change E.diagonalCycle.E.act k
        (E.diagonalCycle.E.hilbert.right b (E.transport x)) =
      E.diagonalCycle.E.hilbert.right ((J.suspN 8).alg.action k b)
        (E.transport ((clifCycle (J := J)).E.act k x))
    exact (E.diagonalCycle.E.act_right _ _ _).trans (congrArg _ (E.transport_act k x))
  operator x b := by
    change E.diagonalCycle.operator.val
        (E.diagonalCycle.E.hilbert.right b (E.transport x)) =
      E.diagonalCycle.E.hilbert.right b
        (E.transport ((clifCycle (J := J)).operator.val x))
    exact ((E.diagonalCycle.E.hilbert.isAdjoint_star
      E.diagonalCycle.operator).rightLinear _ _).trans (congrArg _ (E.transport_operator x))
  rep_mem a y := by
    obtain ⟨z, hz⟩ := E.transport_range a y
    refine hz ▸ Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨b, hb⟩ := exists_right_near (J.suspN 8) E.diagonalCycle.E.hilbert
      (E.transport z) ε hε
    refine ⟨E.diagonalCycle.E.hilbert.right b (E.transport z),
      Submodule.subset_span ⟨(z, b), rfl⟩, ?_⟩
    exact (dist_eq_norm _ _).trans_lt hb

end Bost.KK.Excision.SemiSplit
