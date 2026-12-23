module

public import Bost.KK.Gluing.CycleMap

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

open CategoryTheory

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D L : Obj.{u} 𝕜 G}

variable {x : A.Cycle B} {y : A.Cycle C} {z : A.Cycle D}
  {f : EquivHom B C} {g : EquivHom C D}

namespace CycleMap

variable (F : CycleMap f x y)

theorem product (h : F.Full) (hx : star x.operator = x.operator) (hy : star y.operator = y.operator) :
    KasparovCycle.IsKasparovProduct x.toKasparovCycle (selfHomCycle f).toKasparovCycle
      y.toKasparovCycle := by
  let w := F.witness h
  refine ⟨hx, star_zero _, hy, w.T, w.inner, w.dense, w.rep, w.grading, w.act, fun e => ?_,
    y.operator, w.operator, fun a => ⟨0,Submodule.zero_mem _,fun v => ?_⟩⟩
  · have he : y.operator.val.comp (w.T (x.grading.val e)) =
        y.E.hilbert.right.flip (y.operator.val (F.map (x.grading.val e))) :=
      ContinuousLinearMap.ext fun c =>
        (y.E.hilbert.isAdjoint_star y.operator).rightLinear (F.map (x.grading.val e)) c
    change (w.T e).comp (0 : C.alg.carrier →L[𝕜] C.alg.carrier) -
      y.operator.val.comp (w.T (x.grading.val e)) ∈
      (selfHilbertModule (𝕜 := 𝕜) (B := C.alg.carrier)).mixedCompactOperators y.E.hilbert
    rw [ContinuousLinearMap.comp_zero,zero_sub,he]
    exact Submodule.neg_mem _ (KasparovCycle.right_mem_mixedCompact y.toKasparovCycle _)
  · let u := y.representation (star a) v
    let t := y.operator.val u
    let r : 𝕜 := (Real.sqrt 2 : ℝ)
    have hr : star r * r = 2 := by
      simp only [r, RCLike.star_def, RCLike.conj_ofReal]
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt zero_le_two, RCLike.ofReal_ofNat]
    obtain ⟨c,hc⟩ := y.E.hilbert.inner_positive (r • t)
    refine ⟨c, ?_⟩
    have h₁ := y.representation_star (star a) v (y.operator.val t + y.operator.val t)
    rw [star_star] at h₁
    have h₂ := y.E.hilbert.isAdjoint_star y.operator u t
    rw [hy] at h₂
    change y.E.hilbert.inner v
      (y.representation a (y.operator.val t + y.operator.val t) + 0) = _
    rw [add_zero, ← h₁, ← hc, y.E.hilbert.inner_smul_left, y.E.hilbert.inner_smul,
      smul_smul,hr,two_smul,y.E.hilbert.inner_add]
    exact congrArg₂ (· + ·) h₂.symm h₂.symm

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem class_eq (h : F.Full) (hx : star x.operator = x.operator) (hy : star y.operator = y.operator) :
    cls x ≫ ofHom f = cls y := by
  rw [ofHom_eq_cls_selfHomCycle]
  exact comp_eq_of_isKasparovProduct _ _ _ (F.product h hx hy)

end CycleMap
end Bost.KK.Gluing
