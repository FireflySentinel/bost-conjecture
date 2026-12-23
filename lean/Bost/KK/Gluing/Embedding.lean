module

public import Bost.KK.Gluing.Product

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D L : Obj.{u} 𝕜 G}

variable {x : A.Cycle B} {y : A.Cycle C} {z : A.Cycle D}
  {f : EquivHom B C} {g : EquivHom C D}

variable (M : HilbertModule.{_,_,u} 𝕜 C.alg.carrier)

def creation : M.V →ₗᵢ[𝕜] (C.alg.carrier →L[𝕜] M.V) where
  toLinearMap := M.right.flip.toLinearMap
  norm_map' e := by
    change ‖M.right.flip e‖ = ‖e‖
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) (fun c =>
      (M.right_bound c e).trans_eq (mul_comm _ _))) ?_
    by_cases he : e = 0
    · rw [he,norm_zero]; exact norm_nonneg _
    let d := M.inner e e
    have hd : 0 < ‖d‖ := by
      change 0 < ‖M.inner e e‖
      rw [M.inner_norm]
      exact pow_pos (norm_pos_iff.mpr he) _
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
    apply le_of_mul_le_mul_right _ hd
    calc
      ‖e‖ * ‖e‖ * ‖d‖ = ‖star d * d‖ := by
        rw [CStarRing.norm_star_mul_self, ← pow_two, ← M.inner_norm]
      _ = ‖M.inner e (M.right d e)‖ := by rw [M.inner_right, show star d = d from M.inner_star e e]
      _ ≤ ‖e‖ * ‖M.right d e‖ := M.inner_bound _ _
      _ ≤ ‖e‖ * ‖M.right.flip e‖ * ‖d‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((M.right.flip e).le_opNorm d) (norm_nonneg _)

theorem right_ext {a b : M.V} (h : ∀ c, M.right c a = M.right c b) : a = b :=
  (creation M).injective (ContinuousLinearMap.ext h)

variable (W : KasparovCycle.PushWitness x.toKasparovCycle f.toHom y.toKasparovCycle)

theorem mem_creation (e : x.E.hilbert.V) : W.T e ∈ Set.range (creation y.E.hilbert) := by
  let V := Set.range (creation y.E.hilbert)
  have hc : IsClosed (W.T ⁻¹' V) :=
    (creation y.E.hilbert).isometry.isClosedEmbedding.isClosed_range.preimage W.T.continuous
  apply (hc.closure_eq ▸ · : e ∈ closure (W.T ⁻¹' V) → e ∈ W.T ⁻¹' V)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b,hb⟩ := exists_right_near B x.E.hilbert e ε hε
  refine ⟨_,⟨W.T e (f.toHom b),?_⟩,by rw [dist_eq_norm]; exact hb⟩
  apply ContinuousLinearMap.ext
  intro c
  exact (W.right e _ _).symm.trans
    (Amplify.T_balanced W.inner W.dense e b c).symm

def baseMap : x.E.hilbert.V →L[𝕜] y.E.hilbert.V :=
  (creation y.E.hilbert).equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
    (W.T.codRestrict (creation y.E.hilbert).toLinearMap.range (mem_creation W))

theorem baseMap_spec (e : x.E.hilbert.V) (c : C.alg.carrier) :
    y.E.hilbert.right c (baseMap W e) = W.T e c := by
  let a := W.T.codRestrict (creation y.E.hilbert).toLinearMap.range (mem_creation W) e
  have h := (creation y.E.hilbert).equivRange.apply_symm_apply a
  exact DFunLike.congr_fun (congrArg Subtype.val h) c

private theorem cancel_star {E : Type*} [NonUnitalNormedRing E] [StarRing E] [CStarRing E]
    {a b : E} (h : star (a-b) * (a-b) = 0) : a = b := by
  have hh := congrArg norm h
  rw [CStarRing.norm_star_mul_self,norm_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hh))

theorem sandwich_ext {E : Type*} [NonUnitalNormedRing E] [StarRing E] [CStarRing E]
    {a b : E} (h : ∀ c d, star c * (a * d) = star c * (b * d)) : a = b := by
  have hh (d : E) : a * d = b * d := by
    apply cancel_star
    rw [mul_sub,h,sub_self]
  have hh' : (a-b) * star (a-b) = 0 := by rw [sub_mul,hh,sub_self]
  have k := congrArg norm hh'
  rw [CStarRing.norm_self_mul_star,norm_zero] at k
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp k))

def ofWitness : CycleMap f x y where
  map := baseMap W
  right b e := by
    apply right_ext y.E.hilbert
    intro c
    rw [baseMap_spec, ← y.E.hilbert.right_mul, baseMap_spec]
    exact Amplify.T_balanced W.inner W.dense e b c
  inner e e' := by
    apply sandwich_ext
    intro c d
    rw [← y.E.hilbert.inner_right, ← y.E.hilbert.inner_right_left, baseMap_spec, baseMap_spec]
    exact W.inner _ _ _ _
  action k e := by
    apply right_ext y.E.hilbert
    intro c
    have ha : C.alg.action k (C.alg.action k⁻¹ c) = c := by
      rw [← C.alg.action.mul_apply, mul_inv_cancel, C.alg.action.one_apply]
    have h := W.act k e (C.alg.action k⁻¹ c)
    rw [← baseMap_spec, y.E.act_right, ha] at h
    rw [baseMap_spec]
    exact h.symm
  grading e := by
    apply right_ext y.E.hilbert
    intro c
    rw [← (y.E.hilbert.isAdjoint_star y.grading).rightLinear, baseMap_spec, baseMap_spec]
    exact (W.grading e c).symm
  rep a e := by
    apply right_ext y.E.hilbert
    intro c
    rw [← (y.representation_star a).rightLinear, baseMap_spec, baseMap_spec]
    exact (W.rep a e c).symm
  operator e := by
    apply right_ext y.E.hilbert
    intro c
    rw [← (y.E.hilbert.isAdjoint_star y.operator).rightLinear, baseMap_spec, baseMap_spec]
    exact (W.operator e c).symm

theorem ofWitness_full : (ofWitness W).Full := by
  apply W.dense.mono
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_mono
  rintro _ ⟨⟨e,b⟩, rfl⟩
  exact ⟨(e,b),baseMap_spec W e b⟩

theorem CycleMap.sa (F : CycleMap f x y) (h : F.Full) (hx : star x.operator = x.operator) :
    star y.operator = y.operator := by
  let w := F.witness h
  have ha := x.E.hilbert.isAdjoint_star x.operator
  rw [hx] at ha
  apply Subtype.ext
  refine Amplify.ext_of_T w.dense ?_
  intro e c
  exact (Amplify.adjoint_T w.inner w.dense (y.E.hilbert.isAdjoint_star y.operator) ha
    w.operator e c).trans (w.operator e c).symm

open CategoryTheory

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem push (x : A.Cycle B) (hx : star x.operator = x.operator) (f : EquivHom B C) :
    ∃ y : A.Cycle C, star y.operator = y.operator ∧ cls y = cls x ≫ ofHom f ∧
      ∃ F : CycleMap f x y, F.Full := by
  obtain ⟨y,he,⟨W⟩⟩ := exists_push x hx f
  exact ⟨y,(ofWitness W).sa (ofWitness_full W) hx,he,ofWitness W,ofWitness_full W⟩

end Bost.KK.Gluing
