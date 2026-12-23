module

public import Bost.KK.Descent.Amplify
public import Bost.KK.Descent.PushWitness
public import Bost.KK.Descent.SourceClass
public import Bost.KK.RealCStar.API

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

theorem exists_right_near (Y : Obj.{u} 𝕜 G) (M : HilbertModule 𝕜 Y.alg.carrier) (x : M.V)
    (δ : ℝ) (hδ : 0 < δ) : ∃ b : Y.alg.carrier, ‖x - M.right b x‖ < δ := by
  obtain ⟨d, hd⟩ := M.inner_positive x
  obtain ⟨w, hw⟩ := RealCStar.exists_near_mul_star
    (RealCStar.isCStar_real (𝕜 := 𝕜) Y.admissible.2.1) d (δ := δ ^ 2) (by positivity)
  refine ⟨star w, ?_⟩
  have hin : M.inner (x - M.right (star w) x) (x - M.right (star w) x) =
      star (d - d * star w) * (d - d * star w) := by
    simp only [M.inner_sub_right, Amplify.inner_sub_left', M.inner_right, M.inner_right_left, hd,
      star_sub, star_mul, star_star]
    noncomm_ring
  have h2 : ‖x - M.right (star w) x‖ ^ 2 = ‖d - d * star w‖ ^ 2 := by
    rw [← M.inner_norm, hin, CStarRing.norm_star_mul_self, pow_two]
  have h3 : ‖x - M.right (star w) x‖ ^ 2 < δ ^ 2 := by
    rw [h2]
    nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).mp h3

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem exists_push {X Y Z : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : star c.operator = c.operator)
    (f : EquivHom Y Z) :
    ∃ z : X.Cycle Z, cls z = cls c ≫ ofHom f ∧
      Nonempty (KasparovCycle.PushWitness c.toKasparovCycle f.toHom z.toKasparovCycle) := by
  have : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
  obtain ⟨z, hz⟩ := Uniqueness.exists_isKasparovProduct_cycle c (selfHomCycle f) hc (star_zero _)
  have hcls : cls z = cls c ≫ ofHom f := by
    rw [ofHom_eq_cls_selfHomCycle]
    exact (comp_eq_of_isKasparovProduct _ _ _ hz).symm
  obtain ⟨-, -, hzs, T, hinner, hd, hrep, hgr, hact, -, P, hP, hpos⟩ := hz
  change c.E.hilbert.V →L[𝕜] (Z.alg.carrier →L[𝕜] z.E.hilbert.V) at T
  change Dense (Submodule.span 𝕜 (Set.range fun p : c.E.hilbert.V × Z.alg.carrier => T p.1 p.2) :
    Set z.E.hilbert.V) at hd
  change ∀ a e (b : Z.alg.carrier), z.representation a (T e b) = T (c.representation a e) b at hrep
  change ∀ e (b : Z.alg.carrier), z.grading.val (T e b) = T (c.grading.val e) b at hgr
  change ∀ g e (b : Z.alg.carrier), z.E.act g (T e b) = T (c.E.act g e) (Z.alg.action g b) at hact
  change ∀ e (b : Z.alg.carrier), P.val (T e b) = T (c.operator.val e) b at hP
  have hT : ∀ e e' (a a' : Z.alg.carrier), z.E.hilbert.inner (T e a) (T e' a') =
      star a * (f.toHom (c.E.hilbert.inner e e') * a') := hinner
  have hη : ∀ b, ‖f.toHom b‖ ≤ ‖b‖ := f.norm_le
  have happrox := exists_right_near Y c.E.hilbert
  have hrepadj : ∀ a, z.representation a ∈ z.E.hilbert.adjointable :=
    fun a => ⟨z.representation (star a), z.representation_star a⟩
  have hFsa : c.E.hilbert.IsAdjoint c.operator.val c.operator.val := by
    have h := c.E.hilbert.isAdjoint_star c.operator
    rwa [hc] at h
  have hPs : star P = P := by
    apply Subtype.ext
    refine Amplify.ext_of_T hd fun e a => ?_
    rw [Amplify.adjoint_T hT hd (z.E.hilbert.isAdjoint_star P) hFsa hP e a, hP]
  have htr : ∀ g e a, z.E.translateMap g P.val (T e a) =
      T (c.E.translateMap g c.operator.val e) a := by
    intro g e a
    rw [z.E.translateMap_apply, hact, hP, hact, c.E.translateMap_apply]
    congr 1
    rw [← Z.alg.action.mul_apply, mul_inv_cancel, Z.alg.action.one_apply]
  have hQK : ∀ g a e b, ((z.E.translateMap g P.val - P.val) * z.representation a) (T e b) =
      T (((c.E.translateMap g c.operator.val - c.operator.val) * c.representation a) e) b := by
    intro g a e b
    change (z.E.translateMap g P.val - P.val) (z.representation a (T e b)) = _
    rw [hrep]
    simp only [sub_apply, mul_apply_eq_comp, htr, hP, map_sub]
  have hQadj : ∀ g a, (z.E.translateMap g P.val - P.val) * z.representation a ∈
      z.E.hilbert.adjointable := fun g a =>
    Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (z.E.translate g P).property P.property)
      (hrepadj a)
  have hKadj : ∀ g a, (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a ∈
      c.E.hilbert.adjointable := fun g a =>
    Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (c.E.translate g c.operator).property
      c.operator.property) ⟨c.representation (star a), c.representation_star a⟩
  have hadm : z.toKasparovCycle.admissibleOperator P := by
    refine ⟨?_, fun a => ?_, fun a => ?_, fun a => ?_, fun g a => ?_⟩
    · apply Subtype.ext
      refine Amplify.ext_of_T hd fun e a => ?_
      change z.grading.val (P.val (T e a)) = -(P.val (z.grading.val (T e a)))
      rw [hP, hgr, hgr, hP]
      have h := congrArg (fun S : c.E.hilbert.adjointable => S.val e) c.operator_odd
      change c.grading.val (c.operator.val e) = -(c.operator.val (c.grading.val e)) at h
      rw [h, map_neg, neg_apply]
    · refine Amplify.mem_compact_of_intertwine hT hd hη happrox
        (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ P.property (hrepadj a))
          (Subalgebra.mul_mem _ (hrepadj a) P.property)) (c.compact_commutator a) ?_
      intro e b
      change P.val (z.representation a (T e b)) - z.representation a (P.val (T e b)) = _
      rw [hrep, hP, hP, hrep]
      simp only [sub_apply, mul_apply_eq_comp, map_sub]
    · refine Amplify.mem_compact_of_intertwine hT hd hη happrox
        (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ P.property P.property)
          (Subalgebra.one_mem _)) (hrepadj a)) (c.compact_square a) ?_
      intro e b
      change (P.val * P.val - 1) (z.representation a (T e b)) = _
      rw [hrep]
      simp only [sub_apply, mul_apply_eq_comp,
        one_apply_eq_self, hP, map_sub]
    · rw [hPs, sub_self, zero_mul]
      exact Submodule.zero_mem _
    · exact Amplify.mem_compact_of_intertwine hT hd hη happrox (hQadj g a)
        (c.compact_equivariance g a) (hQK g a)
  have hF : ∀ a, Continuous fun g : G =>
      (z.E.translateMap g P.val - P.val) * z.representation a := by
    intro a
    have hcont := c.continuous_equivariance_defect a
    have hbound : ∀ g g', ‖(z.E.translateMap g P.val - P.val) * z.representation a -
        (z.E.translateMap g' P.val - P.val) * z.representation a‖ ≤
        ‖(c.E.translateMap g c.operator.val - c.operator.val) * c.representation a -
          (c.E.translateMap g' c.operator.val - c.operator.val) * c.representation a‖ := by
      intro g g'
      obtain ⟨Q', hQ'⟩ := Subalgebra.sub_mem _ (hQadj g a) (hQadj g' a)
      obtain ⟨K', hK'⟩ := Subalgebra.sub_mem _ (hKadj g a) (hKadj g' a)
      refine Amplify.norm_le_of_intertwine hT hd hη hQ' hK' fun e b => ?_
      rw [sub_apply, hQK, hQK, ← sub_apply, ← map_sub,
        ← sub_apply]
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => hbound g g₀) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hcont.tendsto g₀)
  let F' : z.toKasparovCycle.Operator := ⟨P, hadm⟩
  refine ⟨Uniqueness.withOperator z F' hF, ?_, ⟨?_⟩⟩
  · rw [← hcls]
    have hpos' : Uniqueness.PositiveAnticommutator z z.operator.val P.val := by
      intro a
      obtain ⟨k, hk, hp⟩ := hpos a
      refine ⟨k, hk, ?_⟩
      rwa [add_comm (P.val * z.operator.val)] at hp
    exact (Uniqueness.cl_eq_of_positiveAnticommutator z hzs F' hF hPs hpos').symm
  · exact
      { T := T
        inner := hT
        right := fun e a a' => Amplify.T_right hT hd e a a'
        dense := hd
        rep := hrep
        grading := fun e a => hgr e a
        act := fun g e a => hact g e a
        operator := hP }

end Bost.KK
