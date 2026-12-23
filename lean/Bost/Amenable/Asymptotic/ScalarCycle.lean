module

public import Bost.Amenable.Asymptotic.RhoCycle
public import Bost.Amenable.Asymptotic.ConstantPath
public import Bost.Amenable.Asymptotic.ContinuousElements

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance scalarCycleCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

structure ScalarFredholm (F : E.module.hilbert.adjointable) : Prop where
  isometry : (star F * F - 1).val ∈ E.module.hilbert.compactOperators
  coisometry : (F * star F - 1).val ∈ E.module.hilbert.compactOperators
  translate (g : G) : (E.module.translate g F - F).val ∈ E.module.hilbert.compactOperators
  continuous : Continuous fun g : G => multiplierAction E.module g F

def scalarCycle (F : E.module.hilbert.adjointable) (h : ScalarFredholm E F) :
    EvenCycle (Obj.unit (G := G) : Obj.{u} ℂ G) B where
  target := E
  representation := scalarRepresentation E
  representation_equivariant g a := scalarRepresentation_equivariant E g a
  operator := F
  compact_isometry a := by
    rw [scalarRepresentation_apply]
    exact E.module.hilbert.compactOperators.smul_mem _ h.isometry
  compact_coisometry a := by
    rw [scalarRepresentation_apply]
    exact E.module.hilbert.compactOperators.smul_mem _ h.coisometry
  compact_translate g a := by
    rw [scalarRepresentation_apply]
    exact E.module.hilbert.compactOperators.smul_mem _ (h.translate g)
  compact_commutator a := by
    rw [scalarRepresentation_commute]
    exact E.module.hilbert.compactOperators.zero_mem
  continuous_translate a := by
    simp only [scalarRepresentation_apply]
    have hc : Continuous fun g : G => E.module.translate g F - F :=
      h.continuous.sub continuous_const
    exact hc.const_smul (Obj.unitDown (G := G) a : ℂ)

theorem scalarCycle_mk_eq_of_path [IsTopologicalGroup G]
    (F₀ F₁ : E.module.hilbert.adjointable) (h₀ : ScalarFredholm E F₀) (h₁ : ScalarFredholm E F₁)
    (Γ : C(I, E.module.hilbert.adjointable)) (hΓ₀ : Γ 0 = F₀) (hΓ₁ : Γ 1 = F₁)
    (hiso : ∀ s, (star (Γ s) * Γ s - 1).val ∈ E.module.hilbert.compactOperators)
    (hcoiso : ∀ s, (Γ s * star (Γ s) - 1).val ∈ E.module.hilbert.compactOperators)
    (htr : ∀ g s, (E.module.translate g (Γ s) - Γ s).val ∈ E.module.hilbert.compactOperators)
    (hcont : Continuous fun z : G × I => multiplierAction E.module z.1 (Γ z.2)) :
    Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle E F₀ h₀) =
      Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle E F₁ h₁) := by
  let P := E.constantPath
  let T : P.module.hilbert.adjointable :=
    KK.Group.sectionAdjointable E.module.hilbert Γ
  have hsec (S : P.module.hilbert.adjointable) (D : C(I, E.module.hilbert.adjointable))
      (hD : ∀ (x : C(I, E.module.hilbert.V)) (s : I),
        (show C(I, E.module.hilbert.V) from S.val x) s = (D s).val (x s))
      (hK : ∀ s, (D s).val ∈ E.module.hilbert.compactOperators) :
      S.val ∈ P.module.hilbert.compactOperators := by
    have hv : Continuous fun s => (D s).val := continuous_subtype_val.comp D.continuous
    have h := KK.Group.sectionOperator_mem_compact E.module.hilbert
      (⟨fun s => (D s).val, hv⟩ : C(I, E.module.hilbert.V →L[ℂ] E.module.hilbert.V)) hK
    have e : S.val = KK.Group.sectionOperator E.module.hilbert
        (⟨fun s => (D s).val, hv⟩ : C(I, E.module.hilbert.V →L[ℂ] E.module.hilbert.V)) :=
      ContinuousLinearMap.ext fun x => ContinuousMap.ext fun s => hD x s
    rw [e]
    exact h
  have hstar : star T = KK.Group.sectionAdjointable E.module.hilbert (star Γ) := by
    refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
    have h1 : P.module.hilbert.IsAdjoint T.val
        (show P.module.hilbert.adjointable from
          KK.Group.sectionAdjointable E.module.hilbert (star Γ)).val := by
      intro y z
      refine ContinuousMap.ext fun s => ?_
      exact E.module.hilbert.isAdjoint_star (Γ s) ((show C(I, E.module.hilbert.V) from y) s)
        ((show C(I, E.module.hilbert.V) from z) s)
    exact DFunLike.congr_fun ((P.module.hilbert.isAdjoint_star T).unique h1) x
  have htrans (g : G) : multiplierAction P.module g T =
      KK.Group.sectionAdjointable E.module.hilbert
        ⟨fun s => multiplierAction E.module g (Γ s),
          hcont.comp (continuous_const.prodMk continuous_id)⟩ :=
    Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun s => rfl)
  have hH : ScalarFredholm P T :=
    { isometry := by
        refine hsec _ ⟨fun s => star (Γ s) * Γ s - 1,
          (Γ.continuous.star.mul Γ.continuous).sub continuous_const⟩ (fun x s => ?_) hiso
        rw [hstar]
        rfl
      coisometry := by
        refine hsec _ ⟨fun s => Γ s * star (Γ s) - 1,
          (Γ.continuous.mul Γ.continuous.star).sub continuous_const⟩ (fun x s => ?_) hcoiso
        rw [hstar]
        rfl
      translate := fun g => by
        refine hsec _ ⟨fun s => multiplierAction E.module g (Γ s) - Γ s,
          (hcont.comp (continuous_const.prodMk continuous_id)).sub Γ.continuous⟩ (fun x s => ?_)
          (htr g)
        change (show C(I, E.module.hilbert.V) from
          (multiplierAction P.module g T - T).val x) s = _
        rw [htrans]
        rfl
      continuous := by
        have h : Continuous fun g : G => (⟨fun s => multiplierAction E.module g (Γ s),
            hcont.comp (continuous_const.prodMk continuous_id)⟩ :
              C(I, E.module.hilbert.adjointable)) :=
          (⟨fun z => multiplierAction E.module z.1 (Γ z.2), hcont⟩ :
            C(G × I, E.module.hilbert.adjointable)).curry.continuous
        have hL : Continuous fun D : C(I, E.module.hilbert.adjointable) =>
            (show P.module.hilbert.adjointable from
              KK.Group.sectionAdjointable E.module.hilbert D) := by
          refine (LipschitzWith.of_dist_le_mul (K := 1) fun D D' => ?_).continuous
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
          refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
            fun s => ?_
          change ‖(D s).val ((show C(I, E.module.hilbert.V) from x) s) -
            (D' s).val ((show C(I, E.module.hilbert.V) from x) s)‖ ≤ _
          rw [← sub_apply]
          exact (((D s).val - (D' s).val).le_opNorm _).trans (mul_le_mul
            ((D - D').norm_coe_le_norm s)
            ((show C(I, E.module.hilbert.V) from x).norm_coe_le_norm s) (norm_nonneg _)
            (norm_nonneg _))
        refine (hL.comp h).congr fun g => ?_
        exact (htrans g).symm }
  refine Quotient.sound (Relation.EqvGen.rel _ _ ⟨?_⟩)
  exact
    { path := scalarCycle (B := B.path) P T hH
      start := E.constantPathFiber 0
      finish := E.constantPathFiber 1
      start_representation := fun a x => rfl
      finish_representation := fun a x => rfl
      start_operator := fun x => by
        change F₀.val ((show C(I, E.module.hilbert.V) from x) 0) =
          (Γ 0).val ((show C(I, E.module.hilbert.V) from x) 0)
        rw [hΓ₀]
      finish_operator := fun x => by
        change F₁.val ((show C(I, E.module.hilbert.V) from x) 1) =
          (Γ 1).val ((show C(I, E.module.hilbert.V) from x) 1)
        rw [hΓ₁] }

end Bost.Asymptotic
