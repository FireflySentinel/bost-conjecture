module

public import Bost.Analytic.KasparovCoefficientEquiv
public import Bost.Analytic.KasparovGroupConjugation
public import Bost.Analytic.KasparovGroupRestriction
public import Bost.CrossedProduct.Subgroup

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic

variable {G H A B : Type*} [Group G] [Group H] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ H A} {β : IsometricAction ℂ H B} [α.PreservesStar] [β.PreservesStar]

def actionEquiv {D : Type*} [NonUnitalCStarAlgebra D] (γ : IsometricAction ℂ H D)
    [γ.PreservesStar] (u : H) : IsometricStarAlgebraEquiv ℂ D D where
  toLinearIsometryEquiv :=
    { toFun := γ u
      invFun := γ u⁻¹
      left_inv d := by rw [← γ.mul_apply, inv_mul_cancel, γ.one_apply]
      right_inv d := by rw [← γ.mul_apply, mul_inv_cancel, γ.one_apply]
      map_add' := map_add (γ u)
      map_smul' := γ.map_smul u
      norm_map' := γ.norm_apply u }
  map_mul := map_mul (γ u)
  map_star := IsometricAction.PreservesStar.map_star (α := γ) u

def actionHom {D : Type*} [NonUnitalCStarAlgebra D] (γ : IsometricAction ℂ H D)
    [γ.PreservesStar] (u : H) : D →⋆ₙₐ[ℂ] D :=
  { toFun := γ u
    map_zero' := map_zero (γ u)
    map_add' := map_add (γ u)
    map_mul' := map_mul (γ u)
    map_smul' := γ.map_smul u
    map_star' := IsometricAction.PreservesStar.map_star (α := γ) u }

def conjugateGroupHom (u : H) (q : G →* H) : G →* H := (MulAut.conj u).toMonoidHom.comp q

@[simp] theorem conjugateGroupHom_apply (u : H) (q : G →* H) (g : G) :
    conjugateGroupHom u q g = u * q g * u⁻¹ := rfl

namespace KasparovCycle

variable (c : KasparovCycle α β) (u : H) (q : G →* H)

local notation "q'" => conjugateGroupHom u q

theorem conjugate_right_equivariant (g : G) (b : B) :
    (actionEquiv β u).toLinearIsometryEquiv (β.pullbackGroup q g b) =
      β.pullbackGroup q' g ((actionEquiv β u).toLinearIsometryEquiv b) := by
  change β u (β (q g) b) = β (u * q g * u⁻¹) (β u b)
  rw [← β.mul_apply, ← β.mul_apply, inv_mul_cancel_right]

theorem conjugate_left_equivariant (g : G) (a : A) :
    actionHom α u⁻¹ (α.pullbackGroup q' g a) = α.pullbackGroup q g (actionHom α u⁻¹ a) := by
  change α u⁻¹ (α (u * q g * u⁻¹) a) = α (q g) (α u⁻¹ a)
  rw [← α.mul_apply, ← α.mul_apply, ← mul_assoc, inv_mul_cancel_left]

def transportConjugateRestriction : KasparovCycle (α.pullbackGroup q') (β.pullbackGroup q') :=
  ((c.pullbackGroup q).changeCoefficients (actionEquiv β u) (conjugate_right_equivariant u q)).pullback
    (actionHom α u⁻¹) (fun a => (α.norm_apply u⁻¹ a).le) (conjugate_left_equivariant u q)

theorem action_transportConjugateRestriction (g : G) (x : c.E.hilbert.V) :
    c.E.act u ((c.transportConjugateRestriction u q).E.act g x) = c.E.act (q' g) (c.E.act u x) := by
  change c.E.act u (c.E.act (q g) x) = c.E.act (u * q g * u⁻¹) (c.E.act u x)
  rw [← c.E.act_mul, ← c.E.act_mul, inv_mul_cancel_right]

theorem right_transportConjugateRestriction (b : B) (x : c.E.hilbert.V) :
    c.E.act u ((c.transportConjugateRestriction u q).E.hilbert.right b x) =
      c.E.hilbert.right b (c.E.act u x) := by
  change c.E.act u (c.E.hilbert.right (β u⁻¹ b) x) = c.E.hilbert.right b (c.E.act u x)
  rw [c.E.act_right, ← β.mul_apply, mul_inv_cancel, β.one_apply]

theorem inner_transportConjugateRestriction (x y : c.E.hilbert.V) :
    (c.transportConjugateRestriction u q).E.hilbert.inner x y =
      c.E.hilbert.inner (c.E.act u x) (c.E.act u y) := (c.E.act_inner u x y).symm

theorem grading_transportConjugateRestriction (x : c.E.hilbert.V) :
    c.E.act u ((c.transportConjugateRestriction u q).grading.val x) = c.grading.val (c.E.act u x) := by
  change c.E.act u (c.grading.val x) = _
  have h := congrArg (fun T : c.E.hilbert.adjointable => T.val (c.E.act u x)) (c.grading_equivariant u)
  change (c.E.translateMap u c.grading.val) (c.E.act u x) = _ at h
  simpa only [c.E.translateMap_apply, ← c.E.act_mul, inv_mul_cancel, c.E.act_one] using h

theorem representation_transportConjugateRestriction (a : A) (x : c.E.hilbert.V) :
    c.E.act u ((c.transportConjugateRestriction u q).representation a x) =
      c.representation a (c.E.act u x) := by
  change c.E.act u (c.representation (α u⁻¹ a) x) = _
  have h := congrArg (fun T : c.E.hilbert.V →L[ℂ] c.E.hilbert.V => T (c.E.act u x))
    (c.representation_equivariant u (α u⁻¹ a))
  simpa only [c.E.translateMap_apply, ← c.E.act_mul, inv_mul_cancel, mul_inv_cancel,
    c.E.act_one, ← α.mul_apply, α.one_apply] using h

theorem operator_transportConjugateRestriction (x : c.E.hilbert.V) :
    c.E.act u ((c.transportConjugateRestriction u q).operator.val x) =
      (c.conjugatedOperator u).val.val (c.E.act u x) := by
  rw [c.conjugatedOperator_apply]
  change c.E.act u (c.operator.val x) = (c.E.translateMap u c.operator.val) (c.E.act u x)
  simp only [c.E.translateMap_apply, ← c.E.act_mul, inv_mul_cancel, c.E.act_one]

variable [PartialOrder B] [StarOrderedRing B] [StarOrderedRing C(I, B)]

def conjugateRestrictionHomotopy :
    KasparovHomotopy (c.pullbackGroup q') (c.transportConjugateRestriction u q) := by
  let P := (c.conjugatedOperatorHomotopy u).pullbackGroup q'
  let T := (c.E.act u).symm
  let M : P.pathCycle.E.hilbert.V →L[ℂ] (c.transportConjugateRestriction u q).E.hilbert.V :=
    T.toLinearIsometry.toContinuousLinearMap.comp P.finish.map
  have hM (x : P.pathCycle.E.hilbert.V) : c.E.act u (M x) = P.finish.map x :=
    (c.E.act u).apply_symm_apply _
  refine ⟨P.pathCycle, ?_, ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [c.ofOperator_operatorPoint] using P.start
  · exact T.surjective.denseRange.comp P.finish.dense T.continuous
  · intro x b
    apply (c.E.act u).injective
    exact (hM _).trans ((P.finish.right x b).trans
      ((congrArg (c.E.hilbert.right (b 1)) (hM x).symm).trans
        (c.right_transportConjugateRestriction u q (b 1) (M x)).symm))
  · intro x y
    exact (c.inner_transportConjugateRestriction u q (M x) (M y)).trans
      ((congrArg₂ c.E.hilbert.inner (hM x) (hM y)).trans (P.finish.inner x y))
  · intro g x
    apply (c.E.act u).injective
    exact (hM _).trans ((P.finish.action g x).trans
      ((congrArg (c.E.act (q' g)) (hM x).symm).trans
        (c.action_transportConjugateRestriction u q g (M x)).symm))
  · intro x
    apply (c.E.act u).injective
    exact (hM _).trans ((P.finish.grading x).trans
      ((congrArg c.grading.val (hM x).symm).trans (c.grading_transportConjugateRestriction u q (M x)).symm))
  · intro a x
    apply (c.E.act u).injective
    exact (hM _).trans ((P.finish.representation a x).trans
      ((congrArg (c.representation a) (hM x).symm).trans
        (c.representation_transportConjugateRestriction u q a (M x)).symm))
  · intro x
    apply (c.E.act u).injective
    exact (hM _).trans ((P.finish.operator x).trans
      ((congrArg (c.conjugatedOperator u).val.val (hM x).symm).trans
        (c.operator_transportConjugateRestriction u q (M x)).symm))

end KasparovCycle

end Bost.Analytic
