module

public import Bost.KK.Excision.Cone
public import Bost.Amenable.CompletelyPositiveLifting
public import Bost.Analytic.KasparovPathPointwiseOrder
public import Mathlib.Algebra.Order.Star.Prod

@[expose] public noncomputable section

open unitInterval
open scoped CStarAlgebra ComplexOrder

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement MeyerNest.KKCone

universe u v

theorem exists_star_mul_self {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] {x : D} (h : 0 ≤ x) : ∃ z, x = star z * z :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local instance conePositiveOrderA : PartialOrder A.alg.carrier := CStarAlgebra.spectralOrder _
local instance conePositiveStarOrderA : StarOrderedRing A.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance conePositiveOrderQ : PartialOrder Q.alg.carrier := CStarAlgebra.spectralOrder _
local instance conePositiveStarOrderQ : StarOrderedRing Q.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance conePositiveStarOrderPath : StarOrderedRing C(I, Q.alg.carrier) :=
  pathCoefficientsPointwiseStarOrdered
local instance conePositiveOrderC : PartialOrder (obj p).alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance conePositiveStarOrderC : StarOrderedRing (obj p).alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance conePositiveStarOrderPathC : StarOrderedRing C(I, (obj p).alg.carrier) :=
  pathCoefficientsPointwiseStarOrdered
local instance conePositiveOrderB : PartialOrder (obj (EquivHom.id (obj p))).alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance conePositiveStarOrderB : StarOrderedRing (obj (EquivHom.id (obj p))).alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

variable (p) in
def coneEmbedding : (obj p).alg.carrier →⋆ₙₐ[ℂ]
    A.alg.carrier × C(I, Q.alg.carrier) where
  toFun x := x.val
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

variable (p) in
def pathEmbedding : (obj (EquivHom.id (obj p))).alg.carrier →⋆ₙₐ[ℂ]
    C(I, (obj p).alg.carrier) where
  toFun b := b.val.2
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem pathEmbedding_injective : Function.Injective (pathEmbedding p) := fun x y h => by
  have h1 : x.val.1 = y.val.1 :=
    x.property.2.symm.trans ((congrArg (fun f : C(I, (obj p).alg.carrier) => f 1) h).trans
      y.property.2)
  exact Subtype.ext (Prod.ext h1 h)

theorem liftPoint_positive {n : ℕ} (c : Fin n → (obj (EquivHom.id Q)).alg.carrier)
    (z : Fin n → (obj p).alg.carrier) :
    0 ≤ ∑ a, ∑ b, star (z a) * E.liftPoint (star (c a) * c b) * z b := by
  apply Bost.Amenable.HigsonKasparov.Lifting.nonneg_of_map_nonneg (coneEmbedding p)
    Subtype.val_injective
  refine Prod.le_def.mpr ⟨?_, ?_⟩
  · have h : (coneEmbedding p (∑ a, ∑ b, star (z a) * E.liftPoint (star (c a) * c b) * z b)).1 =
        ∑ a, ∑ b, star ((proj p).toHom (z a)) *
          E.lift (star ((proj (EquivHom.id Q)).toHom (c a)) *
            (proj (EquivHom.id Q)).toHom (c b)) * (proj p).toHom (z b) := by
      change (proj p).toHom (∑ a, ∑ b, star (z a) * E.liftPoint (star (c a) * c b) * z b) = _
      simp only [map_sum, map_mul, map_star, proj_liftPoint]
      rfl
    rw [Prod.fst_zero, h]
    obtain ⟨w, hw⟩ := E.positive n (fun a => (proj (EquivHom.id Q)).toHom (c a))
      (fun a => (proj p).toHom (z a))
    rw [hw]
    exact star_mul_self_nonneg w
  · rw [Prod.snd_zero]
    refine ContinuousMap.le_def.mpr fun t => ?_
    have h : (coneEmbedding p (∑ a, ∑ b, star (z a) * E.liftPoint (star (c a) * c b) * z b)).2 t =
        star (∑ a, (eval (EquivHom.id Q) t).toHom (c a) * (eval p t).toHom (z a)) *
          ∑ a, (eval (EquivHom.id Q) t).toHom (c a) * (eval p t).toHom (z a) := by
      change (eval p t).toHom (∑ a, ∑ b, star (z a) * E.liftPoint (star (c a) * c b) * z b) = _
      have he (a b : Fin n) : (eval p t).toHom (E.liftPoint (star (c a) * c b)) =
          star ((eval (EquivHom.id Q) t).toHom (c a)) * (eval (EquivHom.id Q) t).toHom (c b) := by
        change (eval (EquivHom.id Q) t).toHom (star (c a) * c b) = _
        rw [map_mul, map_star]
      simp only [map_sum, map_mul, map_star, he, star_sum, star_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [ContinuousMap.zero_apply, h]
    exact star_mul_self_nonneg _

theorem coneLift_positive {n : ℕ} (c : Fin n → (obj (EquivHom.id Q)).alg.carrier)
    (x : Fin n → (obj (EquivHom.id (obj p))).alg.carrier) :
    0 ≤ ∑ a, ∑ b, star (x a) * E.coneLift (star (c a) * c b) * x b := by
  apply Bost.Amenable.HigsonKasparov.Lifting.nonneg_of_map_nonneg (pathEmbedding p)
    pathEmbedding_injective
  refine ContinuousMap.le_def.mpr fun t => ?_
  have h : (pathEmbedding p (∑ a, ∑ b, star (x a) * E.coneLift (star (c a) * c b) * x b)) t =
      ((t : ℝ) : ℂ) • ∑ a, ∑ b, star ((eval (EquivHom.id (obj p)) t).toHom (x a)) *
        E.liftPoint (star (c a) * c b) * (eval (EquivHom.id (obj p)) t).toHom (x b) := by
    change (eval (EquivHom.id (obj p)) t).toHom
      (∑ a, ∑ b, star (x a) * E.coneLift (star (c a) * c b) * x b) = _
    simp only [map_sum, map_mul, map_star, eval_coneLift, Finset.smul_sum, mul_smul_comm,
      smul_mul_assoc]
  obtain ⟨w, hw⟩ := exists_star_mul_self
    (E.liftPoint_positive c fun a => (eval (EquivHom.id (obj p)) t).toHom (x a))
  have hs : ((t : ℝ) : ℂ) • (star w * w) =
      star (((Real.sqrt t : ℝ) : ℂ) • w) * (((Real.sqrt t : ℝ) : ℂ) • w) := by
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt t.property.1]
  rw [ContinuousMap.zero_apply, h, hw, hs]
  exact star_mul_self_nonneg _

def coneSplit : SemiSplit E.coneKernel (coneQuotient p) where
  lift := E.coneLift
  injective := E.coneKernel_injective
  exact := E.coneQuotient_exact
  proj_lift := E.coneQuotient_coneLift
  norm_lift c := E.norm_coneLiftRaw c
  lift_action := E.coneLift_action
  positive _ c x := exists_star_mul_self (E.coneLift_positive c x)

end Bost.KK.Excision.SemiSplit
