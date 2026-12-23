module

public import Bost.Amenable.HigsonKasparovCrossedLift
public import Bost.KK.External.PreHilbert

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "V" => E.hilbert.V
local notation "L" => E.hilbert.adjointable

structure CrossedElement (P : ProperSupportedObject.{u,v} G) where
  group : G
  value : P.obj.alg.carrier

def CrossedElement.mul (h k : CrossedElement P) : CrossedElement P :=
  ⟨h.group * k.group, h.value * P.obj.alg.action h.group k.value⟩

def CrossedElement.star (h : CrossedElement P) : CrossedElement P :=
  ⟨h.group⁻¹, P.obj.alg.action h.group⁻¹ (Star.star h.value)⟩

omit [IsTopologicalGroup G] in
theorem action_mul_apply (g : G) (a b : A) :
    P.obj.alg.action g (a * b) = P.obj.alg.action g a * P.obj.alg.action g b :=
  map_mul (P.obj.alg.action g) a b

omit [IsTopologicalGroup G] in
theorem action_star_apply (g : G) (a : A) :
    P.obj.alg.action g (star a) = star (P.obj.alg.action g a) :=
  IsometricAction.PreservesStar.map_star (α := P.obj.alg.action) g a

omit [IsTopologicalGroup G] in
theorem CrossedElement.mul_assoc (h k l : CrossedElement P) :
    (h.mul k).mul l = h.mul (k.mul l) := by
  unfold CrossedElement.mul
  congr 1
  · exact _root_.mul_assoc _ _ _
  · change h.value * P.obj.alg.action h.group k.value *
        P.obj.alg.action (h.group * k.group) l.value =
      h.value * P.obj.alg.action h.group (k.value * P.obj.alg.action k.group l.value)
    rw [action_mul_apply, P.obj.alg.action.mul_apply, _root_.mul_assoc]

omit [IsTopologicalGroup G] in
theorem CrossedElement.star_star (h : CrossedElement P) : h.star.star = h := by
  unfold CrossedElement.star
  obtain ⟨g, a⟩ := h
  congr 1
  · exact inv_inv _
  · change P.obj.alg.action g⁻¹⁻¹ (Star.star (P.obj.alg.action g⁻¹ (Star.star a))) = a
    rw [inv_inv, ← action_star_apply, _root_.star_star, ← P.obj.alg.action.mul_apply,
      mul_inv_cancel, P.obj.alg.action.one_apply]

omit [IsTopologicalGroup G] in
theorem CrossedElement.star_mul (h k : CrossedElement P) :
    (h.mul k).star = k.star.mul h.star := by
  unfold CrossedElement.mul CrossedElement.star
  congr 1
  · exact mul_inv_rev _ _
  · change P.obj.alg.action (h.group * k.group)⁻¹
        (Star.star (h.value * P.obj.alg.action h.group k.value)) =
      P.obj.alg.action k.group⁻¹ (Star.star k.value) *
        P.obj.alg.action k.group⁻¹ (P.obj.alg.action h.group⁻¹ (Star.star h.value))
    rw [StarMul.star_mul, ← action_star_apply, action_mul_apply, ← P.obj.alg.action.mul_apply,
      ← P.obj.alg.action.mul_apply, mul_inv_rev, inv_mul_cancel_right]

def actionOperator (g : G) : L :=
  ⟨(E.act g).toLinearIsometry.toContinuousLinearMap,
    (E.act g⁻¹).toLinearIsometry.toContinuousLinearMap, fun x y => by
      change E.hilbert.inner (E.act g x) y = E.hilbert.inner x (E.act g⁻¹ y)
      have h := E.act_inner g x (E.act g⁻¹ y)
      rwa [← E.act_mul, mul_inv_cancel, E.act_one, hD] at h⟩

omit [IsTopologicalGroup G] in
@[simp] theorem actionOperator_apply (g : G) (x : V) : (actionOperator hD g).val x = E.act g x :=
  rfl

def crossedValue (h : CrossedElement P) : L :=
  E.normContinuousEndomorphism (F.map h.group h.value) * actionOperator hD h.group

omit [IsTopologicalGroup G] in
theorem crossedValue_apply (h : CrossedElement P) (x : V) :
    (crossedValue F hD h).val x = F.apply h.group h.value x := rfl

omit [IsTopologicalGroup G] in
theorem crossedValue_adjoint (h : CrossedElement P) (x y : V) :
    E.hilbert.inner ((crossedValue F hD h).val x) y =
      E.hilbert.inner x ((crossedValue F hD h.star).val y) :=
  F.adjoint h.group h.value x y

omit [IsTopologicalGroup G] in
theorem operator_right (T : L) (b : B) (x : V) :
    T.val (E.hilbert.right b x) = E.hilbert.right b (T.val x) := by
  have h : ∀ y, E.hilbert.inner y (T.val (E.hilbert.right b x)) =
      E.hilbert.inner y (E.hilbert.right b (T.val x)) := by
    intro y
    have h1 (z : V) : E.hilbert.inner y (T.val z) = E.hilbert.inner ((star T).val y) z := by
      have h := E.hilbert.isAdjoint_star (star T) y z
      rw [_root_.star_star] at h
      exact h.symm
    rw [h1, E.hilbert.inner_right, E.hilbert.inner_right, ← h1]
  exact E.hilbert.eq_of_inner_eq h

abbrev Algebraic (P : ProperSupportedObject.{u,v} G) := CrossedElement P →₀ E.hilbert.V

def evaluation : Algebraic (E := E) P →ₗ[ℂ] V :=
  Finsupp.lsum ℂ fun h => (crossedValue F hD h).val.toLinearMap

omit [IsTopologicalGroup G] in
theorem evaluation_single (h : CrossedElement P) (x : V) :
    evaluation F hD (Finsupp.single h x) = (crossedValue F hD h).val x :=
  Finsupp.lsum_single ℂ _ h x

def pairingFixed (f : Algebraic (E := E) P) : Algebraic (E := E) P →ₗ[ℂ] B :=
  Finsupp.lsum ℂ fun k => f.sum fun h x =>
    ((E.hilbert.innerCLM x).comp (crossedValue F hD (h.star.mul k)).val).toLinearMap

omit [IsTopologicalGroup G] in
theorem pairingFixed_apply (f f' : Algebraic (E := E) P) :
    pairingFixed F hD f f' = f'.sum fun k y => f.sum fun h x =>
      E.hilbert.inner x ((crossedValue F hD (h.star.mul k)).val y) := by
  rw [pairingFixed, Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
  rfl

omit [IsTopologicalGroup G] in
theorem pairingFixed_star (f f' : Algebraic (E := E) P) :
    star (pairingFixed F hD f f') = pairingFixed F hD f' f := by
  rw [pairingFixed_apply, pairingFixed_apply, Finsupp.sum, Finsupp.sum, star_sum]
  simp only [Finsupp.sum, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  rw [E.hilbert.inner_star, crossedValue_adjoint, CrossedElement.star_mul,
    CrossedElement.star_star]

omit [IsTopologicalGroup G] in
theorem pairingFixed_schwarz (f : Algebraic (E := E) P) :
    IsHSq (pairingFixed F hD f f -
      E.hilbert.inner (evaluation F hD f) (evaluation F hD f)) := by
  classical
  let e := f.support.equivFin
  let h (i : Fin f.support.card) : CrossedElement P := (e.symm i).1
  have hsum {M : Type u} [AddCommMonoid M] (φ : CrossedElement P → M) :
      ∑ i, φ (h i) = ∑ k ∈ f.support, φ k := by
    rw [← Finset.sum_coe_sort f.support φ]
    exact e.symm.sum_comp fun k => φ k.1
  have h1 := F.schwarz _ (fun i => (h i).group) (fun i => (h i).value) (fun i => f (h i))
  have h2 : liftCombination F.map (fun i => (h i).group) (fun i => (h i).value)
      (fun i => f (h i)) = evaluation F hD f := by
    rw [evaluation, Finsupp.lsum_apply, Finsupp.sum]
    exact hsum fun k => F.apply k.group k.value (f k)
  have h3 : liftPairing F.map (fun i => (h i).group) (fun i => (h i).value)
      (fun i => f (h i)) = pairingFixed F hD f f := by
    rw [pairingFixed_apply]
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (hsum fun i => ∑ k ∈ f.support,
      E.hilbert.inner (f i) ((crossedValue F hD (i.star.mul k)).val (f k)))
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (hsum fun k => E.hilbert.inner (f (h i))
      ((crossedValue F hD ((h i).star.mul k)).val (f k)))
    refine Finset.sum_congr rfl fun l _ => ?_
    have he : (h i).star.mul (h l) = ⟨(h i).group⁻¹ * (h l).group,
        P.obj.alg.action (h i).group⁻¹ (star (h i).value * (h l).value)⟩ := by
      unfold CrossedElement.mul CrossedElement.star
      rw [action_mul_apply]
    rw [he]
    rfl
  rwa [h2, h3] at h1

def formPairing (p : V × Algebraic (E := E) P) : V × Algebraic (E := E) P →ₗ[ℂ] B :=
  (E.hilbert.innerCLM p.1).toLinearMap.comp
      (LinearMap.fst ℂ _ _ + (evaluation F hD).comp (LinearMap.snd ℂ _ _)) +
    (E.hilbert.innerCLM (evaluation F hD p.2)).toLinearMap.comp (LinearMap.fst ℂ _ _) +
    (pairingFixed F hD p.2).comp (LinearMap.snd ℂ _ _)

omit [IsTopologicalGroup G] in
theorem formPairing_apply (p q : V × Algebraic (E := E) P) :
    formPairing F hD p q =
      E.hilbert.inner p.1 (q.1 + evaluation F hD q.2) +
        E.hilbert.inner (evaluation F hD p.2) q.1 + pairingFixed F hD p.2 q.2 := rfl

omit [IsTopologicalGroup G] in
theorem formPairing_self (p : V × Algebraic (E := E) P) :
    formPairing F hD p p =
      E.hilbert.inner (p.1 + evaluation F hD p.2) (p.1 + evaluation F hD p.2) +
        (pairingFixed F hD p.2 p.2 -
          E.hilbert.inner (evaluation F hD p.2) (evaluation F hD p.2)) := by
  have h (x y z : V) : E.hilbert.inner x (y + z) = E.hilbert.inner x y + E.hilbert.inner x z :=
    E.hilbert.inner_add x y z
  rw [formPairing_apply, E.hilbert.inner_add_left, h p.1, h (evaluation F hD p.2)]
  abel

variable [PartialOrder D.alg.carrier] [StarOrderedRing D.alg.carrier]

def stinespringData : Bost.KK.External.PreHilbert.{max u v} B where
  X := V × Algebraic (E := E) P
  pair := formPairing F hD
  pair_star p q := by
    have h (x y z : V) : E.hilbert.inner x (y + z) = E.hilbert.inner x y + E.hilbert.inner x z :=
      E.hilbert.inner_add x y z
    rw [formPairing_apply, formPairing_apply, star_add, star_add, pairingFixed_star, h, h,
      star_add, E.hilbert.inner_star, E.hilbert.inner_star, E.hilbert.inner_star]
    abel
  pair_nonneg p := by
    rw [← isHSq_iff, formPairing_self]
    exact IsHSq.add (E.hilbert.inner_positive _) (pairingFixed_schwarz F hD p.2)
  right :=
    { toFun := fun b => LinearMap.prodMap (E.hilbert.right b).toLinearMap
        (Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap)
      map_add' := fun b c => by
        refine LinearMap.ext fun p => Prod.ext ?_ ?_
        · change E.hilbert.right (b + c) p.1 = E.hilbert.right b p.1 + E.hilbert.right c p.1
          rw [map_add, add_apply]
        · refine Finsupp.ext fun h => ?_
          change E.hilbert.right (b + c) (p.2 h) =
            E.hilbert.right b (p.2 h) + E.hilbert.right c (p.2 h)
          rw [map_add, add_apply]
      map_smul' := fun r b => by
        refine LinearMap.ext fun p => Prod.ext ?_ ?_
        · change E.hilbert.right (r • b) p.1 = r • E.hilbert.right b p.1
          rw [map_smul, smul_apply]
        · refine Finsupp.ext fun h => ?_
          change E.hilbert.right (r • b) (p.2 h) = r • E.hilbert.right b (p.2 h)
          rw [map_smul, smul_apply] }
  pair_right p q b := by
    have h1 : evaluation F hD (Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap q.2) =
        E.hilbert.right b (evaluation F hD q.2) := by
      change evaluation F hD (Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap q.2) =
        (E.hilbert.right b).toLinearMap (evaluation F hD q.2)
      refine LinearMap.congr_fun (Finsupp.lhom_ext fun h x => ?_ :
        (evaluation F hD).comp
            (Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap) =
          (E.hilbert.right b).toLinearMap.comp (evaluation F hD)) q.2
      change evaluation F hD (Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap
        (Finsupp.single h x)) = E.hilbert.right b (evaluation F hD (Finsupp.single h x))
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, evaluation_single,
        evaluation_single]
      exact operator_right _ b x
    have h2 (f : Algebraic (E := E) P) :
        pairingFixed F hD f (Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap q.2) =
          pairingFixed F hD f q.2 * b := by
      have h0 (k : CrossedElement P) : (f.sum fun h x =>
          E.hilbert.inner x ((crossedValue F hD (h.star.mul k)).val 0)) = 0 := by
        refine Finset.sum_eq_zero fun h _ => ?_
        change E.hilbert.inner (f h) ((crossedValue F hD (h.star.mul k)).val 0) = 0
        rw [map_zero]
        exact map_zero (E.hilbert.innerLinear (f h))
      rw [pairingFixed_apply, pairingFixed_apply, Finsupp.mapRange.linearMap_apply,
        Finsupp.sum_mapRange_index h0, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      change E.hilbert.inner (f h) ((crossedValue F hD (h.star.mul k)).val
        (E.hilbert.right b (q.2 k))) = _
      rw [operator_right, E.hilbert.inner_right]
    change formPairing F hD p (E.hilbert.right b q.1,
      Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap q.2) = formPairing F hD p q * b
    rw [formPairing_apply, formPairing_apply]
    change E.hilbert.inner p.1 (E.hilbert.right b q.1 +
          evaluation F hD (Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap q.2)) +
        E.hilbert.inner (evaluation F hD p.2) (E.hilbert.right b q.1) +
        pairingFixed F hD p.2
          (Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap q.2) = _
    rw [h1, h2, ← map_add, E.hilbert.inner_right, E.hilbert.inner_right, add_mul, add_mul]

end Bost.Amenable.HigsonKasparov.ProperExtension
