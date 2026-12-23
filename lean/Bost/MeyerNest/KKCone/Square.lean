module

public import Bost.MeyerNest.KKCone.Rotate
public import Bost.KK.Descent.Factorization.Cylinder

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y X' Y' Z : Obj.{u} 𝕜 G}
  (f : EquivHom X Y) (g : EquivHom X' Y') (c : EquivHom Z (obj f)) (a : EquivHom Z X') (b : EquivHom Y Y')


structure Square where
  H : I → EquivHom Z Y'
  cont : ∀ x, Continuous fun t => (H t).toHom x
  start : ∀ x, (H 0).toHom x = b.toHom (f.toHom ((proj f).toHom (c.toHom x)))
  stop : ∀ x, (H 1).toHom x = g.toHom (a.toHom x)

namespace Square

variable {f g c a b} (h : Square f g c a b)

def line (t : I) : EquivHom Z Y' :=
  if 2 * (t : ℝ) ≤ 1 then (c.comp (eval f (front t))).comp b
  else h.H (unitInterval.symm (back t))

theorem line_early (p : Z.alg.carrier) (t : I) (ht : 2 * (t : ℝ) ≤ 1) :
    (h.line t).toHom p = b.toHom ((eval f (front t)).toHom (c.toHom p)) := by
  rw [line, ite_eq_left ht]
  rfl

theorem line_late (p : Z.alg.carrier) (t : I) (ht : 1 ≤ 2 * (t : ℝ)) :
    (h.line t).toHom p = (h.H (unitInterval.symm (back t))).toHom p := by
  rcases ht.eq_or_lt with he|hl
  · have hb : back t = 1 := front_eq_one (by rw [coe_symm_eq]; linarith)
    rw [h.line_early p t he.ge, front_eq_one ht, eval_one, hb, symm_one, h.start]
  rw [line, ite_eq_right hl.not_ge]

theorem line_continuous (p : Z.alg.carrier) : Continuous fun t => (h.line t).toHom p := by
  simp only [line, apply_ite (fun m : EquivHom Z Y' => m.toHom p)]
  exact Continuous.if_le ((Factorization.continuous_equivHom b).comp
    ((eval_continuous f (c.toHom p)).comp continuous_front))
    ((h.cont _).comp (continuous_symm.comp continuous_back))
    (continuous_const.mul continuous_subtype_val) continuous_const
    (fun t e => (h.line_early p t e.le).symm.trans (h.line_late p t e.ge))

def map : EquivHom Z (obj g) :=
  intoCone g a h.line h.line_continuous
    (fun p => by rw [h.line_early p _ (by norm_num), front_zero, eval_zero, map_zero])
    (fun p => by rw [h.line_late p _ (by norm_num), back_one, symm_zero, h.stop])

theorem proj_map : h.map.comp (proj g) = a :=
  EquivHom.ext fun _ => rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable (d : EquivHom Y.susp Z)
    (hdc : ∀ y, c.toHom (d.toHom y) = (incl f).toHom y)
    (hda : ∀ y, a.toHom (d.toHom y) = 0)
    (hdH : ∀ y t, (h.H t).toHom (d.toHom y) = 0)

include hdc hda hdH in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem incl_map : d.comp h.map = ((firstMap Y).comp b.susp).comp (incl g) := by
  apply EquivHom.ext
  intro y
  apply ext_obj
  · change a.toHom (d.toHom y) = (proj g).toHom ((incl g).toHom _)
    rw [hda, proj_incl]
  · intro t
    change (h.line t).toHom (d.toHom y) =
      (eval g t).toHom ((incl g).toHom (b.susp.toHom ((join Y).toHom (y,0))))
    have hj : (atTime Y t).toHom ((join Y).toHom (y,0)) = (atTime Y (front t)).toHom y :=
      (atTime_join Y (y,0) t).trans ((congrArg ((atTime Y (front t)).toHom y + ·)
        (map_zero (atTime Y (back t)).toHom)).trans (add_zero _))
    rw [eval_incl, atTime_susp, hj]
    rcases le_total (2 * (t : ℝ)) 1 with ht|ht
    · rw [h.line_early _ t ht, hdc, eval_incl]
    · rw [h.line_late _ t ht, hdH, front_eq_one ht, atTime_one, map_zero]

include hdc hda hdH in
theorem compatible :
    ofHom d ≫ ofHom h.map = S.map (ofHom b) ≫ ofHom (incl g) := by
  rw [← ofHom_comp, h.incl_map d hdc hda hdH, ofHom_comp, ofHom_comp, firstMap_class,
    Category.id_comp, show S.map (ofHom b) = ofHom b.susp from suspension_map_ofHom b]
  rfl

end Square

end Bost.MeyerNest.KKCone
