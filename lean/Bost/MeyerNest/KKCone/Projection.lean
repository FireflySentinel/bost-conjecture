module

public import Bost.MeyerNest.KKCone.Exact

@[expose] public section

noncomputable section
open CategoryTheory unitInterval

namespace Bost.MeyerNest.KKCone

open KK Loop

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z W : Obj.{u} 𝕜 G} (f : EquivHom X Y) (b : EquivHom Z Y)


abbrev sourceFiber := obj (fst f b)

def middle (r : ℝ) : EquivHom (sourceFiber f b) Y :=
  if r ≤ 0 then (eval (fst f b) (cut (1+r))).comp f
  else (proj (fst f b)).comp (along f b (cut r))

variable (p : (sourceFiber f b).alg.carrier)

theorem middle_early (r : ℝ) (h : r ≤ 0) :
    (middle f b r).toHom p = f.toHom ((eval (fst f b) (cut (1+r))).toHom p) := by
  rw [middle, ite_eq_left h]
  rfl

theorem middle_late (r : ℝ) (h : 0 ≤ r) :
    (middle f b r).toHom p = (along f b (cut r)).toHom ((proj (fst f b)).toHom p) := by
  rcases h.eq_or_lt with he|hl
  · subst r
    rw [middle_early f b p _ le_rfl, add_zero, cut_one, eval_one, cut_zero, along_zero]
  rw [middle, ite_eq_right hl.not_ge]
  rfl

theorem middle_continuous : Continuous fun r => (middle f b r).toHom p := by
  simp only [middle, apply_ite (fun m : EquivHom (sourceFiber f b) Y => m.toHom p)]
  exact Continuous.if_le ((Factorization.continuous_equivHom f).comp
    ((eval_continuous (fst f b) p).comp (cut_continuous.comp (continuous_const.add continuous_id))))
    ((along_continuous f b _).comp cut_continuous) continuous_id continuous_const
    (fun r h => (middle_early f b p r h.le).symm.trans (middle_late f b p r h.ge))

def move (s : I) : EquivHom (sourceFiber f b) (pb f b) :=
  intoPb f b (eval (fst f b) (unitInterval.symm s)) ((proj (fst f b)).comp (snd f b))
    (fun t => middle f b ((t : ℝ)*(1+s)-s))
    (fun p => (middle_continuous f b p).comp (by fun_prop))
    (fun p => by
      change (middle f b ((0 : ℝ)*(1+s)-s)).toHom p = _
      rw [zero_mul, zero_sub, middle_early f b p _ (neg_nonpos.mpr s.2.1), ← sub_eq_add_neg,
        ← coe_symm_eq, cut_coe])
    (fun p => by
      change (middle f b ((1 : ℝ)*(1+s)-s)).toHom p = _
      rw [one_mul, add_sub_cancel_right, middle_late f b p _ zero_le_one, cut_one, along_one]
      rfl)

theorem move_continuous : Continuous fun s => (move f b s).toHom p := by
  apply continuous_intoPb
  · exact (eval_continuous (fst f b) p).comp continuous_symm
  · exact continuous_const
  · exact (middle_continuous f b p).comp
      (show Continuous fun t : I × I => (t.2 : ℝ)*(1+t.1)-t.1 from by fun_prop)

theorem move_zero : (move f b 0).toHom p = (proj (fst f b)).toHom p := by
  apply ext_pb
  · change (eval (fst f b) (unitInterval.symm 0)).toHom p = _
    rw [symm_zero, eval_one]
  · rfl
  · intro t
    change (middle f b ((t:ℝ)*(1+0)-0)).toHom p = _
    rw [add_zero, mul_one, sub_zero, middle_late f b p _ t.2.1, cut_coe]

def intoFiber : EquivHom (sourceFiber f b) (obj b) :=
  intoCone b ((move f b 1).comp (snd f b))
    (fun t => (move f b 1).comp (along f b t))
    (fun q => along_continuous f b ((move f b 1).toHom q))
    (fun q => by
      change (along f b 0).toHom ((move f b 1).toHom q) = 0
      rw [along_zero]
      change f.toHom ((eval (fst f b) (unitInterval.symm 1)).toHom q) = 0
      rw [symm_one, eval_zero, map_zero])
    (fun q => along_one f b ((move f b 1).toHom q))

def fromFiber : EquivHom (obj b) (pb f b) :=
  intoPb f b (EquivHom.zero _ _) (proj b) (eval b) (eval_continuous b)
    (fun q => (eval_zero b q).trans (map_zero f.toHom).symm) (eval_one b)

theorem move_one : (move f b 1).toHom p = (fromFiber f b).toHom ((intoFiber f b).toHom p) := by
  apply ext_pb
  · change (eval (fst f b) (unitInterval.symm 1)).toHom p = 0
    rw [symm_one, eval_zero]
  · rfl
  · exact fun _ => rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem projection_class :
    ofHom (proj (fst f b)) = ofHom (intoFiber f b) ≫ ofHom (fromFiber f b) := by
  rw [← ofHom_comp]
  exact Loop.homotopic (move f b) (move_continuous f b)
    (p := proj (fst f b)) (q := (intoFiber f b).comp (fromFiber f b)) (move_zero f b) (move_one f b)

theorem projection_isIso [IsIso (ofHom b)] :
    IsIso (ofHom (fst f b)) := by
  have h : ofHom f = (ofHom f ≫ inv (ofHom b)) ≫ ofHom b := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨s,hs,-⟩ := lift_morphism f b _ h
  refine ⟨s, ?_, hs⟩
  apply sub_eq_zero.mp
  obtain ⟨γ,hγ⟩ := cone_exact (fst f b) (ofHom (fst f b) ≫ s - 𝟙 _) (by
    rw [Preadditive.sub_comp, Category.assoc, hs, Category.comp_id, Category.id_comp, sub_self])
  have hz : ofHom (intoFiber f b) = 0 := by
    rw [← Category.comp_id (ofHom (intoFiber f b)), cone_id_zero b, Limits.comp_zero]
  rw [← hγ, projection_class, hz, Limits.zero_comp, Limits.comp_zero]

end Bost.MeyerNest.KKCone
