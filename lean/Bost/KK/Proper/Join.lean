module

public import Bost.MeyerNest.KKCone.Rotate

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G]

open MeyerNest.KKCone MeyerNest.Loop unitInterval

variable {𝕜 : Type} [RCLike 𝕜] {X Z W : Obj.{u} 𝕜 G}
    (f : EquivHom X Z) (l r : EquivHom Z W) (h : f.comp l = f.comp r)

def joinAt (t : ℝ) : EquivHom (obj f) W :=
  if t ≤ 1 then (eval f (cut t)).comp l else (eval f (cut (2 - t))).comp r

variable (p : (obj f).alg.carrier)

theorem join_early (t : ℝ) (ht : t ≤ 1) :
    (joinAt f l r t).toHom p = l.toHom ((eval f (cut t)).toHom p) := by
  rw [joinAt, ite_eq_left ht]
  rfl

include h in
theorem join_late (t : ℝ) (ht : 1 ≤ t) :
    (joinAt f l r t).toHom p = r.toHom ((eval f (cut (2 - t))).toHom p) := by
  rcases ht.eq_or_lt with he | hl
  · subst t
    rw [join_early f l r p 1 le_rfl, cut_one, eval_one, show (2:ℝ) - 1 = 1 by norm_num,
      cut_one, eval_one]
    exact congrArg (fun u : EquivHom X W => u.toHom ((proj f).toHom p)) h
  rw [joinAt, ite_eq_right hl.not_ge]
  rfl

include h in
theorem join_continuous : Continuous fun t => (joinAt f l r t).toHom p := by
  have hl := AddMonoidHomClass.continuous_of_bound l.toHom 1 fun a => by simpa using l.norm_le a
  have hr := AddMonoidHomClass.continuous_of_bound r.toHom 1 fun a => by simpa using r.norm_le a
  simp only [joinAt, apply_ite (fun m : EquivHom (obj f) W => m.toHom p)]
  exact Continuous.if_le (hl.comp ((eval_continuous f p).comp cut_continuous))
    (hr.comp ((eval_continuous f p).comp (cut_continuous.comp
      (continuous_const.sub continuous_id)))) continuous_id continuous_const (fun t ht =>
        (join_early f l r p t ht.le).symm.trans (join_late f l r h p t ht.ge))

def joinPaths (h : f.comp l = f.comp r) : EquivHom (obj f) W.susp :=
  into (fun t => joinAt f l r (2 * (t : ℝ)))
    (fun p => (join_continuous f l r h p).comp (continuous_const.mul continuous_subtype_val))
    (fun p => by simp only [show (0 : I).val = (0 : ℝ) from rfl,mul_zero,join_early f l r p _ zero_le_one,
      cut_zero,eval_zero,map_zero])
    (fun p => by simp only [show (1 : I).val = (1 : ℝ) from rfl,mul_one,
      join_late f l r h p 2 (by norm_num),sub_self,cut_zero,eval_zero,map_zero])

theorem join_eval (t : I) :
    (atTime W t).toHom ((joinPaths f l r h).toHom p) = (joinAt f l r (2*t.val)).toHom p :=
  by rw [joinPaths, atTime_into]

end Bost.KK.Proper
