module

public import Bost.KK.Gluing.Cycle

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

structure CycleMap (f : EquivHom B C) (x : A.Cycle B) (y : A.Cycle C) where
  map : x.E.hilbert.V →L[𝕜] y.E.hilbert.V
  right (b e) : map (x.E.hilbert.right b e) = y.E.hilbert.right (f.toHom b) (map e)
  inner (e e') : y.E.hilbert.inner (map e) (map e') = f.toHom (x.E.hilbert.inner e e')
  action (k e) : map (x.E.act k e) = y.E.act k (map e)
  grading (e) : map (x.grading.val e) = y.grading.val (map e)
  rep (a e) : map (x.representation a e) = y.representation a (map e)
  operator (e) : map (x.operator.val e) = y.operator.val (map e)

namespace CycleMap

variable (F : CycleMap f x y)

def Full : Prop :=
  Dense (Submodule.span 𝕜 (Set.range fun a : x.E.hilbert.V × C.alg.carrier =>
    y.E.hilbert.right a.2 (F.map a.1)) : Set y.E.hilbert.V)

def comp (J : CycleMap g y z) : CycleMap (f.comp g) x z where
  map := J.map.comp F.map
  right b e := by simp only [ContinuousLinearMap.comp_apply, F.right, J.right]; rfl
  inner e e' := by simp only [ContinuousLinearMap.comp_apply, J.inner, F.inner]; rfl
  action k e := by simp only [ContinuousLinearMap.comp_apply, F.action, J.action]
  grading e := by simp only [ContinuousLinearMap.comp_apply, F.grading, J.grading]
  rep a e := by simp only [ContinuousLinearMap.comp_apply, F.rep, J.rep]
  operator e := by simp only [ContinuousLinearMap.comp_apply, F.operator, J.operator]

theorem full_of_surjective (h : Function.Surjective F.map) : F.Full := by
  intro u
  obtain ⟨e,rfl⟩ := h u
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b,hb⟩ := exists_right_near C y.E.hilbert (F.map e) ε hε
  exact ⟨y.E.hilbert.right b (F.map e),Submodule.subset_span ⟨(e,b),rfl⟩,by rwa [dist_eq_norm]⟩

def witness (h : F.Full) :
    KasparovCycle.PushWitness x.toKasparovCycle f.toHom y.toKasparovCycle where
  T := y.E.hilbert.right.flip.comp F.map
  inner e e' b b' := by
    change y.E.hilbert.inner (y.E.hilbert.right b (F.map e))
      (y.E.hilbert.right b' (F.map e')) = _
    rw [y.E.hilbert.inner_right_left, y.E.hilbert.inner_right, F.inner]
  right e b b' := y.E.hilbert.right_mul b b' (F.map e)
  dense := h
  rep a e b := by
    change y.representation a (y.E.hilbert.right b (F.map e)) =
      y.E.hilbert.right b (F.map (x.representation a e))
    rw [F.rep, (y.representation_star a).rightLinear]
  grading e b := by
    change y.grading.val (y.E.hilbert.right b (F.map e)) =
      y.E.hilbert.right b (F.map (x.grading.val e))
    rw [F.grading,(y.E.hilbert.isAdjoint_star y.grading).rightLinear]
  act k e b := by
    change y.E.act k (y.E.hilbert.right b (F.map e)) =
      y.E.hilbert.right (C.alg.action k b) (F.map (x.E.act k e))
    rw [F.action,y.E.act_right]
  operator e b := by
    change y.operator.val (y.E.hilbert.right b (F.map e)) =
      y.E.hilbert.right b (F.map (x.operator.val e))
    rw [F.operator,(y.E.hilbert.isAdjoint_star y.operator).rightLinear]

end CycleMap

variable {R : HilbertModule.{_,_,u} 𝕜 L.alg.carrier} {P : Diagram D B C L}

namespace Agreement

variable {x : A.Cycle B} {y : A.Cycle C} {H : Matching P x.E.hilbert y.E.hilbert R}
  (K : Agreement x y H)

def left : CycleMap P.l K.cycle x where
  map := H.left
  right _ _ := rfl
  inner a b := (H.inner_l a b).symm
  action _ _ := rfl
  grading _ := rfl
  rep _ _ := rfl
  operator _ := rfl

theorem left_full : K.left.Full := K.full.1

def right : CycleMap P.r K.cycle y where
  map := H.rightProj
  right _ _ := rfl
  inner a b := (H.inner_r a b).symm
  action _ _ := rfl
  grading _ := rfl
  rep _ _ := rfl
  operator _ := rfl

theorem right_full : K.right.Full := K.full.2

theorem onto (e : x.E.hilbert.V) (e' : y.E.hilbert.V) (h : H.i e = H.j e') :
    ∃ a, K.left.map a = e ∧ K.right.map a = e' :=
  ⟨(⟨(e,e'),h⟩ : H.vectors),rfl,rfl⟩

end Agreement

variable {w : A.Cycle L} (P : Diagram D B C L)
  (i : CycleMap P.f x w) (j : CycleMap P.g y w)

def matching : Matching P x.E.hilbert y.E.hilbert w.E.hilbert where
  i := i.map
  j := j.map
  right_i := i.right
  right_j := j.right
  inner_i := i.inner
  inner_j := j.inner

theorem agree (hx : star x.operator = x.operator) (hy : star y.operator = y.operator)
    (hj : Function.Surjective j.map) (hg : Function.Surjective P.g.toHom)
    (hi : i.Full) : Agreement x y (matching P i j) where
  full := (matching P i j).full_of_surjective hj hg hi
  acts k p := by
    change i.map (x.E.act k p.val.1) = j.map (y.E.act k p.val.2)
    rw [i.action,j.action]
    exact congrArg _ (show i.map p.val.1 = j.map p.val.2 from p.property)
  grad p := by
    change i.map (x.grading.val p.val.1) = j.map (y.grading.val p.val.2)
    rw [i.grading,j.grading]
    exact congrArg _ (show i.map p.val.1 = j.map p.val.2 from p.property)
  rep a p := by
    change i.map (x.representation a p.val.1) = j.map (y.representation a p.val.2)
    rw [i.rep,j.rep]
    exact congrArg _ (show i.map p.val.1 = j.map p.val.2 from p.property)
  op p := by
    change i.map (x.operator.val p.val.1) = j.map (y.operator.val p.val.2)
    rw [i.operator,j.operator]
    exact congrArg _ (show i.map p.val.1 = j.map p.val.2 from p.property)
  sa₁ := hx
  sa₂ := hy

theorem glue (hx : star x.operator = x.operator) (hy : star y.operator = y.operator)
    (hj : Function.Surjective j.map) (hg : Function.Surjective P.g.toHom)
    (hi : i.Full) :
    ∃ z : A.Cycle D, star z.operator = z.operator ∧
      ∃ (p : CycleMap P.l z x) (q : CycleMap P.r z y), p.Full ∧ q.Full ∧
        ∀ e e', i.map e = j.map e' → ∃ a, p.map a = e ∧ q.map a = e' := by
  let K := agree P i j hx hy hj hg hi
  exact ⟨K.cycle, K.cycle_sa, K.left, K.right, K.left_full, K.right_full, K.onto⟩

end Bost.KK.Gluing
