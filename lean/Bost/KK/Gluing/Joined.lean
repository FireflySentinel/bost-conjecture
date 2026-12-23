module

public import Bost.KK.Gluing.Surjection
public import Bost.Analytic.KasparovCoefficientEquiv

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

open unitInterval

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B : Obj.{u} 𝕜 G} {s t : I}

variable {x y z : A.Cycle B} {w : A.Cycle B.path}

def Joined (x y : A.Cycle B) : Prop :=
  ∃ w : A.Cycle B.path, star w.operator = w.operator ∧
    ∃ (i : CycleMap (B.ev 0) w x) (j : CycleMap (B.ev 1) w y),
      Function.Surjective i.map ∧ Function.Surjective j.map

variable [IsTopologicalGroup G]

theorem Joined.of_homotopy (hx : Uniqueness.IsSA x) (hy : Uniqueness.IsSA y)
    (H : ContinuousKasparovHomotopy x y) : Joined x y := by
  let : Fact (IsCStar 𝕜 B.alg.carrier) := ⟨B.admissible.2.1⟩
  have hh : Joined (Uniqueness.saCycle x) (Uniqueness.saCycle y) := by
    let K := Uniqueness.saHomotopy H
    let p := ofEvaluation (x := K.pathCycle) (y := Uniqueness.saCycle x) K.start
    let q := ofEvaluation (x := K.pathCycle) (y := Uniqueness.saCycle y) K.finish
    exact ⟨K.pathCycle,Uniqueness.saCycle_isSA H.pathCycle,p,q,
      onto_eval p K.start.dense,onto_eval q K.finish.dense⟩
  rwa [Uniqueness.saCycle_eq x hx,Uniqueness.saCycle_eq y hy] at hh

theorem Joined.refl (hx : Uniqueness.IsSA x) : Joined x x := by
  let : Fact (IsCStar 𝕜 B.alg.carrier) := ⟨B.admissible.2.1⟩
  exact Joined.of_homotopy hx hx (Group.constantHomotopy x)

def reversePath (B : Obj.{u} 𝕜 G) : C(I,B.alg.carrier) → C(I,B.alg.carrier) :=
  fun b => b.comp ⟨unitInterval.symm,continuous_symm⟩

omit [IsTopologicalGroup G] in
theorem reverse_twice (b : C(I,B.alg.carrier)) : reversePath B (reversePath B b) = b := by
  ext t
  change b (unitInterval.symm (unitInterval.symm t)) = b t
  rw [unitInterval.symm_symm]

omit [IsTopologicalGroup G] in
theorem reverse_le (b : C(I,B.alg.carrier)) : ‖reversePath B b‖ ≤ ‖b‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun t => b.norm_coe_le_norm (unitInterval.symm t)

def reverseIso (B : Obj.{u} 𝕜 G) : IsometricStarAlgebraEquiv 𝕜 B.path.alg.carrier B.path.alg.carrier where
  toFun := reversePath B
  invFun := reversePath B
  left_inv := reverse_twice
  right_inv := reverse_twice
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' b := le_antisymm (reverse_le b)
    ((congrArg norm (reverse_twice b)).symm.le.trans (reverse_le _))
  map_mul _ _ := rfl
  map_star _ := rfl

def reverseCycle (w : A.Cycle B.path) : A.Cycle B.path :=
  w.changeCoefficients (reverseIso B) (fun _ _ => rfl)

omit [IsTopologicalGroup G] in
theorem reverse_sa (h : star w.operator = w.operator) :
    star (reverseCycle w).operator = (reverseCycle w).operator := by
  apply Subtype.ext
  change (star (w.E.hilbert.changeCoefficientsAdjointable (reverseIso B) w.operator)).val =
    w.operator.val
  rw [HilbertModule.changeCoefficientsAdjointable_star_val,h]

def reverseEval (F : CycleMap (B.ev t) w x) (s : I) (hs : unitInterval.symm s = t) :
    CycleMap (B.ev s) (reverseCycle w) x where
  map := F.map
  inner e e' := by
    change x.E.hilbert.inner (F.map e) (F.map e') = w.E.hilbert.inner e e' (unitInterval.symm s)
    rw [hs]
    exact F.inner e e'
  right b e := by
    change F.map (w.E.hilbert.right (reversePath B b) e) = x.E.hilbert.right (b s) (F.map e)
    erw [F.right,B.ev_apply]
    change x.E.hilbert.right (b (unitInterval.symm t)) _ = _
    have ht : unitInterval.symm t = s := (congrArg unitInterval.symm hs.symm).trans (symm_symm s)
    rw [ht]
  action := F.action
  grading := F.grading
  rep := F.rep
  operator := F.operator

omit [IsTopologicalGroup G] in
theorem Joined.symm (h : Joined x y) : Joined y x := by
  obtain ⟨p,hp,i,j,hi,hj⟩ := h
  exact ⟨reverseCycle p,reverse_sa hp,reverseEval j 0 symm_zero,reverseEval i 1 symm_one,hj,hi⟩

end Bost.KK.Gluing
