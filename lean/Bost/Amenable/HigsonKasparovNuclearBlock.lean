module

public import Bost.Amenable.CompletelyPositiveLifting

@[expose] public noncomputable section

open Filter Topology TopologicalSpace Set OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance blockRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

section Evaluation

variable {X M : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra M] {d n : ℕ}
  (Φ : CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] M) (y : Fin n → X)

def evaluationBlock :
    C₀(X, M) →⋆ₙₐ[ℂ] CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ :=
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  let block (f : C₀(X, M)) (j : Fin n) : CStarMatrix (Fin d) (Fin d) ℂ := Φ.symm (f (y j))
  let entry (f : C₀(X, M)) : CStarMatrix (Fin (n * d)) (Fin (n * d)) ℂ :=
    CStarMatrix.ofMatrix fun p r =>
      if (e.symm p).1 = (e.symm r).1 then block f (e.symm p).1 (e.symm p).2 (e.symm r).2 else 0
  { toFun := entry
    map_zero' := by
      apply CStarMatrix.ext
      intro p r
      change (if (e.symm p).1 = (e.symm r).1 then Φ.symm 0 (e.symm p).2 (e.symm r).2 else 0) = 0
      rw [map_zero]
      exact ite_self 0
    map_add' := fun f g => by
      apply CStarMatrix.ext
      intro p r
      change (if (e.symm p).1 = (e.symm r).1 then
          Φ.symm (f (y (e.symm p).1) + g (y (e.symm p).1)) (e.symm p).2 (e.symm r).2 else 0) =
        (if (e.symm p).1 = (e.symm r).1 then
          Φ.symm (f (y (e.symm p).1)) (e.symm p).2 (e.symm r).2 else 0) +
        (if (e.symm p).1 = (e.symm r).1 then
          Φ.symm (g (y (e.symm p).1)) (e.symm p).2 (e.symm r).2 else 0)
      rw [map_add]
      split_ifs
      · rfl
      · rw [add_zero]
    map_smul' := fun c f => by
      apply CStarMatrix.ext
      intro p r
      change (if (e.symm p).1 = (e.symm r).1 then
          Φ.symm (c • f (y (e.symm p).1)) (e.symm p).2 (e.symm r).2 else 0) =
        c • (if (e.symm p).1 = (e.symm r).1 then
          Φ.symm (f (y (e.symm p).1)) (e.symm p).2 (e.symm r).2 else 0)
      rw [map_smul]
      split_ifs
      · rfl
      · rw [smul_zero]
    map_mul' := fun f g => by
      apply CStarMatrix.ext
      intro p r
      rw [CStarMatrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single (e.symm p).1]
      · change (if (e.symm p).1 = (e.symm r).1 then
            Φ.symm (f (y (e.symm p).1) * g (y (e.symm p).1)) (e.symm p).2 (e.symm r).2 else 0) =
          ∑ c, (if (e.symm p).1 = (e.symm (e ((e.symm p).1, c))).1 then
              block f (e.symm p).1 (e.symm p).2 (e.symm (e ((e.symm p).1, c))).2 else 0) *
            (if (e.symm (e ((e.symm p).1, c))).1 = (e.symm r).1 then
              block g (e.symm (e ((e.symm p).1, c))).1 (e.symm (e ((e.symm p).1, c))).2
                (e.symm r).2 else 0)
        simp only [e.symm_apply_apply, ite_true]
        rw [map_mul, CStarMatrix.mul_apply]
        split_ifs
        · rfl
        · simp
      · intro j _ hj
        refine Finset.sum_eq_zero fun c _ => ?_
        change (if (e.symm p).1 = (e.symm (e (j, c))).1 then
            block f (e.symm p).1 (e.symm p).2 (e.symm (e (j, c))).2 else 0) * _ = 0
        rw [e.symm_apply_apply, ite_eq_right (Ne.symm hj), zero_mul]
      · simp
    map_star' := fun f => by
      apply CStarMatrix.ext
      intro p r
      change (if (e.symm p).1 = (e.symm r).1 then
          Φ.symm (star (f (y (e.symm p).1))) (e.symm p).2 (e.symm r).2 else 0) =
        star (if (e.symm r).1 = (e.symm p).1 then
          Φ.symm (f (y (e.symm r).1)) (e.symm r).2 (e.symm p).2 else 0)
      by_cases h : (e.symm p).1 = (e.symm r).1
      · rw [ite_eq_left h, ite_eq_left h.symm, map_star, h]
        rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero] }

theorem evaluationBlock_diagonal (f : C₀(X, M)) (j : Fin n) :
    (CStarMatrix.ofMatrix fun a b => evaluationBlock Φ y f (finProdFinEquiv (j, a))
      (finProdFinEquiv (j, b)) : CStarMatrix (Fin d) (Fin d) ℂ) = Φ.symm (f (y j)) := by
  apply CStarMatrix.ext
  intro a b
  change (if (finProdFinEquiv.symm (finProdFinEquiv (j, a))).1 =
      (finProdFinEquiv.symm (finProdFinEquiv (j, b))).1 then
    Φ.symm (f (y (finProdFinEquiv.symm (finProdFinEquiv (j, a))).1))
      (finProdFinEquiv.symm (finProdFinEquiv (j, a))).2
      (finProdFinEquiv.symm (finProdFinEquiv (j, b))).2 else 0) = _
  simp only [Equiv.symm_apply_apply, ite_true]

end Evaluation

section Constant

variable (B : Type*) [CStarAlgebra B] (n m : ℕ)

def scalarStarHom : ℂ →⋆ₙₐ[ℂ] B := (StarAlgHom.ofId ℂ B).toNonUnitalStarAlgHom

def constantBlock :
    CStarMatrix (Fin m) (Fin m) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin n × Fin m) (Fin n × Fin m) B :=
    { toFun := fun N => CStarMatrix.ofMatrix fun p r =>
        if p.1 = r.1 then scalarStarHom B (N p.2 r.2) else 0
      map_zero' := by
        apply CStarMatrix.ext
        intro p r
        change (if p.1 = r.1 then scalarStarHom B 0 else 0) = 0
        rw [map_zero]
        exact ite_self 0
      map_add' := fun N M => by
        apply CStarMatrix.ext
        intro p r
        change (if p.1 = r.1 then scalarStarHom B (N p.2 r.2 + M p.2 r.2) else 0) =
          (if p.1 = r.1 then scalarStarHom B (N p.2 r.2) else 0) +
          (if p.1 = r.1 then scalarStarHom B (M p.2 r.2) else 0)
        rw [map_add]
        split_ifs
        · rfl
        · rw [add_zero]
      map_smul' := fun c N => by
        apply CStarMatrix.ext
        intro p r
        change (if p.1 = r.1 then scalarStarHom B (c • N p.2 r.2) else 0) =
          c • (if p.1 = r.1 then scalarStarHom B (N p.2 r.2) else 0)
        rw [map_smul]
        split_ifs
        · rfl
        · rw [smul_zero]
      map_mul' := fun N M => by
        apply CStarMatrix.ext
        intro p r
        rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
        · change (if p.1 = r.1 then scalarStarHom B ((N * M) p.2 r.2) else 0) =
            ∑ l, (if p.1 = p.1 then scalarStarHom B (N p.2 l) else 0) *
              (if p.1 = r.1 then scalarStarHom B (M l r.2) else 0)
          rw [CStarMatrix.mul_apply]
          simp only [ite_true]
          split_ifs <;> simp
        · intro j _ hj
          refine Finset.sum_eq_zero fun l _ => ?_
          change (if p.1 = j then scalarStarHom B (N p.2 l) else 0) * _ = 0
          rw [ite_eq_right (Ne.symm hj), zero_mul]
        · simp
      map_star' := fun N => by
        apply CStarMatrix.ext
        intro p r
        change (if p.1 = r.1 then scalarStarHom B (star (N r.2 p.2)) else 0) =
          star (if r.1 = p.1 then scalarStarHom B (N r.2 p.2) else 0)
        by_cases h : p.1 = r.1
        · rw [ite_eq_left h, ite_eq_left h.symm, map_star]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero] }

theorem constantBlock_apply (N : CStarMatrix (Fin m) (Fin m) ℂ) (j j' : Fin n) (p r : Fin m) :
    constantBlock B n m N (j, p) (j', r) = if j = j' then algebraMap ℂ B (N p r) else 0 := by
  change (if j = j' then scalarStarHom B (N p r) else 0) = _
  split_ifs <;> rfl

end Constant

end Bost.Amenable.HigsonKasparov.Lifting
