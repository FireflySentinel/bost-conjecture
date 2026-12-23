module

public import Bost.Analytic.HilbertModule
public import Bost.Analytic.HilbertModuleCompact
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

noncomputable section
open ContinuousLinearMap Matrix

namespace Bost.Asymptotic

open Analytic

variable {C : Type*} [NonUnitalCStarAlgebra C] (W Z : HilbertModule ℂ C) (ι : Type*)

structure Slots where
  comp : ι → Z.V →L[ℂ] W.V
  ins : ι → W.V →L[ℂ] Z.V
  comp_ins (p q : ι) (w : W.V) [Decidable (p = q)] : comp p (ins q w) = if p = q then w else 0
  inner (p : ι) (w : W.V) (z : Z.V) : Z.inner (ins p w) z = W.inner w (comp p z)
  right (p : ι) (b : C) (w : W.V) : ins p (W.right b w) = Z.right b (ins p w)
  total [Fintype ι] (z : Z.V) : ∑ p, ins p (comp p z) = z

namespace Slots

variable {W Z ι} [Fintype ι] [DecidableEq ι] (s : Slots W Z ι)

omit [DecidableEq ι] in
theorem inner_sum_left (f : ι → Z.V) (z : Z.V) :
    Z.inner (∑ p, f p) z = ∑ p, Z.inner (f p) z := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Z.inner_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.inner_add_left, ih]

omit [DecidableEq ι] in
theorem inner_sum_right (x : Z.V) (f : ι → Z.V) :
    Z.inner x (∑ p, f p) = ∑ p, Z.inner x (f p) :=
  map_sum (Z.innerLinear x) f Finset.univ

omit [Fintype ι] [DecidableEq ι] in
theorem inner_ins (p : ι) (x : Z.V) (w : W.V) :
    Z.inner x (s.ins p w) = W.inner (s.comp p x) w := by
  rw [← Z.inner_star, s.inner, W.inner_star]

omit [DecidableEq ι] in
theorem inner_eq_sum (x y : Z.V) : Z.inner x y = ∑ p, W.inner (s.comp p x) (s.comp p y) := by
  conv_lhs => rw [← s.total x]
  rw [inner_sum_left]
  exact Finset.sum_congr rfl fun p _ => s.inner p _ _

omit [DecidableEq ι] in
theorem ext {x y : Z.V} (h : ∀ p, s.comp p x = s.comp p y) : x = y := by
  rw [← s.total x, ← s.total y]
  exact Finset.sum_congr rfl fun p _ => by rw [h]

def matMap (m : Matrix ι ι W.adjointable) : Z.V →L[ℂ] Z.V :=
  ∑ p, ∑ q, (s.ins p).comp ((m p q).val.comp (s.comp q))

theorem comp_matMap (m : Matrix ι ι W.adjointable) (p : ι) (z : Z.V) :
    s.comp p (s.matMap m z) = ∑ q, (m p q).val (s.comp q z) := by
  simp only [matMap, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  rw [Finset.sum_eq_single p]
  · exact Finset.sum_congr rfl fun q _ => by rw [s.comp_ins, ite_eq_left rfl]
  · intro b _ hb
    exact Finset.sum_eq_zero fun q _ => by rw [s.comp_ins, ite_eq_right (Ne.symm hb)]
  · exact fun h => absurd (Finset.mem_univ p) h

theorem matMap_isAdjoint (m : Matrix ι ι W.adjointable) :
    Z.IsAdjoint (s.matMap m) (s.matMap mᴴ) := by
  intro x y
  rw [s.inner_eq_sum, s.inner_eq_sum]
  simp only [comp_matMap]
  have hl (p : ι) : W.inner (∑ q, (m p q).val (s.comp q x)) (s.comp p y) =
      ∑ q, W.inner (s.comp q x) ((star (m p q)).val (s.comp p y)) := by
    have h : W.inner (∑ q, (m p q).val (s.comp q x)) (s.comp p y) =
        ∑ q, W.inner ((m p q).val (s.comp q x)) (s.comp p y) := by
      rw [← W.inner_star, show W.inner (s.comp p y) (∑ q, (m p q).val (s.comp q x)) =
        ∑ q, W.inner (s.comp p y) ((m p q).val (s.comp q x)) from
          map_sum (W.innerLinear (s.comp p y)) _ Finset.univ, star_sum]
      exact Finset.sum_congr rfl fun q _ => W.inner_star _ _
    rw [h]
    exact Finset.sum_congr rfl fun q _ => W.isAdjoint_star (m p q) _ _
  have hr (q : ι) : W.inner (s.comp q x) (∑ p, (mᴴ q p).val (s.comp p y)) =
      ∑ p, W.inner (s.comp q x) ((star (m p q)).val (s.comp p y)) :=
    map_sum (W.innerLinear (s.comp q x)) _ Finset.univ
  simp only [hl, hr]
  exact Finset.sum_comm

def matAdj (m : Matrix ι ι W.adjointable) : Z.adjointable :=
  ⟨s.matMap m, s.matMap mᴴ, s.matMap_isAdjoint m⟩

theorem comp_matAdj (m : Matrix ι ι W.adjointable) (p : ι) (z : Z.V) :
    s.comp p ((s.matAdj m).val z) = ∑ q, (m p q).val (s.comp q z) := s.comp_matMap m p z

theorem comp_one (p : ι) (z : Z.V) :
    ∑ q, ((1 : Matrix ι ι W.adjointable) p q).val (s.comp q z) = s.comp p z := by
  rw [Finset.sum_eq_single p]
  · rw [one_apply_eq]
    rfl
  · intro q _ hq
    rw [one_apply_ne (Ne.symm hq)]
    rfl
  · exact fun h => absurd (Finset.mem_univ p) h

def mat : Matrix ι ι W.adjointable →⋆ₐ[ℂ] Z.adjointable where
  toFun := s.matAdj
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun z => s.ext fun p => by
    rw [comp_matAdj, comp_one]
    rfl)
  map_mul' m n := Subtype.ext (ContinuousLinearMap.ext fun z => s.ext fun p => by
    change s.comp p ((s.matAdj (m * n)).val z) =
      s.comp p ((s.matAdj m).val ((s.matAdj n).val z))
    rw [comp_matAdj, comp_matAdj]
    have h1 (q : ι) : ((m * n) p q).val (s.comp q z) =
        ∑ r, (m p r).val ((n r q).val (s.comp q z)) := by
      have h : ((m * n) p q).val = ∑ r, (m p r).val * (n r q).val := by
        rw [mul_apply]
        exact map_sum W.adjointable.val _ Finset.univ
      rw [h, _root_.sum_apply]
      rfl
    simp only [h1, comp_matAdj, map_sum]
    exact Finset.sum_comm)
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun z => s.ext fun p => by
    rw [comp_matAdj]
    change ∑ q, (0 : W.V →L[ℂ] W.V) (s.comp q z) = s.comp p 0
    rw [map_zero]
    exact Finset.sum_eq_zero fun _ _ => rfl)
  map_add' m n := Subtype.ext (ContinuousLinearMap.ext fun z => s.ext fun p => by
    change s.comp p ((s.matAdj (m + n)).val z) =
      s.comp p ((s.matAdj m).val z + (s.matAdj n).val z)
    rw [map_add, comp_matAdj, comp_matAdj, comp_matAdj, ← Finset.sum_add_distrib]
    rfl)
  commutes' r := Subtype.ext (ContinuousLinearMap.ext fun z => s.ext fun p => by
    change s.comp p ((s.matAdj (algebraMap ℂ (Matrix ι ι W.adjointable) r)).val z) =
      s.comp p (r • z)
    rw [comp_matAdj, map_smul, ← s.comp_one p z, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h : algebraMap ℂ (Matrix ι ι W.adjointable) r p q =
        r • (1 : Matrix ι ι W.adjointable) p q := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
    rw [h]
    rfl)
  map_star' m := by
    refine Subtype.ext ?_
    exact ((Z.isAdjoint_star (s.matAdj m)).unique (s.matMap_isAdjoint m)).symm

theorem comp_mat (m : Matrix ι ι W.adjointable) (p : ι) (z : Z.V) :
    s.comp p ((s.mat m).val z) = ∑ q, (m p q).val (s.comp q z) := s.comp_matMap m p z

omit [Fintype ι] [DecidableEq ι] in
theorem rankOne_slot (p q : ι) (x y : W.V) :
    (s.ins p).comp ((W.rankOne x y).comp (s.comp q)) = Z.rankOne (s.ins p x) (s.ins q y) := by
  refine ContinuousLinearMap.ext fun z => ?_
  change s.ins p (W.right (W.inner y (s.comp q z)) x) =
    Z.right (Z.inner (s.ins q y) z) (s.ins p x)
  rw [s.right, s.inner]

omit [Fintype ι] [DecidableEq ι] in
theorem slot_mem_compact (p q : ι) {k : W.V →L[ℂ] W.V} (hk : k ∈ W.compactOperators) :
    (s.ins p).comp (k.comp (s.comp q)) ∈ Z.compactOperators := by
  let L : (W.V →L[ℂ] W.V) →L[ℂ] (Z.V →L[ℂ] Z.V) :=
    (compL ℂ Z.V W.V Z.V (s.ins p)).comp ((compL ℂ Z.V W.V W.V).flip (s.comp q))
  have h : Submodule.span ℂ (Set.range fun a : W.V × W.V => W.rankOne a.1 a.2) ≤
      Z.compactOperators.comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change (s.ins p).comp ((W.rankOne x y).comp (s.comp q)) ∈ Z.compactOperators
    rw [s.rankOne_slot]
    exact Z.rankOne_mem_compact _ _
  exact Submodule.topologicalClosure_minimal _ h (Z.isClosed_compactOperators.preimage L.continuous) hk

theorem mat_mem_compact {m : Matrix ι ι W.adjointable} (h : ∀ p q, (m p q).val ∈ W.compactOperators) :
    (s.mat m).val ∈ Z.compactOperators :=
  Z.compactOperators.sum_mem fun p _ => Z.compactOperators.sum_mem fun q _ =>
    s.slot_mem_compact p q (h p q)

def lift : W.adjointable →⋆ₐ[ℂ] Z.adjointable where
  toFun X := s.mat (diagonal fun _ => X)
  map_one' := by
    rw [diagonal_one, map_one]
  map_mul' X Y := by
    rw [← map_mul, diagonal_mul_diagonal]
  map_zero' := by
    rw [diagonal_zero, map_zero]
  map_add' X Y := by
    rw [← map_add, diagonal_add]
  commutes' r := by
    have h : (diagonal fun _ : ι => algebraMap ℂ W.adjointable r) =
        algebraMap ℂ (Matrix ι ι W.adjointable) r := rfl
    rw [h]
    exact AlgHomClass.commutes s.mat r
  map_star' X := by
    rw [← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
    rfl

def scalarMatrix : Matrix ι ι ℂ →⋆ₐ[ℂ] Z.adjointable where
  toFun g := s.mat (g.map (algebraMap ℂ W.adjointable))
  map_one' := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), map_one]
  map_mul' g h := by
    rw [Matrix.map_mul, map_mul]
  map_zero' := by
    rw [Matrix.map_zero _ (map_zero _), map_zero]
  map_add' g h := by
    rw [Matrix.map_add _ (map_add _), map_add]
  commutes' r := by
    have h : (algebraMap ℂ (Matrix ι ι ℂ) r).map (algebraMap ℂ W.adjointable) =
        algebraMap ℂ (Matrix ι ι W.adjointable) r := by
      rw [algebraMap_eq_diagonal, diagonal_map (map_zero _), algebraMap_eq_diagonal]
      rfl
    rw [h]
    exact AlgHomClass.commutes s.mat r
  map_star' g := by
    rw [← map_star, star_eq_conjTranspose, star_eq_conjTranspose,
      conjTranspose_map _ fun c => algebraMap_star_comm c]

theorem lift_scalarMatrix_comm (X : W.adjointable) (g : Matrix ι ι ℂ) :
    s.lift X * s.scalarMatrix g = s.scalarMatrix g * s.lift X := by
  change s.mat _ * s.mat _ = s.mat _ * s.mat _
  rw [← map_mul, ← map_mul]
  refine congrArg s.mat (Matrix.ext fun p q => ?_)
  rw [diagonal_mul, mul_diagonal, map_apply]
  exact (Algebra.commutes (g p q) X).symm

theorem comp_lift (X : W.adjointable) (p : ι) (z : Z.V) :
    s.comp p ((s.lift X).val z) = X.val (s.comp p z) := by
  change s.comp p ((s.mat (diagonal fun _ => X)).val z) = _
  rw [comp_mat, Finset.sum_eq_single p]
  · rw [diagonal_apply_eq]
  · intro q _ hq
    rw [diagonal_apply_ne _ (Ne.symm hq)]
    rfl
  · exact fun h => absurd (Finset.mem_univ p) h

theorem comp_scalarMatrix (g : Matrix ι ι ℂ) (p : ι) (z : Z.V) :
    s.comp p ((s.scalarMatrix g).val z) = ∑ q, g p q • s.comp q z := by
  change s.comp p ((s.mat (g.map (algebraMap ℂ W.adjointable))).val z) = _
  rw [comp_mat]
  exact Finset.sum_congr rfl fun q _ => rfl

theorem lift_mem_compact {X : W.adjointable} (h : X.val ∈ W.compactOperators) :
    (s.lift X).val ∈ Z.compactOperators :=
  s.mat_mem_compact fun p q => by
    rcases eq_or_ne p q with e | e
    · rw [e, diagonal_apply_eq]
      exact h
    · rw [diagonal_apply_ne _ e]
      exact W.compactOperators.zero_mem

end Slots

end Bost.Asymptotic
