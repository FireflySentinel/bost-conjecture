module

public import Bost.Criterion.Universal.ScalarTensor
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public noncomputable section

open scoped InnerProductSpace MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator
open TensorProduct Filter

namespace Bost.Criterion.Universal.HilbertTensor

open Analytic Statement KK RealCStar

universe w v u

variable {𝕜 : Type} [RCLike 𝕜]

variable {N : Type v} [NonUnitalNormedRing N] [StarRing N] [CStarRing N]
  [NormedSpace 𝕜 N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)]
  (M : HilbertModule.{0,v,u} 𝕜 N) (H : Type w) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

def pairOn (v : H) (n : M.V) : H ⊗[𝕜] M.V →ₗ[𝕜] N :=
  TensorProduct.lift ((LinearMap.lsmul 𝕜 N).compl₁₂ (innerSL 𝕜 v).toLinearMap (M.innerLinear n))

omit [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairOn_tmul (v : H) (n : M.V) (w : H) (m : M.V) :
    pairOn (𝕜 := 𝕜) M H v n (w ⊗ₜ m) = inner 𝕜 v w • (M.inner n m) := rfl

def pairSL : (H ⊗[𝕜] M.V) →ₗ⋆[𝕜] ((H ⊗[𝕜] M.V) →ₗ[𝕜] N) :=
  TensorProduct.lift (LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (starRingEnd 𝕜) (pairOn (𝕜 := 𝕜) M H)
    (fun v v' n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.add_apply, pairOn_tmul, inner_add_left, add_smul])
    (fun r v n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.smul_apply, pairOn_tmul, starRingEnd_apply]
      rw [inner_smul_left, ← RCLike.star_def, mul_smul])
    (fun v n n' => TensorProduct.ext' fun w m => by
      simp only [LinearMap.add_apply, pairOn_tmul, M.inner_add_left, smul_add])
    (fun r v n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.smul_apply, pairOn_tmul, M.inner_smul_left, starRingEnd_apply]
      rw [smul_comm]))

omit [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
@[simp] theorem pairSL_tmul (v : H) (n : M.V) (w : H) (m : M.V) :
    pairSL (𝕜 := 𝕜) M H (v ⊗ₜ n) (w ⊗ₜ m) = inner 𝕜 v w • (M.inner n m) := rfl

omit [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairSL_add_left (x x' y : H ⊗[𝕜] M.V) :
    pairSL (𝕜 := 𝕜) M H (x + x') y = pairSL (𝕜 := 𝕜) M H x y + pairSL (𝕜 := 𝕜) M H x' y := by
  rw [map_add, LinearMap.add_apply]

omit [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairSL_star (x y : H ⊗[𝕜] M.V) : star (pairSL (𝕜 := 𝕜) M H x y) = pairSL (𝕜 := 𝕜) M H y x := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m => rw [pairSL_tmul, pairSL_tmul, star_smul, M.inner_star, RCLike.star_def, inner_conj_symm]
    | add y y' hy hy' => rw [map_add (pairSL (𝕜 := 𝕜) M H (v ⊗ₜ n)), star_add, hy, hy', pairSL_add_left]
  | add x x' hx hx' => rw [pairSL_add_left, star_add, hx, hx', map_add]

def right : N →ₗ[𝕜] (H ⊗[𝕜] M.V →ₗ[𝕜] H ⊗[𝕜] M.V) :=
  (LinearMap.lTensorHom (M := H)).comp
    (({ toFun := ContinuousLinearMap.toLinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } : (M.V →L[𝕜] M.V) →ₗ[𝕜] (M.V →ₗ[𝕜] M.V)).comp M.right.toLinearMap)

omit [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
@[simp] theorem right_tmul (b : N) (v : H) (n : M.V) : right (𝕜 := 𝕜) M H b (v ⊗ₜ n) = v ⊗ₜ (M.right b n) := rfl

omit [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem right_mul (b d : N) (x : H ⊗[𝕜] M.V) : right (𝕜 := 𝕜) M H (b * d) x = right (𝕜 := 𝕜) M H d (right (𝕜 := 𝕜) M H b x) := by
  induction x with
  | tmul v n => rw [right_tmul, right_tmul, right_tmul, M.right_mul]
  | add x x' hx hx' => rw [map_add, map_add, map_add, hx, hx']

omit [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairSL_right (x y : H ⊗[𝕜] M.V) (b : N) :
    pairSL (𝕜 := 𝕜) M H x (right (𝕜 := 𝕜) M H b y) = pairSL (𝕜 := 𝕜) M H x y * b := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m => rw [right_tmul, pairSL_tmul, pairSL_tmul, M.inner_right, smul_mul_assoc]
    | add y y' hy hy' => simp only [map_add, hy, hy', add_mul]
  | add x x' hx hx' => rw [pairSL_add_left, pairSL_add_left, hx, hx', add_mul]

omit [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem exists_sum_tmul (x : H ⊗[𝕜] M.V) :
    ∃ k : ℕ, ∃ v : Fin k → H, ∃ a : Fin k → M.V, x = ∑ i, v i ⊗ₜ a i := by
  induction x with
  | tmul v n => exact ⟨1, fun _ => v, fun _ => n, by rw [Fin.sum_univ_one]⟩
  | add x y hx hy =>
    obtain ⟨k, v, a, rfl⟩ := hx
    obtain ⟨l, u, b, rfl⟩ := hy
    refine ⟨k + l, Fin.addCases v u, Fin.addCases a b, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

omit [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairSL_sum {k : ℕ} (v : Fin k → H) (a : Fin k → M.V) :
    pairSL (𝕜 := 𝕜) M H (∑ i, v i ⊗ₜ a i) (∑ j, v j ⊗ₜ a j) =
      ∑ i, ∑ j, inner 𝕜 (v i) (v j) • (M.inner (a i) (a j)) := by
  simp only [map_sum, LinearMap.sum_apply, pairSL_tmul]
  exact Finset.sum_comm

theorem pairSL_nonneg (x : H ⊗[𝕜] M.V) : RealCStar.IsPos (pairSL (𝕜 := 𝕜) M H x x) := by
  obtain ⟨k, v, a, rfl⟩ := exists_sum_tmul (𝕜 := 𝕜) M H x
  obtain ⟨S, hS⟩ := Universal.gramFactor 𝕜 v
  have hentry (i j : Fin k) : inner 𝕜 (v i) (v j) = ∑ l, star (S l i) * S l j := by
    have h := congrArg (fun T : Matrix (Fin k) (Fin k) 𝕜 => T i j) hS
    simpa only [Matrix.gram_apply, Matrix.mul_apply, Matrix.star_apply] using h
  have hsum : ∑ i, ∑ j, inner 𝕜 (v i) (v j) • (M.inner (a i) (a j)) =
      ∑ l, M.inner (∑ i, S l i • a i) (∑ j, S l j • a j) := calc
    _ = ∑ i, ∑ j, ∑ l, (star (S l i) * S l j) • (M.inner (a i) (a j)) := by
      simp only [hentry, Finset.sum_smul]
    _ = ∑ l, ∑ i, ∑ j, (star (S l i) * S l j) • (M.inner (a i) (a j)) :=
      (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hleft (z : M.V) (t : Finset (Fin k)) :
          M.inner (∑ i ∈ t, S l i • a i) z = ∑ i ∈ t, M.inner (S l i • a i) z := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert i t hi ih => rw [Finset.sum_insert hi, M.inner_add_left, ih, Finset.sum_insert hi]
      rw [hleft]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show M.inner (S l i • a i) (∑ j, S l j • a j) = ∑ j, M.inner (S l i • a i) (S l j • a j) from
        map_sum (M.innerLinear (S l i • a i)) _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [M.inner_smul_left, M.inner_smul, smul_smul]
  rw [pairSL_sum, hsum]
  let b (l : Fin k) : M.V := ∑ i, S l i • a i
  change RealCStar.IsPos (∑ l, M.inner (b l) (b l))
  have hpos (s : Finset (Fin k)) : RealCStar.IsPos (∑ l ∈ s, M.inner (b l) (b l)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (RealCStar.isPos_star_mul_self (0 : N))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact RealCStar.IsPos.add (Fact.out : IsCStar 𝕜 N) (M.inner_positive _) ih
  exact hpos Finset.univ

abbrev pre : Fiber.PreHilbert.{max w u} 𝕜 N where
  X := H ⊗[𝕜] M.V
  pair x := pairSL (𝕜 := 𝕜) M H x
  pair_star := pairSL_star (𝕜 := 𝕜) M H
  pair_nonneg := pairSL_nonneg (𝕜 := 𝕜) M H
  right := right (𝕜 := 𝕜) M H
  right_mul := right_mul (𝕜 := 𝕜) M H
  pair_right := pairSL_right (𝕜 := 𝕜) M H

abbrev hilb : HilbertModule 𝕜 N := (pre (𝕜 := 𝕜) M H).toModule

def tmulLin : H →ₗ[𝕜] M.V →ₗ[𝕜] (hilb (𝕜 := 𝕜) M H).V :=
  (TensorProduct.mk 𝕜 H M.V).compr₂ (pre (𝕜 := 𝕜) M H).embed

theorem tmulLin_apply (v : H) (n : M.V) : tmulLin (𝕜 := 𝕜) M H v n = (pre (𝕜 := 𝕜) M H).embed (v ⊗ₜ n) := rfl

theorem norm_embed_tmul (v : H) (n : M.V) : ‖(pre (𝕜 := 𝕜) M H).embed (v ⊗ₜ n)‖ = ‖v‖ * ‖n‖ := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (by positivity)
    rw [(pre (𝕜 := 𝕜) M H).norm_embed_sq]
    change ‖inner 𝕜 v v • (M.inner n n)‖ ≤ _
    rw [norm_smul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v), M.inner_norm, mul_pow, pow_two ‖n‖]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [(pre (𝕜 := 𝕜) M H).norm_embed_sq]
    change _ ≤ ‖inner 𝕜 v v • (M.inner n n)‖
    rw [norm_smul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v), M.inner_norm, mul_pow, pow_two ‖n‖]

def tmul : H →L[𝕜] M.V →L[𝕜] (hilb (𝕜 := 𝕜) M H).V :=
  (tmulLin (𝕜 := 𝕜) M H).mkContinuous₂ 1 fun v n => by
    rw [one_mul, tmulLin_apply, norm_embed_tmul]

@[simp] theorem tmul_apply (v : H) (n : M.V) : tmul (𝕜 := 𝕜) M H v n = (pre (𝕜 := 𝕜) M H).embed (v ⊗ₜ n) := rfl

theorem norm_tmul (v : H) (n : M.V) : ‖tmul (𝕜 := 𝕜) M H v n‖ = ‖v‖ * ‖n‖ := norm_embed_tmul (𝕜 := 𝕜) M H v n

theorem inner_tmul (v w : H) (n m : M.V) :
    (hilb (𝕜 := 𝕜) M H).inner (tmul (𝕜 := 𝕜) M H v n) (tmul (𝕜 := 𝕜) M H w m) = inner 𝕜 v w • (M.inner n m) :=
  (pre (𝕜 := 𝕜) M H).inner_embed _ _

theorem right_tmul_eq (b : N) (v : H) (n : M.V) :
    (hilb (𝕜 := 𝕜) M H).right b (tmul (𝕜 := 𝕜) M H v n) = tmul (𝕜 := 𝕜) M H v (M.right b n) :=
  (pre (𝕜 := 𝕜) M H).right_embed _ _

theorem embed_sum_tmul (x : H ⊗[𝕜] M.V) :
    (pre (𝕜 := 𝕜) M H).embed x ∈ Submodule.span 𝕜 (Set.range fun p : H × M.V => tmul (𝕜 := 𝕜) M H p.1 p.2) := by
  induction x with
  | tmul v n => exact Submodule.subset_span ⟨(v, n), rfl⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem dense_span_tmul :
    Dense (Submodule.span 𝕜 (Set.range fun p : H × M.V => tmul (𝕜 := 𝕜) M H p.1 p.2) : Set (hilb (𝕜 := 𝕜) M H).V) :=
  (pre (𝕜 := 𝕜) M H).denseRange_embed.mono (Set.range_subset_iff.mpr (embed_sum_tmul (𝕜 := 𝕜) M H))

theorem ext_tmul {F G : (hilb (𝕜 := 𝕜) M H).V →L[𝕜] (hilb (𝕜 := 𝕜) M H).V}
    (h : ∀ v n, F (tmul (𝕜 := 𝕜) M H v n) = G (tmul (𝕜 := 𝕜) M H v n)) : F = G :=
  (pre (𝕜 := 𝕜) M H).ext_embed fun (x : H ⊗[𝕜] M.V) => by
    induction x with
    | tmul v n => exact h v n
    | add x y hx hy => simp only [map_add, hx, hy]

theorem separableSpace [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace M.V] :
    TopologicalSpace.SeparableSpace (hilb (𝕜 := 𝕜) M H).V := by
  have hr : TopologicalSpace.IsSeparable (Set.range fun p : H × M.V => tmul (𝕜 := 𝕜) M H p.1 p.2) :=
    TopologicalSpace.isSeparable_range ((tmul (𝕜 := 𝕜) M H).continuous₂)
  have hs := (hr.span (R := 𝕜)).closure
  rw [(dense_span_tmul (𝕜 := 𝕜) M H).closure_eq] at hs
  exact TopologicalSpace.isSeparable_univ_iff.mp hs

end Bost.Criterion.Universal.HilbertTensor
