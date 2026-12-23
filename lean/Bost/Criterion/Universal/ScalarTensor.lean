module

public import Bost.KK.Fiber.PreHilbert
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public noncomputable section

open scoped InnerProductSpace MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator
open TensorProduct Filter

namespace Bost.Criterion.Universal

open Analytic Statement KK RealCStar

universe w v

variable {𝕜 : Type} [RCLike 𝕜]

theorem gramFactor (𝕜 : Type) [RCLike 𝕜] {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {k : ℕ} (v : Fin k → H) :
    ∃ S : Matrix (Fin k) (Fin k) 𝕜, Matrix.gram 𝕜 v = star S * S := by
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.posSemidef_gram 𝕜 v).nonneg

variable (N : Type v) [NonUnitalNormedRing N] [StarRing N] [CStarRing N]
  [NormedSpace 𝕜 N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N]
  [CompleteSpace N] [Fact (IsCStar 𝕜 N)]
  (H : Type w) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

def pairOn (v : H) (n : N) : H ⊗[𝕜] N →ₗ[𝕜] N :=
  TensorProduct.lift ((LinearMap.lsmul 𝕜 N).compl₁₂ (innerSL 𝕜 v).toLinearMap (LinearMap.mulLeft 𝕜 (star n)))

omit [CStarRing N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairOn_tmul (v : H) (n : N) (w : H) (m : N) :
    pairOn (𝕜 := 𝕜) N H v n (w ⊗ₜ m) = inner 𝕜 v w • (star n * m) := rfl

def pairSL : (H ⊗[𝕜] N) →ₗ⋆[𝕜] ((H ⊗[𝕜] N) →ₗ[𝕜] N) :=
  TensorProduct.lift (LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (starRingEnd 𝕜) (pairOn (𝕜 := 𝕜) N H)
    (fun v v' n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.add_apply, pairOn_tmul, inner_add_left, add_smul])
    (fun r v n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.smul_apply, pairOn_tmul, starRingEnd_apply]
      rw [inner_smul_left, ← RCLike.star_def, mul_smul])
    (fun v n n' => TensorProduct.ext' fun w m => by
      simp only [LinearMap.add_apply, pairOn_tmul, star_add, add_mul, smul_add])
    (fun r v n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.smul_apply, pairOn_tmul, star_smul, starRingEnd_apply, smul_mul_assoc]
      rw [smul_comm]))

omit [CStarRing N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
@[simp] theorem pairSL_tmul (v : H) (n : N) (w : H) (m : N) :
    pairSL (𝕜 := 𝕜) N H (v ⊗ₜ n) (w ⊗ₜ m) = inner 𝕜 v w • (star n * m) := rfl

omit [CStarRing N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairSL_add_left (x x' y : H ⊗[𝕜] N) :
    pairSL (𝕜 := 𝕜) N H (x + x') y = pairSL (𝕜 := 𝕜) N H x y + pairSL (𝕜 := 𝕜) N H x' y := by
  rw [map_add, LinearMap.add_apply]

omit [CStarRing N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairSL_star (x y : H ⊗[𝕜] N) : star (pairSL (𝕜 := 𝕜) N H x y) = pairSL (𝕜 := 𝕜) N H y x := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m => rw [pairSL_tmul, pairSL_tmul, star_smul, star_mul, star_star, RCLike.star_def, inner_conj_symm]
    | add y y' hy hy' => rw [map_add (pairSL (𝕜 := 𝕜) N H (v ⊗ₜ n)), star_add, hy, hy', pairSL_add_left]
  | add x x' hx hx' => rw [pairSL_add_left, star_add, hx, hx', map_add]

def right : N →ₗ[𝕜] (H ⊗[𝕜] N →ₗ[𝕜] H ⊗[𝕜] N) :=
  (LinearMap.lTensorHom (M := H)).comp (LinearMap.mul 𝕜 N).flip

omit [StarRing N] [CStarRing N] [StarModule 𝕜 N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
@[simp] theorem right_tmul (b : N) (v : H) (n : N) : right (𝕜 := 𝕜) N H b (v ⊗ₜ n) = v ⊗ₜ (n * b) := rfl

omit [StarRing N] [CStarRing N] [StarModule 𝕜 N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem right_mul (b d : N) (x : H ⊗[𝕜] N) : right (𝕜 := 𝕜) N H (b * d) x = right (𝕜 := 𝕜) N H d (right (𝕜 := 𝕜) N H b x) := by
  induction x with
  | tmul v n => rw [right_tmul, right_tmul, right_tmul, mul_assoc]
  | add x x' hx hx' => rw [map_add, map_add, map_add, hx, hx']

omit [CStarRing N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairSL_right (x y : H ⊗[𝕜] N) (b : N) :
    pairSL (𝕜 := 𝕜) N H x (right (𝕜 := 𝕜) N H b y) = pairSL (𝕜 := 𝕜) N H x y * b := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m => rw [right_tmul, pairSL_tmul, pairSL_tmul, smul_mul_assoc, mul_assoc]
    | add y y' hy hy' => simp only [map_add, hy, hy', add_mul]
  | add x x' hx hx' => rw [pairSL_add_left, pairSL_add_left, hx, hx', add_mul]

omit [StarRing N] [CStarRing N] [StarModule 𝕜 N] [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem exists_sum_tmul (x : H ⊗[𝕜] N) :
    ∃ k : ℕ, ∃ v : Fin k → H, ∃ a : Fin k → N, x = ∑ i, v i ⊗ₜ a i := by
  induction x with
  | tmul v n => exact ⟨1, fun _ => v, fun _ => n, by rw [Fin.sum_univ_one]⟩
  | add x y hx hy =>
    obtain ⟨k, v, a, rfl⟩ := hx
    obtain ⟨l, u, b, rfl⟩ := hy
    refine ⟨k + l, Fin.addCases v u, Fin.addCases a b, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

omit [CStarRing N] [CompleteSpace N] [Fact (IsCStar 𝕜 N)] in
theorem pairSL_sum {k : ℕ} (v : Fin k → H) (a : Fin k → N) :
    pairSL (𝕜 := 𝕜) N H (∑ i, v i ⊗ₜ a i) (∑ j, v j ⊗ₜ a j) =
      ∑ i, ∑ j, inner 𝕜 (v i) (v j) • (star (a i) * a j) := by
  simp only [map_sum, LinearMap.sum_apply, pairSL_tmul]
  exact Finset.sum_comm

theorem pairSL_nonneg (x : H ⊗[𝕜] N) : RealCStar.IsPos (pairSL (𝕜 := 𝕜) N H x x) := by
  obtain ⟨k, v, a, rfl⟩ := exists_sum_tmul (𝕜 := 𝕜) N H x
  obtain ⟨S, hS⟩ := gramFactor 𝕜 v
  have hentry (i j : Fin k) : inner 𝕜 (v i) (v j) = ∑ l, star (S l i) * S l j := by
    have h := congrArg (fun T : Matrix (Fin k) (Fin k) 𝕜 => T i j) hS
    simpa only [Matrix.gram_apply, Matrix.mul_apply, Matrix.star_apply] using h
  have hsum : ∑ i, ∑ j, inner 𝕜 (v i) (v j) • (star (a i) * a j) =
      ∑ l, star (∑ i, S l i • a i) * (∑ j, S l j • a j) := calc
    _ = ∑ i, ∑ j, ∑ l, (star (S l i) * S l j) • (star (a i) * a j) := by
      simp only [hentry, Finset.sum_smul]
    _ = ∑ l, ∑ i, ∑ j, (star (S l i) * S l j) • (star (a i) * a j) :=
      (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_smul, smul_mul_smul_comm]
  rw [pairSL_sum, hsum]
  let b (l : Fin k) : N := ∑ i, S l i • a i
  change RealCStar.IsPos (∑ l, star (b l) * b l)
  have hpos (s : Finset (Fin k)) : RealCStar.IsPos (∑ l ∈ s, star (b l) * b l) := by
    induction s using Finset.induction_on with
    | empty => simpa using (RealCStar.isPos_star_mul_self (0 : N))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact RealCStar.IsPos.add (Fact.out : IsCStar 𝕜 N) (RealCStar.isPos_star_mul_self _) ih
  exact hpos Finset.univ

abbrev pre : Fiber.PreHilbert.{max w v} 𝕜 N where
  X := H ⊗[𝕜] N
  pair x := pairSL (𝕜 := 𝕜) N H x
  pair_star := pairSL_star (𝕜 := 𝕜) N H
  pair_nonneg := pairSL_nonneg (𝕜 := 𝕜) N H
  right := right (𝕜 := 𝕜) N H
  right_mul := right_mul (𝕜 := 𝕜) N H
  pair_right := pairSL_right (𝕜 := 𝕜) N H

abbrev hilb : HilbertModule 𝕜 N := (pre (𝕜 := 𝕜) N H).toModule

def tmulLin : H →ₗ[𝕜] N →ₗ[𝕜] (hilb (𝕜 := 𝕜) N H).V :=
  (TensorProduct.mk 𝕜 H N).compr₂ (pre (𝕜 := 𝕜) N H).embed

theorem tmulLin_apply (v : H) (n : N) : tmulLin (𝕜 := 𝕜) N H v n = (pre (𝕜 := 𝕜) N H).embed (v ⊗ₜ n) := rfl

theorem norm_embed_tmul (v : H) (n : N) : ‖(pre (𝕜 := 𝕜) N H).embed (v ⊗ₜ n)‖ = ‖v‖ * ‖n‖ := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (by positivity)
    rw [(pre (𝕜 := 𝕜) N H).norm_embed_sq]
    change ‖inner 𝕜 v v • (star n * n)‖ ≤ _
    rw [norm_smul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v), CStarRing.norm_star_mul_self, mul_pow, pow_two ‖n‖]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [(pre (𝕜 := 𝕜) N H).norm_embed_sq]
    change _ ≤ ‖inner 𝕜 v v • (star n * n)‖
    rw [norm_smul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v), CStarRing.norm_star_mul_self, mul_pow, pow_two ‖n‖]

def tmul : H →L[𝕜] N →L[𝕜] (hilb (𝕜 := 𝕜) N H).V :=
  (tmulLin (𝕜 := 𝕜) N H).mkContinuous₂ 1 fun v n => by
    rw [one_mul, tmulLin_apply, norm_embed_tmul]

@[simp] theorem tmul_apply (v : H) (n : N) : tmul (𝕜 := 𝕜) N H v n = (pre (𝕜 := 𝕜) N H).embed (v ⊗ₜ n) := rfl

theorem norm_tmul (v : H) (n : N) : ‖tmul (𝕜 := 𝕜) N H v n‖ = ‖v‖ * ‖n‖ := norm_embed_tmul (𝕜 := 𝕜) N H v n

theorem inner_tmul (v w : H) (n m : N) :
    (hilb (𝕜 := 𝕜) N H).inner (tmul (𝕜 := 𝕜) N H v n) (tmul (𝕜 := 𝕜) N H w m) = inner 𝕜 v w • (star n * m) :=
  (pre (𝕜 := 𝕜) N H).inner_embed _ _

theorem right_tmul_eq (b : N) (v : H) (n : N) :
    (hilb (𝕜 := 𝕜) N H).right b (tmul (𝕜 := 𝕜) N H v n) = tmul (𝕜 := 𝕜) N H v (n * b) :=
  (pre (𝕜 := 𝕜) N H).right_embed _ _

theorem embed_sum_tmul (x : H ⊗[𝕜] N) :
    (pre (𝕜 := 𝕜) N H).embed x ∈ Submodule.span 𝕜 (Set.range fun p : H × N => tmul (𝕜 := 𝕜) N H p.1 p.2) := by
  induction x with
  | tmul v n => exact Submodule.subset_span ⟨(v, n), rfl⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem dense_span_tmul :
    Dense (Submodule.span 𝕜 (Set.range fun p : H × N => tmul (𝕜 := 𝕜) N H p.1 p.2) : Set (hilb (𝕜 := 𝕜) N H).V) :=
  (pre (𝕜 := 𝕜) N H).denseRange_embed.mono (Set.range_subset_iff.mpr (embed_sum_tmul (𝕜 := 𝕜) N H))

theorem ext_tmul {F G : (hilb (𝕜 := 𝕜) N H).V →L[𝕜] (hilb (𝕜 := 𝕜) N H).V}
    (h : ∀ v n, F (tmul (𝕜 := 𝕜) N H v n) = G (tmul (𝕜 := 𝕜) N H v n)) : F = G :=
  (pre (𝕜 := 𝕜) N H).ext_embed fun (x : H ⊗[𝕜] N) => by
    induction x with
    | tmul v n => exact h v n
    | add x y hx hy => simp only [map_add, hx, hy]

theorem separableSpace [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace N] :
    TopologicalSpace.SeparableSpace (hilb (𝕜 := 𝕜) N H).V := by
  have hr : TopologicalSpace.IsSeparable (Set.range fun p : H × N => tmul (𝕜 := 𝕜) N H p.1 p.2) :=
    TopologicalSpace.isSeparable_range ((tmul (𝕜 := 𝕜) N H).continuous₂)
  have hs := (hr.span (R := 𝕜)).closure
  rw [(dense_span_tmul (𝕜 := 𝕜) N H).closure_eq] at hs
  exact TopologicalSpace.isSeparable_univ_iff.mp hs

end Bost.Criterion.Universal
