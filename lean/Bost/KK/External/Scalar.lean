module

public import Bost.KK.External.PreHilbert
public import Bost.Analytic.HilbertModuleGram
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

noncomputable section
open TensorProduct Filter
open scoped ComplexOrder Topology

namespace Bost.KK.External.Scalar

open Analytic

universe w v

variable (N : Type v) [NonUnitalCStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  (M : HilbertModule.{0, 0, w} ℂ ℂ)

theorem right_eq_smul (z : ℂ) (x : M.V) : M.right z x = z • x :=
  M.eq_of_inner_eq fun y => by rw [M.inner_right, M.inner_smul, smul_eq_mul, mul_comm]

def pairOn (v : M.V) (n : N) : M.V ⊗[ℂ] N →ₗ[ℂ] N :=
  TensorProduct.lift ((LinearMap.lsmul ℂ N).compl₁₂ (M.innerLinear v) (LinearMap.mulLeft ℂ (star n)))

omit [PartialOrder N] [StarOrderedRing N] in
theorem pairOn_tmul (v : M.V) (n : N) (w : M.V) (m : N) :
    pairOn N M v n (w ⊗ₜ m) = M.inner v w • (star n * m) := rfl

def pairSL : (M.V ⊗[ℂ] N) →ₗ⋆[ℂ] ((M.V ⊗[ℂ] N) →ₗ[ℂ] N) :=
  TensorProduct.lift (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ) (pairOn N M)
    (fun v v' n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.add_apply, pairOn_tmul, M.inner_add_left, add_smul])
    (fun r v n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.smul_apply, pairOn_tmul, M.inner_smul_left, starRingEnd_apply, smul_assoc])
    (fun v n n' => TensorProduct.ext' fun w m => by
      simp only [LinearMap.add_apply, pairOn_tmul, star_add, add_mul, smul_add])
    (fun r v n => TensorProduct.ext' fun w m => by
      simp only [LinearMap.smul_apply, pairOn_tmul, star_smul, starRingEnd_apply, smul_mul_assoc]
      rw [smul_comm]))

omit [PartialOrder N] [StarOrderedRing N] in
@[simp] theorem pairSL_tmul (v : M.V) (n : N) (w : M.V) (m : N) :
    pairSL N M (v ⊗ₜ n) (w ⊗ₜ m) = M.inner v w • (star n * m) := rfl

omit [PartialOrder N] [StarOrderedRing N] in
theorem pairSL_add_left (x x' y : M.V ⊗[ℂ] N) :
    pairSL N M (x + x') y = pairSL N M x y + pairSL N M x' y := by
  rw [map_add, LinearMap.add_apply]

omit [PartialOrder N] [StarOrderedRing N] in
theorem pairSL_star (x y : M.V ⊗[ℂ] N) : star (pairSL N M x y) = pairSL N M y x := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m => rw [pairSL_tmul, pairSL_tmul, star_smul, star_mul, star_star, M.inner_star]
    | add y y' hy hy' => rw [map_add (pairSL N M (v ⊗ₜ n)), star_add, hy, hy', pairSL_add_left]
  | add x x' hx hx' => rw [pairSL_add_left, star_add, hx, hx', map_add]

def right : N →ₗ[ℂ] (M.V ⊗[ℂ] N →ₗ[ℂ] M.V ⊗[ℂ] N) :=
  (LinearMap.lTensorHom (M := M.V)).comp (LinearMap.mul ℂ N).flip

omit [PartialOrder N] [StarOrderedRing N] in
@[simp] theorem right_tmul (b : N) (v : M.V) (n : N) : right N M b (v ⊗ₜ n) = v ⊗ₜ (n * b) := rfl

omit [PartialOrder N] [StarOrderedRing N] in
theorem pairSL_right (x y : M.V ⊗[ℂ] N) (b : N) :
    pairSL N M x (right N M b y) = pairSL N M x y * b := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m => rw [right_tmul, pairSL_tmul, pairSL_tmul, smul_mul_assoc, mul_assoc]
    | add y y' hy hy' => simp only [map_add, hy, hy', add_mul]
  | add x x' hx hx' => rw [pairSL_add_left, pairSL_add_left, hx, hx', add_mul]

omit [PartialOrder N] [StarOrderedRing N] in
theorem exists_sum_tmul (x : M.V ⊗[ℂ] N) :
    ∃ k : ℕ, ∃ v : Fin k → M.V, ∃ a : Fin k → N, x = ∑ i, v i ⊗ₜ a i := by
  induction x with
  | tmul v n => exact ⟨1, fun _ => v, fun _ => n, by rw [Fin.sum_univ_one]⟩
  | add x y hx hy =>
    obtain ⟨k, v, a, rfl⟩ := hx
    obtain ⟨l, u, b, rfl⟩ := hy
    refine ⟨k + l, Fin.addCases v u, Fin.addCases a b, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]

omit [PartialOrder N] [StarOrderedRing N] in
theorem pairSL_sum {k : ℕ} (v : Fin k → M.V) (a : Fin k → N) :
    pairSL N M (∑ i, v i ⊗ₜ a i) (∑ j, v j ⊗ₜ a j) =
      ∑ i, ∑ j, M.inner (v i) (v j) • (star (a i) * a j) := by
  simp only [map_sum, LinearMap.sum_apply, pairSL_tmul]
  exact Finset.sum_comm

theorem pairSL_nonneg (x : M.V ⊗[ℂ] N) : 0 ≤ pairSL N M x x := by
  obtain ⟨k, v, a, rfl⟩ := exists_sum_tmul N M x
  obtain ⟨S, hS⟩ := M.gramMatrix_factor v
  have hentry (i j : Fin k) : M.inner (v i) (v j) = ∑ l, star (S l i) * S l j := by
    have h := congrArg (fun T : CStarMatrix (Fin k) (Fin k) ℂ => T i j) hS
    simpa only [M.gramMatrix_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply] using h
  have hsum : ∑ i, ∑ j, M.inner (v i) (v j) • (star (a i) * a j) =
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
  exact Finset.sum_nonneg fun l _ => star_mul_self_nonneg _

abbrev pre : PreHilbert.{max w v} N where
  X := M.V ⊗[ℂ] N
  pair x := pairSL N M x
  pair_star := pairSL_star N M
  pair_nonneg := pairSL_nonneg N M
  right := right N M
  pair_right := pairSL_right N M

abbrev hilb : HilbertModule ℂ N := (pre N M).toModule

def tmulLin : M.V →ₗ[ℂ] N →ₗ[ℂ] (hilb N M).V :=
  (TensorProduct.mk ℂ M.V N).compr₂ (pre N M).embed

theorem tmulLin_apply (v : M.V) (n : N) : tmulLin N M v n = (pre N M).embed (v ⊗ₜ n) := rfl

theorem norm_embed_tmul (v : M.V) (n : N) : ‖(pre N M).embed (v ⊗ₜ n)‖ = ‖v‖ * ‖n‖ := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (by positivity)
    rw [(pre N M).norm_embed_sq]
    change ‖M.inner v v • (star n * n)‖ ≤ _
    rw [norm_smul, M.inner_norm, CStarRing.norm_star_mul_self, mul_pow, pow_two ‖n‖]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [(pre N M).norm_embed_sq]
    change _ ≤ ‖M.inner v v • (star n * n)‖
    rw [norm_smul, M.inner_norm, CStarRing.norm_star_mul_self, mul_pow, pow_two ‖n‖]

def tmul : M.V →L[ℂ] N →L[ℂ] (hilb N M).V :=
  (tmulLin N M).mkContinuous₂ 1 fun v n => by
    rw [one_mul, tmulLin_apply, norm_embed_tmul]

@[simp] theorem tmul_apply (v : M.V) (n : N) : tmul N M v n = (pre N M).embed (v ⊗ₜ n) := rfl

theorem norm_tmul (v : M.V) (n : N) : ‖tmul N M v n‖ = ‖v‖ * ‖n‖ := norm_embed_tmul N M v n

theorem inner_tmul (v w : M.V) (n m : N) :
    (hilb N M).inner (tmul N M v n) (tmul N M w m) = M.inner v w • (star n * m) :=
  (pre N M).inner_embed _ _

theorem right_tmul_eq (b : N) (v : M.V) (n : N) :
    (hilb N M).right b (tmul N M v n) = tmul N M v (n * b) :=
  (pre N M).right_embed _ _

theorem embed_sum_tmul (x : M.V ⊗[ℂ] N) :
    (pre N M).embed x ∈ Submodule.span ℂ (Set.range fun p : M.V × N => tmul N M p.1 p.2) := by
  induction x with
  | tmul v n => exact Submodule.subset_span ⟨(v, n), rfl⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem dense_span_tmul :
    Dense (Submodule.span ℂ (Set.range fun p : M.V × N => tmul N M p.1 p.2) : Set (hilb N M).V) :=
  (pre N M).denseRange_embed.mono (Set.range_subset_iff.mpr (embed_sum_tmul N M))

theorem ext_tmul {F G : (hilb N M).V →L[ℂ] (hilb N M).V}
    (h : ∀ v n, F (tmul N M v n) = G (tmul N M v n)) : F = G :=
  (pre N M).ext_embed fun (x : M.V ⊗[ℂ] N) => by
    induction x with
    | tmul v n => exact h v n
    | add x y hx hy => simp only [map_add, hx, hy]

theorem separableSpace [TopologicalSpace.SeparableSpace M.V] [TopologicalSpace.SeparableSpace N] :
    TopologicalSpace.SeparableSpace (hilb N M).V := by
  have hr : TopologicalSpace.IsSeparable (Set.range fun p : M.V × N => tmul N M p.1 p.2) :=
    TopologicalSpace.isSeparable_range ((tmul N M).continuous₂)
  have hs := (hr.span (R := ℂ)).closure
  rw [(dense_span_tmul N M).closure_eq] at hs
  exact TopologicalSpace.isSeparable_univ_iff.mp hs

omit [PartialOrder N] [StarOrderedRing N] in
theorem pair_adjoint_of_tmul (f g : M.V ⊗[ℂ] N →ₗ[ℂ] M.V ⊗[ℂ] N)
    (h : ∀ v n w m, pairSL N M (f (v ⊗ₜ n)) (w ⊗ₜ m) = pairSL N M (v ⊗ₜ n) (g (w ⊗ₜ m)))
    (x y : M.V ⊗[ℂ] N) : pairSL N M (f x) y = pairSL N M x (g y) := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m => exact h v n w m
    | add y y' hy hy' => simp only [map_add, hy, hy']
  | add x x' hx hx' => rw [map_add f, pairSL_add_left, pairSL_add_left, hx, hx']

def endHom : M.adjointable →ₐ[ℂ] Module.End ℂ M.V where
  toFun T := T.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext x
    change (algebraMap ℂ (M.V →L[ℂ] M.V) r) x = r • x
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]

def ampAlg : M.adjointable →ₐ[ℂ] Module.End ℂ (M.V ⊗[ℂ] N) :=
  (Module.End.rTensorAlgHom ℂ M.V N).comp (endHom M)

omit [PartialOrder N] [StarOrderedRing N] in
@[simp] theorem ampAlg_tmul (T : M.adjointable) (v : M.V) (n : N) :
    ampAlg N M T (v ⊗ₜ n) = T.val v ⊗ₜ n := rfl

theorem ampAlg_adjoint (T : M.adjointable) (x y : M.V ⊗[ℂ] N) :
    (pre N M).pair (ampAlg N M T x) y = (pre N M).pair x (ampAlg N M (star T) y) :=
  pair_adjoint_of_tmul N M _ _ (fun v n w m => by
    rw [ampAlg_tmul, ampAlg_tmul, pairSL_tmul, pairSL_tmul, M.isAdjoint_star T v w]) x y

def leftMul : N →ₙₐ[ℂ] Module.End ℂ (M.V ⊗[ℂ] N) where
  toFun a := LinearMap.lTensor M.V (LinearMap.mulLeft ℂ a)
  map_smul' r a := TensorProduct.ext' fun v n => by
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      MonoidHom.id_apply, smul_mul_assoc, TensorProduct.tmul_smul]
  map_zero' := TensorProduct.ext' fun v n => by
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, zero_mul, TensorProduct.tmul_zero,
      LinearMap.zero_apply]
  map_add' a b := TensorProduct.ext' fun v n => by
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, add_mul, TensorProduct.tmul_add,
      LinearMap.add_apply]
  map_mul' a b := TensorProduct.ext' fun v n => by
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, Module.End.mul_apply, mul_assoc]

omit [PartialOrder N] [StarOrderedRing N] in
@[simp] theorem leftMul_tmul (a : N) (v : M.V) (n : N) :
    leftMul N M a (v ⊗ₜ n) = v ⊗ₜ (a * n) := rfl

omit [PartialOrder N] [StarOrderedRing N] in
theorem leftMul_adjoint (a : N) (x y : M.V ⊗[ℂ] N) :
    pairSL N M (leftMul N M a x) y = pairSL N M x (leftMul N M (star a) y) :=
  pair_adjoint_of_tmul N M _ _ (fun v n w m => by
    rw [leftMul_tmul, leftMul_tmul, pairSL_tmul, pairSL_tmul, star_mul, mul_assoc]) x y

theorem unitization_adjoint (u : Unitization ℂ N) (x y : M.V ⊗[ℂ] N) :
    (pre N M).pair ((leftMul N M).toAlgHom u x) y =
      (pre N M).pair x ((leftMul N M).toAlgHom (star u) y) := by
  change pairSL N M _ y = pairSL N M x _
  simp only [NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_star, Unitization.snd_star,
    LinearMap.add_apply, Module.algebraMap_end_apply, map_add, LinearMap.map_smulₛₗ,
    LinearMap.smul_apply, map_smul, starRingEnd_apply, leftMul_adjoint]

def amp : M.adjointable →⋆ₐ[ℂ] (hilb N M).adjointable :=
  (pre N M).mapHom (ampAlg N M) (ampAlg_adjoint N M)

def lmul : N →⋆ₙₐ[ℂ] (hilb N M).adjointable :=
  ((pre N M).mapHom (leftMul N M).toAlgHom (unitization_adjoint N M)).toNonUnitalStarAlgHom.comp
    (Unitization.inrNonUnitalStarAlgHom ℂ N)

@[simp] theorem amp_tmul (T : M.adjointable) (v : M.V) (n : N) :
    (amp N M T).val (tmul N M v n) = tmul N M (T.val v) n :=
  (pre N M).mapCLM_embed (ampAlg N M) (ampAlg_adjoint N M) T (v ⊗ₜ n)

@[simp] theorem lmul_tmul (a : N) (v : M.V) (n : N) :
    (lmul N M a).val (tmul N M v n) = tmul N M v (a * n) := by
  change (pre N M).mapCLM (leftMul N M).toAlgHom (unitization_adjoint N M) (a : Unitization ℂ N)
    ((pre N M).embed (v ⊗ₜ n)) = _
  rw [(pre N M).mapCLM_embed]
  simp only [NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, Unitization.snd_inr, map_zero,
    zero_add, leftMul_tmul, tmul_apply]

theorem norm_amp_le (T : M.adjointable) : ‖(amp N M T).val‖ ≤ ‖T‖ :=
  (pre N M).norm_mapCLM_le (ampAlg N M) (ampAlg_adjoint N M) T

theorem norm_lmul_le (a : N) : ‖(lmul N M a).val‖ ≤ ‖a‖ :=
  ((pre N M).norm_mapCLM_le (leftMul N M).toAlgHom (unitization_adjoint N M)
    (a : Unitization ℂ N)).trans_eq (Unitization.norm_inr a)

theorem amp_lmul_comm (T : M.adjointable) (a : N) :
    (amp N M T).val * (lmul N M a).val = (lmul N M a).val * (amp N M T).val :=
  ext_tmul N M fun v n => by
    simp only [mul_apply_eq_comp, amp_tmul, lmul_tmul]

def ampCLM : M.adjointable →L[ℂ] ((hilb N M).V →L[ℂ] (hilb N M).V) :=
  ({ toFun T := (amp N M T).val
     map_add' T S := by rw [map_add]; rfl
     map_smul' r T := by rw [map_smul]; rfl } : M.adjointable →ₗ[ℂ] _).mkContinuous 1 fun T => by
    rw [one_mul]
    exact norm_amp_le N M T

@[simp] theorem ampCLM_apply (T : M.adjointable) : ampCLM N M T = (amp N M T).val := rfl

def lmulCLM : N →L[ℂ] ((hilb N M).V →L[ℂ] (hilb N M).V) :=
  ({ toFun a := (lmul N M a).val
     map_add' a b := by rw [map_add]; rfl
     map_smul' r a := by rw [map_smul]; rfl } : N →ₗ[ℂ] _).mkContinuous 1 fun a => by
    rw [one_mul]
    exact norm_lmul_le N M a

@[simp] theorem lmulCLM_apply (a : N) : lmulCLM N M a = (lmul N M a).val := rfl

theorem rankOne_tmul (v w : M.V) (a b : N) :
    (hilb N M).rankOne (tmul N M v a) (tmul N M w b) =
      (amp N M (M.adjointableRankOne v w)).val * (lmul N M (a * star b)).val :=
  ext_tmul N M fun u m => by
    rw [HilbertModule.rankOne_apply, inner_tmul, right_tmul_eq, mul_apply_eq_comp,
      lmul_tmul, amp_tmul]
    change tmul N M v (a * (M.inner w u • (star b * m))) = tmul N M (M.rankOne v w u) (a * star b * m)
    rw [HilbertModule.rankOne_apply, right_eq_smul, map_smul, smul_apply,
      ← map_smul, mul_smul_comm, mul_assoc]

theorem amp_rankOne_mul_lmul_mem_compact (v w : M.V) (c : N) :
    (amp N M (M.adjointableRankOne v w)).val * (lmul N M c).val ∈ (hilb N M).compactOperators := by
  let S : Set N := {c | (amp N M (M.adjointableRankOne v w)).val * (lmul N M c).val ∈
    (hilb N M).compactOperators}
  have hS : IsClosed S := (hilb N M).isClosed_compactOperators.preimage
    ((ContinuousLinearMap.mul ℂ _ (amp N M (M.adjointableRankOne v w)).val).continuous.comp
      (lmulCLM N M).continuous)
  have hmem (a b : N) : a * star b ∈ S := by
    show (amp N M (M.adjointableRankOne v w)).val * (lmul N M (a * star b)).val ∈
      (hilb N M).compactOperators
    rw [← rankOne_tmul]
    exact (hilb N M).rankOne_mem_compact _ _
  have hu := CStarAlgebra.increasingApproximateUnit N
  have := hu.toIsApproximateUnit.neBot
  refine hS.mem_of_tendsto (hu.tendsto_mul_left c) ?_
  filter_upwards [hu.eventually_nonneg] with u hu0
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu0
  have h := hmem (c * star s) (star s)
  rwa [star_star, mul_assoc] at h

theorem amp_mul_lmul_mem_compact {T : M.adjointable} (hT : T.val ∈ M.compactOperators) (c : N) :
    (amp N M T).val * (lmul N M c).val ∈ (hilb N M).compactOperators :=
  M.mapsTo_compact_of_adjointable (hilb N M)
    (((ContinuousLinearMap.mul ℂ _).flip (lmul N M c).val).comp (ampCLM N M))
    (fun v w => amp_rankOne_mul_lmul_mem_compact N M v w c) hT

variable {N M}

omit [PartialOrder N] [StarOrderedRing N] in
theorem pair_twist (U : M.V →ₗ[ℂ] M.V) (σ : N →ₗ[ℂ] N)
    (hU : ∀ v w, M.inner (U v) (U w) = M.inner v w)
    (hσ : ∀ a b, σ (star a * b) = star (σ a) * σ b) (x y : M.V ⊗[ℂ] N) :
    pairSL N M (TensorProduct.map U σ x) (TensorProduct.map U σ y) = σ (pairSL N M x y) := by
  induction x with
  | tmul v n =>
    induction y with
    | tmul w m =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, pairSL_tmul, pairSL_tmul, hU, map_smul, hσ]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  | add x x' hx hx' =>
    rw [map_add (TensorProduct.map U σ), pairSL_add_left, pairSL_add_left, hx, hx', map_add]

theorem twist_bound (U : M.V →ₗ[ℂ] M.V) (σ : N →ₗ[ℂ] N)
    (hU : ∀ v w, M.inner (U v) (U w) = M.inner v w)
    (hσ : ∀ a b, σ (star a * b) = star (σ a) * σ b) (hn : ∀ a, ‖σ a‖ = ‖a‖) (x : (pre N M).X) :
    ‖(pre N M).pair (TensorProduct.map U σ x) (TensorProduct.map U σ x)‖ ≤
      1 ^ 2 * ‖(pre N M).pair x x‖ := by
  change ‖pairSL N M (TensorProduct.map U σ x) (TensorProduct.map U σ x)‖ ≤ 1 ^ 2 * ‖pairSL N M x x‖
  rw [pair_twist U σ hU hσ, hn, one_pow, one_mul]

def twist (U : M.V →ₗ[ℂ] M.V) (σ : N →ₗ[ℂ] N)
    (hU : ∀ v w, M.inner (U v) (U w) = M.inner v w)
    (hσ : ∀ a b, σ (star a * b) = star (σ a) * σ b) (hn : ∀ a, ‖σ a‖ = ‖a‖) :
    (hilb N M).V →L[ℂ] (hilb N M).V :=
  (pre N M).extend (pre N M) (TensorProduct.map U σ) 1 zero_le_one (twist_bound U σ hU hσ hn)

@[simp] theorem twist_tmul (U : M.V →ₗ[ℂ] M.V) (σ : N →ₗ[ℂ] N)
    (hU : ∀ v w, M.inner (U v) (U w) = M.inner v w)
    (hσ : ∀ a b, σ (star a * b) = star (σ a) * σ b) (hn : ∀ a, ‖σ a‖ = ‖a‖) (v : M.V) (n : N) :
    twist U σ hU hσ hn (tmul N M v n) = tmul N M (U v) (σ n) :=
  (pre N M).extend_embed (pre N M) (TensorProduct.map U σ) 1 zero_le_one
    (twist_bound U σ hU hσ hn) (v ⊗ₜ n)

theorem inner_twist (U : M.V →ₗ[ℂ] M.V) (σ : N →ₗ[ℂ] N)
    (hU : ∀ v w, M.inner (U v) (U w) = M.inner v w)
    (hσ : ∀ a b, σ (star a * b) = star (σ a) * σ b) (hn : ∀ a, ‖σ a‖ = ‖a‖)
    (x y : (hilb N M).V) :
    (hilb N M).inner (twist U σ hU hσ hn x) (twist U σ hU hσ hn y) = σ ((hilb N M).inner x y) :=
  (pre N M).inner_extend_twist (TensorProduct.map U σ) 1 zero_le_one (twist_bound U σ hU hσ hn) σ
    (AddMonoidHomClass.continuous_of_bound σ 1 fun a => by rw [hn, one_mul])
    (pair_twist U σ hU hσ) x y

end Bost.KK.External.Scalar
