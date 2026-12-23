module

public import Bost.Analytic.HilbertModuleCompact
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Bost.KK.RealCStar.Basic

@[expose] public section

noncomputable section
open UniformSpace Completion ContinuousLinearMap Filter
open scoped Topology

namespace Bost.KK.Fiber

open Analytic RealCStar Statement

universe w w' v

variable (𝕜 : Type) [RCLike 𝕜] (C : Type v) [NonUnitalNormedRing C] [StarRing C] [CStarRing C]
  [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]

structure PreHilbert where
  X : Type w
  [group : AddCommGroup X]
  [module : Module 𝕜 X]
  pair : X → X →ₗ[𝕜] C
  pair_star (x y : X) : star (pair x y) = pair y x
  pair_nonneg (x : X) : IsPos (pair x x)
  right : C →ₗ[𝕜] X →ₗ[𝕜] X
  right_mul (b d : C) (x : X) : right (b * d) x = right d (right b x)
  pair_right (x y : X) (b : C) : pair x (right b y) = pair x y * b

attribute [instance] PreHilbert.group PreHilbert.module

namespace PreHilbert

variable {𝕜 C} (P : PreHilbert.{w} 𝕜 C)

omit [CStarRing C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem pair_add_left (x y z : P.X) : P.pair (x + y) z = P.pair x z + P.pair y z := by
  rw [← P.pair_star, map_add, star_add, P.pair_star, P.pair_star]

omit [CStarRing C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem pair_sub_left (x y z : P.X) : P.pair (x - y) z = P.pair x z - P.pair y z := by
  rw [← P.pair_star, map_sub, star_sub, P.pair_star, P.pair_star]

omit [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem pair_smul_left (r : 𝕜) (x y : P.X) : P.pair (r • x) y = star r • P.pair x y := by
  rw [← P.pair_star, map_smul, star_smul, P.pair_star]

omit [CStarRing C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem pair_zero_left (y : P.X) : P.pair 0 y = 0 := by
  rw [← P.pair_star, map_zero, star_zero]

omit [CStarRing C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem pair_right_left (x y : P.X) (b : C) : P.pair (P.right b x) y = star b * P.pair x y := by
  rw [← P.pair_star, P.pair_right, star_mul, P.pair_star]

variable [hC : Fact (IsCStar 𝕜 C)]

include hC in
theorem pair_norm_sq_le (x y : P.X) : ‖P.pair x y‖ ^ 2 ≤ ‖P.pair x x‖ * ‖P.pair y y‖ := by
  let a := P.pair x x
  let b := P.pair x y
  let d := P.pair y y
  have htbound (t : ℝ) (ht : 0 < t) (hta : ‖a‖ ≤ t) : ‖b‖ ^ 2 ≤ t * ‖d‖ := by
    let t' : 𝕜 := (t : 𝕜)
    have hstar : star b = P.pair y x := P.pair_star x y
    have h₁ : IsPos (t' • (star b * b) - star b * a * b) := by
      have h := (P.pair_nonneg x).conj_le hC.out b
      have h₂ := (isPos_star_mul_self b).smul_real (𝕜 := 𝕜) (sub_nonneg.mpr hta)
      convert h.add hC.out h₂ using 1
      simp only [t', RCLike.ofReal_sub, sub_smul]
      abel
    have h₂ := P.pair_nonneg (P.right b x - t' • y)
    have h₂' : IsPos (star b * a * b - t' • (star b * b) - t' • (star b * b) +
        (t' * t') • d) := by
      convert h₂ using 1
      simp only [P.pair_sub_left, map_sub, P.pair_smul_left, map_smul, P.pair_right,
        P.pair_right_left, t', RCLike.star_def, RCLike.conj_ofReal, ← hstar,
        smul_sub, mul_sub, mul_smul_comm, smul_smul, mul_assoc, a, d, b]
      abel
    have h₃ : IsPos ((t' * t') • d - t' • (star b * b)) := by
      convert h₁.add hC.out h₂' using 1; abel
    have hnorm := ((isPos_star_mul_self b).smul_real (𝕜 := 𝕜) ht.le).norm_le hC.out h₃
    simp only [norm_smul, t', norm_mul, RCLike.norm_ofReal, abs_of_nonneg ht.le,
      CStarRing.norm_star_mul_self] at hnorm
    have hcancel := (mul_le_mul_iff_right₀ ht).mp (show t * (‖b‖ * ‖b‖) ≤ t * (t * ‖d‖) by
      convert hnorm using 1; ring)
    simpa [pow_two] using hcancel
  change ‖b‖ ^ 2 ≤ ‖a‖ * ‖d‖
  by_contra! h
  let ε := (‖b‖ ^ 2 - ‖a‖ * ‖d‖) / (‖d‖ + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have hb := htbound (‖a‖ + ε) (by positivity) (by linarith)
  have heq : ε * (‖d‖ + 1) = ‖b‖ ^ 2 - ‖a‖ * ‖d‖ :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith only [hb, heq, hε]

include hC in
theorem pair_zero_left_of_self_zero (x y : P.X) (hx : P.pair x x = 0) : P.pair x y = 0 := by
  have h := P.pair_norm_sq_le x y
  rw [hx, norm_zero, zero_mul] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P.pair x y)])

def radical : Submodule 𝕜 P.X where
  carrier := {p | ∀ q, P.pair p q = 0}
  zero_mem' q := P.pair_zero_left q
  add_mem' {p p'} hp hp' q := by rw [P.pair_add_left, hp q, hp' q, add_zero]
  smul_mem' r p hp q := by rw [P.pair_smul_left, hp q, smul_zero]

include hC in
theorem mem_radical (p : P.X) : p ∈ P.radical ↔ P.pair p p = 0 :=
  ⟨fun h => h p, fun h q => P.pair_zero_left_of_self_zero p q h⟩

abbrev Sep := P.X ⧸ P.radical

def sepPairRight (p : P.X) : P.Sep →ₗ[𝕜] C :=
  P.radical.liftQ (P.pair p) (fun q hq => by
    change P.pair p q = 0
    rw [← P.pair_star q p, hq p, star_zero])

def sepPairConj (q : P.Sep) : P.X →ₗ[𝕜] C where
  toFun p := star (P.sepPairRight p q)
  map_add' p p' := Submodule.Quotient.induction_on _ q fun z => by
    change star (P.pair (p + p') z) = star (P.pair p z) + star (P.pair p' z)
    rw [P.pair_add_left, star_add]
  map_smul' r p := Submodule.Quotient.induction_on _ q fun z => by
    change star (P.pair (r • p) z) = r • star (P.pair p z)
    rw [P.pair_smul_left, star_smul, star_star]

def sepPair (p q : P.Sep) : C :=
  star (P.radical.liftQ (P.sepPairConj q) (fun x hx =>
    Submodule.Quotient.induction_on _ q fun y => by
      change star (P.pair x y) = 0
      rw [hx y, star_zero]) p)

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
@[simp] theorem sepPair_mk (p q : P.X) :
    P.sepPair (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) = P.pair p q := star_star _

def sepRight (b : C) : P.Sep →ₗ[𝕜] P.Sep :=
  P.radical.mapQ P.radical (P.right b) (fun p hp q => by
    change P.pair (P.right b p) q = 0
    rw [P.pair_right_left, hp q, mul_zero])

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
@[simp] theorem sepRight_mk (b : C) (p : P.X) :
    P.sepRight b (Submodule.Quotient.mk p) = Submodule.Quotient.mk (P.right b p) := rfl

instance sepNorm : Norm P.Sep := ⟨fun p => Real.sqrt ‖P.sepPair p p‖⟩

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem norm_sep_sq (p : P.Sep) : ‖P.sepPair p p‖ = ‖p‖ ^ 2 := by
  exact (Real.sq_sqrt (norm_nonneg _)).symm

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem norm_mk_sep_sq (x : P.X) : ‖(Submodule.Quotient.mk x : P.Sep)‖ ^ 2 = ‖P.pair x x‖ := by
  rw [← P.norm_sep_sq, P.sepPair_mk]

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem sepPair_add (p q r : P.Sep) : P.sepPair p (q + r) = P.sepPair p q + P.sepPair p r := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change P.sepPair (Submodule.Quotient.mk p) (Submodule.Quotient.mk (q + r)) = _
  simp only [P.sepPair_mk, map_add]

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem sepPair_smul (a : 𝕜) (p q : P.Sep) : P.sepPair p (a • q) = a • P.sepPair p q := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  change P.sepPair (Submodule.Quotient.mk p) (Submodule.Quotient.mk (a • q)) = _
  simp only [P.sepPair_mk, map_smul]

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem sepPair_add_left (p q r : P.Sep) :
    P.sepPair (p + q) r = P.sepPair p r + P.sepPair q r := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change P.sepPair (Submodule.Quotient.mk (p + q)) (Submodule.Quotient.mk r) = _
  simp only [P.sepPair_mk, P.pair_add_left]

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem sepPair_smul_left (a : 𝕜) (p q : P.Sep) :
    P.sepPair (a • p) q = star a • P.sepPair p q := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  change P.sepPair (Submodule.Quotient.mk (a • p)) (Submodule.Quotient.mk q) = _
  simp only [P.sepPair_mk, P.pair_smul_left]

include hC in
theorem sepPair_norm (p q : P.Sep) : ‖P.sepPair p q‖ ≤ ‖p‖ * ‖q‖ := by
  have hp : 0 ≤ ‖p‖ := Real.sqrt_nonneg _
  have hq : 0 ≤ ‖q‖ := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hp hq)
  rw [mul_pow, ← P.norm_sep_sq, ← P.norm_sep_sq]
  induction p using Submodule.Quotient.induction_on with | _ x =>
  induction q using Submodule.Quotient.induction_on with | _ y =>
  simp only [P.sepPair_mk]
  exact P.pair_norm_sq_le x y

include hC in
theorem sepNormedSpaceCore : NormedSpace.Core 𝕜 P.Sep where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_eq_zero_iff p := by
    induction p using Submodule.Quotient.induction_on with | _ x =>
    change Real.sqrt ‖P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk x)‖ = 0 ↔ _
    rw [P.sepPair_mk, Real.sqrt_eq_zero (norm_nonneg _), norm_eq_zero,
      ← P.mem_radical, Submodule.Quotient.mk_eq_zero]
  norm_smul r p := by
    have hp : 0 ≤ ‖p‖ := Real.sqrt_nonneg _
    have hrp : 0 ≤ ‖r • p‖ := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hrp (mul_nonneg (norm_nonneg r) hp)).mp
    rw [mul_pow, ← P.norm_sep_sq, ← P.norm_sep_sq, P.sepPair_smul, P.sepPair_smul_left,
      norm_smul, norm_smul, norm_star]
    ring
  norm_triangle p q := by
    have hp : 0 ≤ ‖p‖ := Real.sqrt_nonneg _
    have hq : 0 ≤ ‖q‖ := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ (add_nonneg hp hq)
    rw [← P.norm_sep_sq, P.sepPair_add, P.sepPair_add_left, P.sepPair_add_left]
    calc
      _ ≤ (‖P.sepPair p p‖ + ‖P.sepPair q p‖) + (‖P.sepPair p q‖ + ‖P.sepPair q q‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (‖p‖ ^ 2 + ‖q‖ * ‖p‖) + (‖p‖ * ‖q‖ + ‖q‖ ^ 2) := by
        rw [P.norm_sep_sq p, P.norm_sep_sq q]
        exact add_le_add (add_le_add_right (P.sepPair_norm q p) _) (add_le_add_left (P.sepPair_norm p q) _)
      _ = _ := by ring

instance sepNormedAddCommGroup : NormedAddCommGroup P.Sep :=
  NormedAddCommGroup.ofCore P.sepNormedSpaceCore

instance sepNormedSpace : NormedSpace 𝕜 P.Sep :=
  NormedSpace.ofCore P.sepNormedSpaceCore

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem sepPair_right (p q : P.Sep) (b : C) :
    P.sepPair p (P.sepRight b q) = P.sepPair p q * b := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  simp only [P.sepRight_mk, P.sepPair_mk, P.pair_right]

omit hC [CStarRing C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem sepPair_right_left (p q : P.Sep) (b : C) :
    P.sepPair (P.sepRight b p) q = star b * P.sepPair p q := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  simp only [P.sepRight_mk, P.sepPair_mk, P.pair_right_left]

def sepPairCLM (p : P.Sep) : P.Sep →L[𝕜] C :=
  ({ toFun := P.sepPair p
     map_add' := P.sepPair_add p
     map_smul' a q := P.sepPair_smul a p q } : P.Sep →ₗ[𝕜] C).mkContinuous ‖p‖ (P.sepPair_norm p)

abbrev V := Completion P.Sep

def inclusion : P.Sep →L[𝕜] P.V := Completion.toComplL

theorem dense_inclusion : DenseRange P.inclusion := Completion.denseRange_coe

theorem isUniformInducing_inclusion : IsUniformInducing P.inclusion :=
  Completion.isUniformInducing_coe P.Sep

def innerOn (p : P.Sep) : P.V →L[𝕜] C := (P.sepPairCLM p).extend P.inclusion

@[simp] theorem innerOn_coe (p q : P.Sep) : P.innerOn p (q : P.V) = P.sepPair p q :=
  ContinuousLinearMap.extend_eq _ P.dense_inclusion P.isUniformInducing_inclusion q

theorem norm_innerOn_le (p : P.Sep) : ‖P.innerOn p‖ ≤ ‖p‖ := by
  have h := (P.sepPairCLM p).opNorm_extend_le (N := 1) P.dense_inclusion
    (fun x => by simp [inclusion, Completion.norm_coe])
  refine (by simpa only [innerOn, NNReal.coe_one, one_mul] using h : ‖P.innerOn p‖ ≤ _).trans ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (P.sepPair_norm p)

def innerOnCLM : P.Sep →SL[starRingEnd 𝕜] (P.V →L[𝕜] C) :=
  ({ toFun := P.innerOn
     map_add' p q := by
       apply ContinuousLinearMap.ext
       refine isClosed_property P.dense_inclusion
         (isClosed_eq (P.innerOn (p + q)).continuous
           ((P.innerOn p + P.innerOn q).continuous)) (fun z => ?_)
       change P.innerOn (p + q) (z : P.V) = P.innerOn p (z : P.V) + P.innerOn q (z : P.V)
       rw [P.innerOn_coe, P.innerOn_coe, P.innerOn_coe, P.sepPair_add_left]
     map_smul' a p := by
       apply ContinuousLinearMap.ext
       refine isClosed_property P.dense_inclusion
         (isClosed_eq (P.innerOn (a • p)).continuous
           ((star a • P.innerOn p).continuous)) (fun z => ?_)
       change P.innerOn (a • p) (z : P.V) = star a • P.innerOn p (z : P.V)
       rw [P.innerOn_coe, P.innerOn_coe, P.sepPair_smul_left] } :
    P.Sep →ₛₗ[starRingEnd 𝕜] (P.V →L[𝕜] C)).mkContinuous 1 fun p =>
    (P.norm_innerOn_le p).trans_eq (one_mul _).symm

private theorem completeContinuousMaps (W D : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [CompleteSpace D] : CompleteSpace (W →L[𝕜] D) :=
  ContinuousLinearMap.instCompleteSpace

local instance : CompleteSpace (P.V →L[𝕜] C) := completeContinuousMaps P.V C

def pairing : P.V →SL[starRingEnd 𝕜] (P.V →L[𝕜] C) := P.innerOnCLM.extend P.inclusion

@[simp] theorem pairing_coe (p q : P.Sep) : P.pairing (p : P.V) (q : P.V) = P.sepPair p q := by
  change P.innerOnCLM.extend P.inclusion (P.inclusion p) _ = _
  rw [ContinuousLinearMap.extend_eq _ P.dense_inclusion P.isUniformInducing_inclusion]
  exact P.innerOn_coe p q

theorem continuous_pairing : Continuous fun z : P.V × P.V => P.pairing z.1 z.2 :=
  (P.pairing.continuous.comp continuous_fst).clm_apply continuous_snd

theorem pairing_norm_self (p : P.V) : ‖P.pairing p p‖ = ‖p‖ ^ 2 := by
  refine isClosed_property P.dense_inclusion
    (isClosed_eq ((P.pairing.continuous.clm_apply continuous_id).norm)
      (continuous_norm.pow 2)) (fun x => ?_) p
  change ‖P.pairing (x : P.V) (x : P.V)‖ = ‖(x : P.V)‖ ^ 2
  rw [P.pairing_coe, Completion.norm_coe]
  exact P.norm_sep_sq x

theorem pairing_nonneg (p : P.V) : IsPos (P.pairing p p) := by
  have hc : IsClosed {p : P.V | IsPos (P.pairing p p)} :=
    (isClosed_isPos (𝕜 := 𝕜) (B := C) hC.out).preimage
      (P.pairing.continuous.clm_apply continuous_id)
  refine isClosed_property P.dense_inclusion hc (fun x => ?_) p
  change IsPos (P.pairing (x : P.V) (x : P.V))
  rw [P.pairing_coe]
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [P.sepPair_mk]
  exact P.pair_nonneg x

theorem pairing_star (p q : P.V) : star (P.pairing p q) = P.pairing q p := by
  have hd : DenseRange (Prod.map P.inclusion P.inclusion) :=
    P.dense_inclusion.prodMap P.dense_inclusion
  have hc : IsClosed {z : P.V × P.V | star (P.pairing z.1 z.2) = P.pairing z.2 z.1} :=
    isClosed_eq (continuous_star.comp P.continuous_pairing)
      (P.continuous_pairing.comp continuous_swap)
  refine isClosed_property hd hc (fun z => ?_) (p, q)
  change star (P.pairing (z.1 : P.V) (z.2 : P.V)) = P.pairing (z.2 : P.V) (z.1 : P.V)
  rw [P.pairing_coe, P.pairing_coe]
  obtain ⟨x, y⟩ := z
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  simp only [P.sepPair_mk, P.pair_star]

theorem pairing_norm_le (p q : P.V) : ‖P.pairing p q‖ ≤ ‖p‖ * ‖q‖ := by
  have hb := P.innerOnCLM.opNorm_extend_le (N := 1) P.dense_inclusion
    (fun x => by simp [inclusion, Completion.norm_coe])
  have hc : ‖P.pairing‖ ≤ 1 :=
    (by simpa only [pairing, NNReal.coe_one, one_mul] using hb : _ ≤ _).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        rw [one_mul]
        exact P.norm_innerOn_le p)
  have hp := P.pairing.le_of_opNorm_le hc p
  rw [one_mul] at hp
  exact ((P.pairing p).le_opNorm q).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg q))

theorem norm_sepRight (b : C) (p : P.Sep) : ‖P.sepRight b p‖ ≤ ‖b‖ * ‖p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = ‖star b * P.sepPair p p * b‖ := by
      rw [← P.norm_sep_sq, P.sepPair_right, P.sepPair_right_left]
    _ ≤ ‖b‖ * ‖p‖ ^ 2 * ‖b‖ := by
      calc
        _ ≤ ‖star b * P.sepPair p p‖ * ‖b‖ := norm_mul_le _ _
        _ ≤ ‖star b‖ * ‖P.sepPair p p‖ * ‖b‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = _ := by rw [norm_star, P.norm_sep_sq]
    _ = (‖b‖ * ‖p‖) ^ 2 := by ring

def rightOn (b : C) : P.V →L[𝕜] P.V :=
  (P.inclusion.comp ((P.sepRight b).mkContinuous ‖b‖ (P.norm_sepRight b))).extend P.inclusion

@[simp] theorem rightOn_coe (b : C) (p : P.Sep) : P.rightOn b (p : P.V) = (P.sepRight b p : P.V) :=
  ContinuousLinearMap.extend_eq _ P.dense_inclusion P.isUniformInducing_inclusion p

theorem norm_rightOn_le (b : C) : ‖P.rightOn b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  refine isClosed_property P.dense_inclusion
    (isClosed_le (P.rightOn b).continuous.norm (continuous_const.mul continuous_norm)) (fun p => ?_)
  change ‖P.rightOn b (p : P.V)‖ ≤ ‖b‖ * ‖(p : P.V)‖
  rw [P.rightOn_coe, Completion.norm_coe, Completion.norm_coe]
  exact P.norm_sepRight b p

theorem clm_ext_coe {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {F G : P.V →L[𝕜] W}
    (h : ∀ p : P.Sep, F (p : P.V) = G (p : P.V)) : F = G :=
  ContinuousLinearMap.ext (isClosed_property P.dense_inclusion (isClosed_eq F.continuous G.continuous) h)

def rightCLM : C →L[𝕜] (P.V →L[𝕜] P.V) :=
  ({ toFun := P.rightOn
     map_add' b d := by
       refine P.clm_ext_coe fun p => ?_
       change P.rightOn (b + d) (p : P.V) = P.rightOn b (p : P.V) + P.rightOn d (p : P.V)
       simp only [P.rightOn_coe, ← Completion.coe_add]
       congr 1
       induction p using Submodule.Quotient.induction_on with | _ p =>
       simp only [P.sepRight_mk, map_add, LinearMap.add_apply]
       rfl
     map_smul' r b := by
       refine P.clm_ext_coe fun p => ?_
       change P.rightOn (r • b) (p : P.V) = r • P.rightOn b (p : P.V)
       simp only [P.rightOn_coe, ← Completion.coe_smul]
       congr 1
       induction p using Submodule.Quotient.induction_on with | _ p =>
       simp only [P.sepRight_mk, map_smul, LinearMap.smul_apply]
       rfl } : C →ₗ[𝕜] (P.V →L[𝕜] P.V)).mkContinuous 1 fun b =>
    (P.norm_rightOn_le b).trans_eq (one_mul _).symm

theorem rightOn_mul (b d : C) (p : P.V) : P.rightOn (b * d) p = P.rightOn d (P.rightOn b p) := by
  refine isClosed_property P.dense_inclusion
    (isClosed_eq (P.rightOn (b * d)).continuous
      ((P.rightOn d).continuous.comp (P.rightOn b).continuous)) (fun p => ?_) p
  change P.rightOn (b * d) (p : P.V) = P.rightOn d (P.rightOn b (p : P.V))
  simp only [P.rightOn_coe]
  congr 1
  induction p using Submodule.Quotient.induction_on with | _ p =>
  simp only [P.sepRight_mk, P.right_mul]

theorem pairing_right (p q : P.V) (b : C) :
    P.pairing p (P.rightOn b q) = P.pairing p q * b := by
  have hd : DenseRange (Prod.map P.inclusion P.inclusion) :=
    P.dense_inclusion.prodMap P.dense_inclusion
  have hc : IsClosed {z : P.V × P.V | P.pairing z.1 (P.rightOn b z.2) = P.pairing z.1 z.2 * b} :=
    isClosed_eq (P.continuous_pairing.comp (continuous_fst.prodMk
      ((P.rightOn b).continuous.comp continuous_snd))) (P.continuous_pairing.mul continuous_const)
  refine isClosed_property hd hc (fun z => ?_) (p, q)
  change P.pairing (z.1 : P.V) (P.rightOn b (z.2 : P.V)) = P.pairing (z.1 : P.V) (z.2 : P.V) * b
  rw [P.rightOn_coe, P.pairing_coe, P.pairing_coe, P.sepPair_right]

def toModule : HilbertModule 𝕜 C where
  V := P.V
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := P.rightCLM
  right_mul := P.rightOn_mul
  right_bound b p := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (P.norm_rightOn_le b) (norm_nonneg p))
  inner p q := P.pairing p q
  inner_add p := map_add (P.pairing p)
  inner_smul r p := map_smul (P.pairing p) r
  inner_right := P.pairing_right
  inner_star := P.pairing_star
  inner_positive := P.pairing_nonneg
  inner_norm := P.pairing_norm_self
  inner_bound := P.pairing_norm_le

def embed : P.X →ₗ[𝕜] P.toModule.V := P.inclusion.toLinearMap.comp P.radical.mkQ

@[simp] theorem inner_embed (x y : P.X) : P.toModule.inner (P.embed x) (P.embed y) = P.pair x y := by
  change P.pairing ((Submodule.Quotient.mk x : P.Sep) : P.V) ((Submodule.Quotient.mk y : P.Sep) : P.V) = _
  rw [P.pairing_coe, P.sepPair_mk]

@[simp] theorem right_embed (b : C) (x : P.X) : P.toModule.right b (P.embed x) = P.embed (P.right b x) := by
  change P.rightOn b ((Submodule.Quotient.mk x : P.Sep) : P.V) = _
  rw [P.rightOn_coe]
  rfl

theorem norm_embed_sq (x : P.X) : ‖P.embed x‖ ^ 2 = ‖P.pair x x‖ := by
  change ‖((Submodule.Quotient.mk x : P.Sep) : P.V)‖ ^ 2 = _
  rw [Completion.norm_coe, P.norm_mk_sep_sq]

theorem denseRange_embed : DenseRange P.embed := by
  change DenseRange ((fun s : P.Sep => (s : P.V)) ∘ P.radical.mkQ)
  exact Completion.denseRange_coe.comp (Submodule.mkQ_surjective _).denseRange
    (Completion.continuous_coe _)

theorem ext_embed {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {F G : P.toModule.V →L[𝕜] W} (h : ∀ x, F (P.embed x) = G (P.embed x)) : F = G :=
  ContinuousLinearMap.ext (isClosed_property P.denseRange_embed (isClosed_eq F.continuous G.continuous) h)

theorem continuous_inner :
    Continuous fun z : P.toModule.V × P.toModule.V => P.toModule.inner z.1 z.2 :=
  P.continuous_pairing

variable (Q : PreHilbert.{w'} 𝕜 C)

include hC in
theorem mapsTo_radical (T : P.X →ₗ[𝕜] Q.X) (K : ℝ)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.radical ≤ Q.radical.comap T := by
  intro x hx
  rw [Submodule.mem_comap, Q.mem_radical]
  have h := hT x
  rw [(P.mem_radical x).mp hx, norm_zero, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

def sepMap (T : P.X →ₗ[𝕜] Q.X) (K : ℝ)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.Sep →ₗ[𝕜] Q.Sep :=
  P.radical.mapQ Q.radical T (P.mapsTo_radical Q T K hT)

theorem norm_sepMap (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (p : P.Sep) :
    ‖P.sepMap Q T K hT p‖ ≤ K * ‖p‖ := by
  induction p using Submodule.Quotient.induction_on with | _ x =>
  apply le_of_sq_le_sq _ (by positivity)
  change ‖(Submodule.Quotient.mk (T x) : Q.Sep)‖ ^ 2 ≤ _
  rw [Q.norm_mk_sep_sq, mul_pow, P.norm_mk_sep_sq]
  exact hT x

def extendAux (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.V →L[𝕜] Q.V :=
  (Q.inclusion.comp ((P.sepMap Q T K hT).mkContinuous K (P.norm_sepMap Q T K hK hT))).extend
    P.inclusion

theorem extendAux_coe (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (p : P.Sep) :
    P.extendAux Q T K hK hT (p : P.V) = (P.sepMap Q T K hT p : Q.V) :=
  ContinuousLinearMap.extend_eq _ P.dense_inclusion P.isUniformInducing_inclusion p

def extend (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.toModule.V →L[𝕜] Q.toModule.V :=
  P.extendAux Q T K hK hT

@[simp] theorem extend_embed (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (x : P.X) :
    P.extend Q T K hK hT (P.embed x) = Q.embed (T x) :=
  P.extendAux_coe Q T K hK hT (Submodule.Quotient.mk x)

theorem norm_extend_le (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : ‖P.extend Q T K hK hT‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK ?_
  refine isClosed_property P.denseRange_embed
    (isClosed_le (P.extend Q T K hK hT).continuous.norm (continuous_const.mul continuous_norm))
    (fun x => ?_)
  rw [P.extend_embed]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Q.norm_embed_sq, mul_pow, P.norm_embed_sq]
  exact hT x

theorem inner_extend_adjoint (T : P.X →ₗ[𝕜] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖)
    (T' : Q.X →ₗ[𝕜] P.X) (K' : ℝ) (hK' : 0 ≤ K')
    (hT' : ∀ x, ‖P.pair (T' x) (T' x)‖ ≤ K' ^ 2 * ‖Q.pair x x‖)
    (hadj : ∀ x y, Q.pair (T x) y = P.pair x (T' y))
    (v : P.toModule.V) (w : Q.toModule.V) :
    Q.toModule.inner (P.extend Q T K hK hT v) w = P.toModule.inner v (Q.extend P T' K' hK' hT' w) := by
  have hd : DenseRange (Prod.map P.embed Q.embed) := P.denseRange_embed.prodMap Q.denseRange_embed
  have hc : IsClosed {z : P.toModule.V × Q.toModule.V |
      Q.toModule.inner (P.extend Q T K hK hT z.1) z.2 =
        P.toModule.inner z.1 (Q.extend P T' K' hK' hT' z.2)} :=
    isClosed_eq (Q.continuous_inner.comp (((P.extend Q T K hK hT).continuous.comp continuous_fst).prodMk
      continuous_snd)) (P.continuous_inner.comp (continuous_fst.prodMk
        ((Q.extend P T' K' hK' hT').continuous.comp continuous_snd)))
  refine isClosed_property hd hc (fun z => ?_) (v, w)
  change Q.toModule.inner (P.extend Q T K hK hT (P.embed z.1)) (Q.embed z.2) =
    P.toModule.inner (P.embed z.1) (Q.extend P T' K' hK' hT' (Q.embed z.2))
  rw [P.extend_embed, Q.extend_embed, Q.inner_embed, P.inner_embed, hadj]

end PreHilbert

end Bost.KK.Fiber
