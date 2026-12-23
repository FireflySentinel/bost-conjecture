module

public import Bost.Analytic.InternalTensorHilbert
public import Bost.Analytic.HilbertModuleComplete
public import Bost.KK.External.TensorContinuity

@[expose] public section

noncomputable section
open UniformSpace Completion ContinuousLinearMap Filter
open scoped Topology

namespace Bost.KK.External

open Analytic

universe w v w'

structure PreHilbert (C : Type v) [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] where
  X : Type w
  [group : AddCommGroup X]
  [module : Module ℂ X]
  pair : X → X →ₗ[ℂ] C
  pair_star (x y : X) : star (pair x y) = pair y x
  pair_nonneg (x : X) : 0 ≤ pair x x
  right : C →ₗ[ℂ] X →ₗ[ℂ] X
  pair_right (x y : X) (b : C) : pair x (right b y) = pair x y * b

attribute [instance] PreHilbert.group PreHilbert.module

namespace PreHilbert

variable {C : Type v} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  (P : PreHilbert.{w} C)

theorem pair_add_left (x y z : P.X) : P.pair (x + y) z = P.pair x z + P.pair y z := by
  rw [← P.pair_star, map_add, star_add, P.pair_star, P.pair_star]

theorem pair_sub_left (x y z : P.X) : P.pair (x - y) z = P.pair x z - P.pair y z := by
  rw [← P.pair_star, map_sub, star_sub, P.pair_star, P.pair_star]

theorem pair_smul_left (r : ℂ) (x y : P.X) : P.pair (r • x) y = star r • P.pair x y := by
  rw [← P.pair_star, map_smul, star_smul, P.pair_star]

theorem pair_zero_left (y : P.X) : P.pair 0 y = 0 := by
  rw [← P.pair_star, map_zero, star_zero]

theorem pair_right_left (x y : P.X) (b : C) : P.pair (P.right b x) y = star b * P.pair x y := by
  rw [← P.pair_star, P.pair_right, star_mul, P.pair_star]

theorem pair_zero_left_of_self_zero (p q : P.X) (hzero : P.pair p p = 0) : P.pair p q = 0 := by
  let a := P.pair p q
  let b := star a * a
  let d := P.pair q q
  have hb : 0 ≤ b := star_mul_self_nonneg a
  have hstar : P.pair q p = star a := (P.pair_star p q).symm
  have hbound (t : ℝ) (ht : 0 < t) : b ≤ t • d := by
    let u := P.right a p
    have h := P.pair_nonneg (u - (t : ℂ) • q)
    simp only [P.pair_sub_left, map_sub, P.pair_smul_left, map_smul, Complex.star_def,
      Complex.conj_ofReal, u, P.pair_right, P.pair_right_left, hzero, hstar, zero_mul] at h
    have hsmul (z : C) : (t : ℂ) • z = t • z :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) t z).symm
    have hs : t • b + t • b ≤ t • (t • d) := by
      rw [← sub_nonneg]
      simp only [← hsmul]
      convert h using 1
      simp only [a, b, d, mul_sub, mul_zero, mul_smul_comm, smul_sub]
      abel
    exact (smul_le_smul_iff_of_pos_left ht).mp
      ((le_add_of_nonneg_right (smul_nonneg ht.le hb)).trans hs)
  by_contra ha
  have hbpos : 0 < ‖b‖ := by
    change 0 < ‖star a * a‖
    rw [CStarRing.norm_star_mul_self]
    exact mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr ha)
  let t := ‖b‖ / (‖d‖ + 1)
  have ht : 0 < t := div_pos hbpos (by positivity)
  have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg (hbound t ht) hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hle
  have hlt : t * ‖d‖ < ‖b‖ := calc
    _ < t * (‖d‖ + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) ht
    _ = _ := div_mul_cancel₀ _ (by positivity)
  exact (not_lt_of_ge hle) hlt

def radical : Submodule ℂ P.X where
  carrier := {p | ∀ q, P.pair p q = 0}
  zero_mem' q := P.pair_zero_left q
  add_mem' {p p'} hp hp' q := by rw [P.pair_add_left, hp q, hp' q, add_zero]
  smul_mem' r p hp q := by rw [P.pair_smul_left, hp q, smul_zero]

theorem mem_radical (p : P.X) : p ∈ P.radical ↔ P.pair p p = 0 :=
  ⟨fun h => h p, fun h q => P.pair_zero_left_of_self_zero p q h⟩

abbrev Sep := P.X ⧸ P.radical

def sepPairRight (p : P.X) : P.Sep →ₗ[ℂ] C :=
  P.radical.liftQ (P.pair p) (fun q hq => by
    change P.pair p q = 0
    rw [← P.pair_star q p, hq p, star_zero])

def sepPairConj (q : P.Sep) : P.X →ₗ[ℂ] C where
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

@[simp] theorem sepPair_mk (p q : P.X) :
    P.sepPair (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) = P.pair p q := star_star _

def sepRight (b : C) : P.Sep →ₗ[ℂ] P.Sep :=
  P.radical.mapQ P.radical (P.right b) (fun p hp q => by
    change P.pair (P.right b p) q = 0
    rw [P.pair_right_left, hp q, mul_zero])

@[simp] theorem sepRight_mk (b : C) (p : P.X) :
    P.sepRight b (Submodule.Quotient.mk p) = Submodule.Quotient.mk (P.right b p) := rfl

instance sepSMulOpposite : SMul Cᵐᵒᵖ P.Sep := ⟨fun b => P.sepRight b.unop⟩

instance sepInner : Inner Cᵐᵒᵖ P.Sep := ⟨fun p q => MulOpposite.op (P.sepPair p q)⟩

instance sepNorm : Norm P.Sep := CStarModule.norm Cᵐᵒᵖ

instance sepCStarModule : CStarModule Cᵐᵒᵖ P.Sep where
  toInner := P.sepInner
  inner_add_right := fun {p q r} => Submodule.Quotient.induction_on _ p fun x =>
    Submodule.Quotient.induction_on _ q fun y => Submodule.Quotient.induction_on _ r fun z => by
      apply congrArg MulOpposite.op
      change P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk (y + z)) =
        P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) +
          P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk z)
      simp only [P.sepPair_mk, map_add]
  inner_self_nonneg := fun {p} => Submodule.Quotient.induction_on _ p fun x => by
    change 0 ≤ P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk x)
    rw [P.sepPair_mk]
    exact P.pair_nonneg x
  inner_self := fun {p} => Submodule.Quotient.induction_on _ p fun x => by
    change MulOpposite.op (P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk x)) = 0 ↔ _
    rw [P.sepPair_mk, ← MulOpposite.op_zero, MulOpposite.op_inj, ← P.mem_radical,
      Submodule.Quotient.mk_eq_zero]
  inner_op_smul_right := fun {b p q} => Submodule.Quotient.induction_on _ p fun x =>
    Submodule.Quotient.induction_on _ q fun y => by
      apply congrArg MulOpposite.op
      change P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk (P.right b.unop y)) =
        P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) * b.unop
      simp only [P.sepPair_mk, P.pair_right]
  inner_smul_right_complex := fun {r p q} => Submodule.Quotient.induction_on _ p fun x =>
    Submodule.Quotient.induction_on _ q fun y => by
      apply congrArg MulOpposite.op
      change P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk (r • y)) =
        r • P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
      simp only [P.sepPair_mk, map_smul]
  star_inner p q := Submodule.Quotient.induction_on _ p fun x =>
    Submodule.Quotient.induction_on _ q fun y => by
      apply congrArg MulOpposite.op
      change star (P.sepPair (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) =
        P.sepPair (Submodule.Quotient.mk y) (Submodule.Quotient.mk x)
      simp only [P.sepPair_mk, P.pair_star]
  norm_eq_sqrt_norm_inner_self _ := rfl

instance sepNormedAddCommGroup : NormedAddCommGroup P.Sep :=
  NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore Cᵐᵒᵖ)

instance sepNormedSpace : NormedSpace ℂ P.Sep :=
  NormedSpace.ofCore (CStarModule.normedSpaceCore Cᵐᵒᵖ)

theorem norm_sep_sq (p : P.Sep) : ‖P.sepPair p p‖ = ‖p‖ ^ 2 :=
  (CStarModule.norm_sq_eq (A := Cᵐᵒᵖ) (x := p)).symm

theorem norm_mk_sep_sq (x : P.X) : ‖(Submodule.Quotient.mk x : P.Sep)‖ ^ 2 = ‖P.pair x x‖ := by
  rw [← P.norm_sep_sq, P.sepPair_mk]

theorem sepPair_add (p q r : P.Sep) : P.sepPair p (q + r) = P.sepPair p q + P.sepPair p r := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change P.sepPair (Submodule.Quotient.mk p) (Submodule.Quotient.mk (q + r)) = _
  simp only [P.sepPair_mk, map_add]

theorem sepPair_smul (a : ℂ) (p q : P.Sep) : P.sepPair p (a • q) = a • P.sepPair p q := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  change P.sepPair (Submodule.Quotient.mk p) (Submodule.Quotient.mk (a • q)) = _
  simp only [P.sepPair_mk, map_smul]

theorem sepPair_add_left (p q r : P.Sep) :
    P.sepPair (p + q) r = P.sepPair p r + P.sepPair q r := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change P.sepPair (Submodule.Quotient.mk (p + q)) (Submodule.Quotient.mk r) = _
  simp only [P.sepPair_mk, P.pair_add_left]

theorem sepPair_smul_left (a : ℂ) (p q : P.Sep) :
    P.sepPair (a • p) q = star a • P.sepPair p q := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  change P.sepPair (Submodule.Quotient.mk (a • p)) (Submodule.Quotient.mk q) = _
  simp only [P.sepPair_mk, P.pair_smul_left]

theorem sepPair_norm (p q : P.Sep) : ‖P.sepPair p q‖ ≤ ‖p‖ * ‖q‖ :=
  CStarModule.norm_inner_le (A := Cᵐᵒᵖ) P.Sep

theorem sepPair_right (p q : P.Sep) (b : C) :
    P.sepPair p (P.sepRight b q) = P.sepPair p q * b := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  simp only [P.sepRight_mk, P.sepPair_mk, P.pair_right]

theorem sepPair_right_left (p q : P.Sep) (b : C) :
    P.sepPair (P.sepRight b p) q = star b * P.sepPair p q := by
  induction p using Submodule.Quotient.induction_on with | _ p =>
  induction q using Submodule.Quotient.induction_on with | _ q =>
  simp only [P.sepRight_mk, P.sepPair_mk, P.pair_right_left]

def sepPairCLM (p : P.Sep) : P.Sep →L[ℂ] C :=
  ({ toFun := P.sepPair p
     map_add' := P.sepPair_add p
     map_smul' a q := P.sepPair_smul a p q } : P.Sep →ₗ[ℂ] C).mkContinuous ‖p‖ (P.sepPair_norm p)

abbrev V := Completion P.Sep

def inclusion : P.Sep →L[ℂ] P.V := Completion.toComplL

theorem dense_inclusion : DenseRange P.inclusion := Completion.denseRange_coe

theorem isUniformInducing_inclusion : IsUniformInducing P.inclusion :=
  Completion.isUniformInducing_coe P.Sep

def innerOn (p : P.Sep) : P.V →L[ℂ] C := (P.sepPairCLM p).extend P.inclusion

@[simp] theorem innerOn_coe (p q : P.Sep) : P.innerOn p (q : P.V) = P.sepPair p q :=
  ContinuousLinearMap.extend_eq _ P.dense_inclusion P.isUniformInducing_inclusion q

theorem norm_innerOn_le (p : P.Sep) : ‖P.innerOn p‖ ≤ ‖p‖ := by
  have h := (P.sepPairCLM p).opNorm_extend_le (N := 1) P.dense_inclusion
    (fun x => by simp [inclusion, Completion.norm_coe])
  refine (by simpa only [innerOn, NNReal.coe_one, one_mul] using h : ‖P.innerOn p‖ ≤ _).trans ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (P.sepPair_norm p)

def innerOnCLM : P.Sep →SL[starRingEnd ℂ] (P.V →L[ℂ] C) :=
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
    P.Sep →ₛₗ[starRingEnd ℂ] (P.V →L[ℂ] C)).mkContinuous 1 fun p =>
    (P.norm_innerOn_le p).trans_eq (one_mul _).symm

private theorem completeContinuousMaps (W D : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D] : CompleteSpace (W →L[ℂ] D) :=
  ContinuousLinearMap.instCompleteSpace

local instance : CompleteSpace (P.V →L[ℂ] C) := completeContinuousMaps P.V C

def pairing : P.V →SL[starRingEnd ℂ] (P.V →L[ℂ] C) := P.innerOnCLM.extend P.inclusion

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

theorem pairing_nonneg (p : P.V) : 0 ≤ P.pairing p p := by
  refine isClosed_property P.dense_inclusion
    (isClosed_le continuous_const (P.pairing.continuous.clm_apply continuous_id)) (fun x => ?_) p
  change 0 ≤ P.pairing (x : P.V) (x : P.V)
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

def rightOn (b : C) : P.V →L[ℂ] P.V :=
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

theorem clm_ext_coe {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {F G : P.V →L[ℂ] W}
    (h : ∀ p : P.Sep, F (p : P.V) = G (p : P.V)) : F = G :=
  ContinuousLinearMap.ext (isClosed_property P.dense_inclusion (isClosed_eq F.continuous G.continuous) h)

def rightCLM : C →L[ℂ] (P.V →L[ℂ] P.V) :=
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
       rfl } : C →ₗ[ℂ] (P.V →L[ℂ] P.V)).mkContinuous 1 fun b =>
    (P.norm_rightOn_le b).trans_eq (one_mul _).symm

theorem rightOn_mul (b d : C) (p : P.V) : P.rightOn (b * d) p = P.rightOn d (P.rightOn b p) := by
  refine isClosed_property P.dense_inclusion
    (isClosed_eq (P.rightOn (b * d)).continuous
      ((P.rightOn d).continuous.comp (P.rightOn b).continuous)) (fun p => ?_) p
  change P.rightOn (b * d) (p : P.V) = P.rightOn d (P.rightOn b (p : P.V))
  simp only [P.rightOn_coe]
  congr 1
  induction p using Submodule.Quotient.induction_on with | _ p =>
  simp only [P.sepRight_mk]
  apply (Submodule.Quotient.eq _).mpr
  intro q
  rw [P.pair_sub_left,P.pair_right_left,P.pair_right_left,P.pair_right_left,star_mul,mul_assoc,sub_self]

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

def toModule : HilbertModule ℂ C where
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
  inner_positive p := by
    let _ : NonUnitalContinuousFunctionalCalculus ℝ C IsSelfAdjoint :=
      IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
    let _ : NonnegSpectrumClass ℝ C := CStarAlgebra.instNonnegSpectrumClass'
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (P.pairing_nonneg p)
  inner_norm := P.pairing_norm_self
  inner_bound := P.pairing_norm_le

def embed : P.X →ₗ[ℂ] P.toModule.V := P.inclusion.toLinearMap.comp P.radical.mkQ

theorem embed_apply (x : P.X) : P.embed x = ((Submodule.Quotient.mk x : P.Sep) : P.V) := rfl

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

theorem clm_ext {W : Type*} [TopologicalSpace W] [T2Space W] {F G : P.toModule.V → W}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ x, F (P.embed x) = G (P.embed x)) : F = G :=
  funext (isClosed_property P.denseRange_embed (isClosed_eq hF hG) h)

theorem ext_embed {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {F G : P.toModule.V →L[ℂ] W} (h : ∀ x, F (P.embed x) = G (P.embed x)) : F = G :=
  ContinuousLinearMap.ext (congrFun (P.clm_ext F.continuous G.continuous h))

theorem continuous_inner :
    Continuous fun z : P.toModule.V × P.toModule.V => P.toModule.inner z.1 z.2 :=
  P.continuous_pairing

variable (Q : PreHilbert.{w'} C)

theorem mapsTo_radical (T : P.X →ₗ[ℂ] Q.X) (K : ℝ)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.radical ≤ Q.radical.comap T := by
  intro x hx
  rw [Submodule.mem_comap, Q.mem_radical]
  have h := hT x
  rw [(P.mem_radical x).mp hx, norm_zero, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

def sepMap (T : P.X →ₗ[ℂ] Q.X) (K : ℝ)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.Sep →ₗ[ℂ] Q.Sep :=
  P.radical.mapQ Q.radical T (P.mapsTo_radical Q T K hT)

theorem norm_sepMap (T : P.X →ₗ[ℂ] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (p : P.Sep) :
    ‖P.sepMap Q T K hT p‖ ≤ K * ‖p‖ := by
  induction p using Submodule.Quotient.induction_on with | _ x =>
  apply le_of_sq_le_sq _ (by positivity)
  change ‖(Submodule.Quotient.mk (T x) : Q.Sep)‖ ^ 2 ≤ _
  rw [Q.norm_mk_sep_sq, mul_pow, P.norm_mk_sep_sq]
  exact hT x

def extendAux (T : P.X →ₗ[ℂ] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.V →L[ℂ] Q.V :=
  (Q.inclusion.comp ((P.sepMap Q T K hT).mkContinuous K (P.norm_sepMap Q T K hK hT))).extend
    P.inclusion

theorem extendAux_coe (T : P.X →ₗ[ℂ] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (p : P.Sep) :
    P.extendAux Q T K hK hT (p : P.V) = (P.sepMap Q T K hT p : Q.V) :=
  ContinuousLinearMap.extend_eq _ P.dense_inclusion P.isUniformInducing_inclusion p

def extend (T : P.X →ₗ[ℂ] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : P.toModule.V →L[ℂ] Q.toModule.V :=
  P.extendAux Q T K hK hT

@[simp] theorem extend_embed (T : P.X →ₗ[ℂ] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (x : P.X) :
    P.extend Q T K hK hT (P.embed x) = Q.embed (T x) :=
  P.extendAux_coe Q T K hK hT (Submodule.Quotient.mk x)

theorem norm_extend_le (T : P.X →ₗ[ℂ] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) : ‖P.extend Q T K hK hT‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK ?_
  refine isClosed_property P.denseRange_embed
    (isClosed_le (P.extend Q T K hK hT).continuous.norm (continuous_const.mul continuous_norm))
    (fun x => ?_)
  rw [P.extend_embed]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Q.norm_embed_sq, mul_pow, P.norm_embed_sq]
  exact hT x

theorem inner_extend_adjoint (T : P.X →ₗ[ℂ] Q.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖Q.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖)
    (T' : Q.X →ₗ[ℂ] P.X) (K' : ℝ) (hK' : 0 ≤ K')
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

theorem inner_extend_twist (T : P.X →ₗ[ℂ] P.X) (K : ℝ) (hK : 0 ≤ K)
    (hT : ∀ x, ‖P.pair (T x) (T x)‖ ≤ K ^ 2 * ‖P.pair x x‖) (κ : C → C) (hκ : Continuous κ)
    (htw : ∀ x y, P.pair (T x) (T y) = κ (P.pair x y)) (v w : P.toModule.V) :
    P.toModule.inner (P.extend P T K hK hT v) (P.extend P T K hK hT w) = κ (P.toModule.inner v w) := by
  have hd : DenseRange (Prod.map P.embed P.embed) := P.denseRange_embed.prodMap P.denseRange_embed
  have hc : IsClosed {z : P.toModule.V × P.toModule.V |
      P.toModule.inner (P.extend P T K hK hT z.1) (P.extend P T K hK hT z.2) =
        κ (P.toModule.inner z.1 z.2)} :=
    isClosed_eq (P.continuous_inner.comp (((P.extend P T K hK hT).continuous.comp continuous_fst).prodMk
      ((P.extend P T K hK hT).continuous.comp continuous_snd))) (hκ.comp P.continuous_inner)
  refine isClosed_property hd hc (fun z => ?_) (v, w)
  change P.toModule.inner (P.extend P T K hK hT (P.embed z.1)) (P.extend P T K hK hT (P.embed z.2)) =
    κ (P.toModule.inner (P.embed z.1) (P.embed z.2))
  rw [P.extend_embed, P.extend_embed, P.inner_embed, P.inner_embed, htw]

section Algebra

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

theorem norm_pair_map_le (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y)) (T : 𝒜) (x : P.X) :
    ‖P.pair (Φ T x) (Φ T x)‖ ≤ ‖T‖ ^ 2 * ‖P.pair x x‖ := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  let _ : ContinuousFunctionalCalculus ℝ 𝒜 IsSelfAdjoint := IsSelfAdjoint.instContinuousFunctionalCalculus
  let _ : NonnegSpectrumClass ℝ 𝒜 := CStarAlgebra.instNonnegSpectrumClass
  let d := ‖T‖ ^ 2
  let D := algebraMap ℝ 𝒜 d - star T * T
  have hD : 0 ≤ D := sub_nonneg.mpr ((CStarAlgebra.norm_le_iff_le_algebraMap (star T * T)
    (sq_nonneg ‖T‖) (star_mul_self_nonneg T)).mp (by rw [CStarRing.norm_star_mul_self, pow_two]))
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD
  have hsq (S : 𝒜) (y : P.X) : P.pair y (Φ (star S * S) y) = P.pair (Φ S y) (Φ S y) := by
    rw [hΦ S y (Φ S y), map_mul, Module.End.mul_apply]
  have hp : 0 ≤ P.pair x (Φ D x) := by
    rw [hR, hsq]
    exact P.pair_nonneg _
  have hscalar : Φ (algebraMap ℝ 𝒜 d) x = (d : ℂ) • x := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ 𝒜, AlgHom.commutes, Module.algebraMap_end_apply]
    rfl
  have hsmul (z : C) : (d : ℂ) • z = d • z := (RCLike.real_smul_eq_coe_smul (K := ℂ) d z).symm
  have hdiff : Φ D x = (d : ℂ) • x - Φ (star T * T) x := by
    change Φ (algebraMap ℝ 𝒜 d - star T * T) x = _
    rw [map_sub, LinearMap.sub_apply, hscalar]
  rw [hdiff, map_sub, map_smul, hsq, hsmul] at hp
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_nonneg.mp hp) (P.pair_nonneg _)).trans_eq
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])

def mapCLM (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y)) (T : 𝒜) :
    P.toModule.V →L[ℂ] P.toModule.V :=
  P.extend P (Φ T) ‖T‖ (norm_nonneg T) (P.norm_pair_map_le Φ hΦ T)

@[simp] theorem mapCLM_embed (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y)) (T : 𝒜) (x : P.X) :
    P.mapCLM Φ hΦ T (P.embed x) = P.embed (Φ T x) :=
  P.extend_embed P _ _ _ _ x

theorem norm_mapCLM_le (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y)) (T : 𝒜) :
    ‖P.mapCLM Φ hΦ T‖ ≤ ‖T‖ :=
  P.norm_extend_le P _ _ _ _

theorem isAdjoint_mapCLM (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y)) (T : 𝒜) :
    P.toModule.IsAdjoint (P.mapCLM Φ hΦ T) (P.mapCLM Φ hΦ (star T)) :=
  P.inner_extend_adjoint P _ _ _ _ _ _ _ _ (hΦ T)

def mapHom (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y)) :
    𝒜 →⋆ₐ[ℂ] P.toModule.adjointable where
  toFun T := ⟨P.mapCLM Φ hΦ T, P.mapCLM Φ hΦ (star T), P.isAdjoint_mapCLM Φ hΦ T⟩
  map_one' := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLM Φ hΦ 1 (P.embed x) = P.embed x
    rw [P.mapCLM_embed, map_one, Module.End.one_apply])
  map_mul' T S := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLM Φ hΦ (T * S) (P.embed x) = P.mapCLM Φ hΦ T (P.mapCLM Φ hΦ S (P.embed x))
    rw [P.mapCLM_embed, P.mapCLM_embed, P.mapCLM_embed, map_mul, Module.End.mul_apply])
  map_zero' := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLM Φ hΦ 0 (P.embed x) = 0
    rw [P.mapCLM_embed, map_zero, LinearMap.zero_apply, map_zero])
  map_add' T S := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLM Φ hΦ (T + S) (P.embed x) =
      P.mapCLM Φ hΦ T (P.embed x) + P.mapCLM Φ hΦ S (P.embed x)
    rw [P.mapCLM_embed, P.mapCLM_embed, P.mapCLM_embed, map_add, LinearMap.add_apply, map_add])
  commutes' r := Subtype.ext (P.ext_embed fun x => by
    change P.mapCLM Φ hΦ (algebraMap ℂ 𝒜 r) (P.embed x) =
      (algebraMap ℂ (P.toModule.V →L[ℂ] P.toModule.V) r) (P.embed x)
    rw [P.mapCLM_embed, AlgHom.commutes, Module.algebraMap_end_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, map_smul])
  map_star' T := Subtype.ext ((P.toModule.isAdjoint_star _).unique (by
    change P.toModule.IsAdjoint (P.mapCLM Φ hΦ T) (P.mapCLM Φ hΦ (star T))
    exact P.isAdjoint_mapCLM Φ hΦ T)).symm

@[simp] theorem mapHom_val (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ P.X)
    (hΦ : ∀ T x y, P.pair (Φ T x) y = P.pair x (Φ (star T) y)) (T : 𝒜) :
    (P.mapHom Φ hΦ T).val = P.mapCLM Φ hΦ T := rfl

end Algebra

end PreHilbert

end Bost.KK.External
