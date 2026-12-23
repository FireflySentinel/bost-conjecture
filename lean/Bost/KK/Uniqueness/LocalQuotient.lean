module

public import Bost.KK.Uniqueness.CompactIdeal
public import Bost.KK.RealCStar.Adjointable

@[expose] public noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Uniqueness

open Analytic Statement RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {G A B : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : KasparovCycle α β)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "K" => c.E.hilbert.compactOperators
local notation "π" => repAdj c

local instance localQuotientRealNormedAlgebra : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance localQuotientRealStarModule : StarModule ℝ D where
  star_smul r T := by
    change star ((r : 𝕜) • T) = (r : 𝕜) • star T
    rw [star_smul, RCLike.star_def, RCLike.conj_ofReal]


private theorem comm_add_eq {R : Type*} [Ring R] (x y p : R) :
    (x+y)*p - p*(x+y) = (x*p-p*x)+(y*p-p*y) := by
  rw [add_mul, mul_add]
  abel

private theorem comm_mul_eq {R : Type*} [Ring R] (x y p : R) :
    x*y*p - p*(x*y) = x*(y*p-p*y)+(x*p-p*x)*y := by
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem move_left_eq {R : Type*} [Ring R] (x y p : R) :
    p*(x*y) = x*(p*y) - (x*p-p*x)*y := by
  simp only [sub_mul, mul_assoc]
  abel

private theorem move_right_eq {R : Type*} [Ring R] (x y p : R) :
    x*y*p = (x*p)*y + x*(y*p-p*y) := by
  simp only [mul_sub, mul_assoc]
  abel

private theorem comm_inv_eq {R : Type*} [Ring R] (x y p : R) (h : x*y=1) (h' : y*x=1) :
    y*p - p*y = -(y*(x*p-p*x)*y) := by
  rw [mul_sub, sub_mul, ← mul_assoc y x p, h', one_mul, mul_assoc y (p*x) y,
    mul_assoc p x y, h, mul_one, neg_sub]

private theorem reverse_difference {R : Type*} [Ring R] (x y : R) : x-y = -(y-x) :=
  (neg_sub _ _).symm

abbrev zeroOfRing {R : Type*} (h : Ring R) : Zero R := by let := h; infer_instance
abbrev oneOfRing {R : Type*} (h : Ring R) : One R := by let := h; infer_instance
abbrev addOfRing {R : Type*} (h : Ring R) : Add R := by let := h; infer_instance
abbrev mulOfRing {R : Type*} (h : Ring R) : Mul R := by let := h; infer_instance
abbrev subOfRing {R : Type*} (h : Ring R) : Sub R := by let := h; infer_instance
abbrev negOfRing {R : Type*} (h : Ring R) : Neg R := by let := h; infer_instance

def pseudolocal : StarSubalgebra ℝ D where
  carrier := {T | ∀ a, (T*π a - π a*T).val ∈ K}
  add_mem' {T S} hT hS := by
    intro a
    rw [comm_add_eq T S (π a)]
    exact Submodule.add_mem _ (hT a) (hS a)
  mul_mem' {T S} hT hS := by
    intro a
    rw [comm_mul_eq T S (π a)]
    exact Submodule.add_mem _ ((M).adjointable_mul_mem_compact T (hS a)) ((M).mul_adjointable_mem_compact S (hT a))
  algebraMap_mem' r := by
    intro a
    rw [Algebra.commutes r (π a),sub_self]
    exact Submodule.zero_mem _
  star_mem' {T} hT := by
    intro a
    have h := star_val_mem_compact M (hT (star a))
    simp only [star_sub,star_mul,repAdj_star,star_star] at h
    rw [reverse_difference (star T * π a) (π a * star T)]
    exact Submodule.neg_mem _ h

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem isClosed_pseudolocal : IsClosed (pseudolocal c : Set D) := by
  have he : (pseudolocal c : Set D) = ⋂ a : A, {T | (T*π a-π a*T).val ∈ K} := by
    ext T
    change (∀ a, (T*π a-π a*T).val ∈ K) ↔ _
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
  rw [he]
  exact isClosed_iInter fun a => (M).isClosed_compactOperators.preimage
    (continuous_subtype_val.comp ((continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id)))

local notation "L" => pseudolocal c
scoped instance pseudolocalNormedRing : NormedRing L := SubringClass.toNormedRing (pseudolocal c)
scoped instance pseudolocalRing : Ring L := (pseudolocalNormedRing c).toRing
scoped instance pseudolocalSemiring : Semiring L := (pseudolocalRing c).toSemiring
scoped instance pseudolocalNonUnitalNonAssocRing : NonUnitalNonAssocRing L :=
  (pseudolocalRing c).toNonUnitalRing.toNonUnitalNonAssocRing
scoped instance pseudolocalNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring L :=
  (pseudolocalNonUnitalNonAssocRing c).toNonUnitalNonAssocSemiring
scoped instance pseudolocalAlgebra : Algebra ℝ L := StarSubalgebra.algebra (pseudolocal c)
scoped instance pseudolocalNormedAlgebra : NormedAlgebra ℝ L := SubalgebraClass.toNormedAlgebra (pseudolocal c)
scoped instance pseudolocalStarRing : StarRing L := StarSubalgebra.starRing (pseudolocal c)
scoped instance pseudolocalStar : Star L := (pseudolocalStarRing c).toStarMul.toInvolutiveStar.toStar
scoped instance pseudolocalStarModule : StarModule ℝ L := StarSubalgebra.starModule (pseudolocal c)
instance pseudolocalClosed : IsClosed (L : Set D) := isClosed_pseudolocal c
instance pseudolocalComplete : CompleteSpace L := (isClosed_pseudolocal c).completeSpace_coe

def locallyCompactIdeal : RealCStar.ClosedStarIdeal L where
  ideal := TwoSidedIdeal.mk' (R := ↥(pseudolocal c)) {T : L | ∀ a, (T.val*π a).val ∈ K ∧ (π a*T.val).val ∈ K}
    (by intro a; simp only [ZeroMemClass.coe_zero,zero_mul,mul_zero]; exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩)
    (by
      intro T S hT hS a
      refine ⟨?_,?_⟩
      · change ((T.val+S.val)*π a).val ∈ K
        rw [add_mul]
        exact Submodule.add_mem _ (hT a).1 (hS a).1
      · change (π a*(T.val+S.val)).val ∈ K
        rw [mul_add]
        exact Submodule.add_mem _ (hT a).2 (hS a).2)
    (by
      intro T hT a
      refine ⟨?_,?_⟩
      · change (-T.val*π a).val ∈ K
        have he : (-T.val*π a).val = -(T.val*π a).val := congrArg Subtype.val (neg_mul T.val (π a))
        rw [he]
        exact Submodule.neg_mem _ (hT a).1
      · change (π a*(-T.val)).val ∈ K
        have he : (π a*(-T.val)).val = -(π a*T.val).val := congrArg Subtype.val (mul_neg (π a) T.val)
        rw [he]
        exact Submodule.neg_mem _ (hT a).2)
    (by
      intro T S hS a
      refine ⟨?_,?_⟩
      · change (T.val*S.val*π a).val ∈ K
        rw [mul_assoc]; exact (M).adjointable_mul_mem_compact _ (hS a).1
      · change (π a*(T.val*S.val)).val ∈ K
        rw [move_left_eq T.val S.val (π a)]
        exact Submodule.sub_mem _ ((M).adjointable_mul_mem_compact _ (hS a).2)
          ((M).mul_adjointable_mem_compact _ (T.property a)))
    (by
      intro T S hT a
      refine ⟨?_,?_⟩
      · change (T.val*S.val*π a).val ∈ K
        rw [move_right_eq T.val S.val (π a)]
        exact Submodule.add_mem _ ((M).mul_adjointable_mem_compact _ (hT a).1)
          ((M).adjointable_mul_mem_compact _ (S.property a))
      · change (π a*(T.val*S.val)).val ∈ K
        rw [← mul_assoc]; exact (M).mul_adjointable_mem_compact _ (hT a).2)
  star_mem := by
    intro T hT
    rw [TwoSidedIdeal.mem_mk'] at hT ⊢
    intro a
    have h₁ := star_val_mem_compact M (hT (star a)).1
    have h₂ := star_val_mem_compact M (hT (star a)).2
    rw [star_mul,repAdj_star,star_star] at h₁ h₂
    exact ⟨h₂,h₁⟩
  isClosed := by
    rw [TwoSidedIdeal.coe_mk']
    have he : {T : L | ∀ a, (T.val*π a).val ∈ K ∧ (π a*T.val).val ∈ K} =
        ⋂ a : A, {T : L | (T.val*π a).val ∈ K ∧ (π a*T.val).val ∈ K} := by ext; simp
    rw [he]
    exact isClosed_iInter fun a =>
      ((M).isClosed_compactOperators.preimage (continuous_subtype_val.comp (continuous_subtype_val.mul continuous_const))).inter
      ((M).isClosed_compactOperators.preimage (continuous_subtype_val.comp (continuous_const.mul continuous_subtype_val)))

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem mem_locallyCompactIdeal (T : L) : T ∈ (locallyCompactIdeal c).ideal ↔
    ∀ a, (T.val*π a).val ∈ K ∧ (π a*T.val).val ∈ K := by
  simp only [locallyCompactIdeal,TwoSidedIdeal.mem_mk']
  rfl

def compactPseudolocal (T : D) (hT : T.val ∈ K) : L :=
  ⟨T, fun _ => Submodule.sub_mem _ ((M).mul_adjointable_mem_compact _ hT) ((M).adjointable_mul_mem_compact _ hT)⟩

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem compactPseudolocal_mem (T : D) (hT : T.val ∈ K) :
    compactPseudolocal c T hT ∈ (locallyCompactIdeal c).ideal :=
  (mem_locallyCompactIdeal c _).mpr fun _ => ⟨(M).mul_adjointable_mem_compact _ hT,(M).adjointable_mul_mem_compact _ hT⟩

omit [CStarRing A] in
omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem pseudolocal_inv {S : L} {T : D} (hST : S.val*T=1) (hTS : T*S.val=1) : T ∈ pseudolocal c := by
  intro a
  rw [comm_inv_eq S.val T (π a) hST hTS]
  exact Submodule.neg_mem _ ((M).mul_adjointable_mem_compact T ((M).adjointable_mul_mem_compact T (S.property a)))

omit [CStarRing A] in
theorem pseudolocalUnitPositive (S : L) (a : ℝ) (ha : 0 < a) :
    IsUnit (algebraMap ℝ L a + star S*S) := by
  let R : L := algebraMap ℝ L a+star S*S
  have hR : IsUnit R.val := adjointable_isUnit_add_star_mul M S.val a ha
  let U : D := ↑hR.unit⁻¹
  have hL : R.val*U=1 := hR.mul_val_inv
  have hR' : U*R.val=1 := hR.val_inv_mul
  exact ⟨⟨R,⟨U,pseudolocal_inv c hL hR'⟩,Subtype.ext hL,Subtype.ext hR'⟩,rfl⟩

instance pseudolocalPositive : Fact (∀ s : L, ∀ a : ℝ, 0 < a → IsUnit (algebraMap ℝ L a+star s*s)) :=
  ⟨pseudolocalUnitPositive c⟩

abbrev LocalCalkin [Nontrivial L] := (locallyCompactIdeal c).Quotient


scoped instance localCalkinNormedRing [Nontrivial L] : NormedRing (LocalCalkin c) :=
  RealCStar.ClosedStarIdeal.quotientNormedRing (locallyCompactIdeal c)
scoped instance localCalkinRing [Nontrivial L] : Ring (LocalCalkin c) := (localCalkinNormedRing c).toRing
scoped instance localCalkinSemiring [Nontrivial L] : Semiring (LocalCalkin c) := (localCalkinRing c).toSemiring
scoped instance localCalkinNormedAlgebra [Nontrivial L] : NormedAlgebra ℝ (LocalCalkin c) :=
  RealCStar.ClosedStarIdeal.quotientNormedAlgebra (locallyCompactIdeal c)
scoped instance localCalkinAlgebra [Nontrivial L] : Algebra ℝ (LocalCalkin c) := (localCalkinNormedAlgebra c).toAlgebra
scoped instance localCalkinStarRing [Nontrivial L] : StarRing (LocalCalkin c) :=
  RealCStar.ClosedStarIdeal.quotientStarRing (locallyCompactIdeal c)
scoped instance localCalkinStar [Nontrivial L] : Star (LocalCalkin c) :=
  RealCStar.ClosedStarIdeal.quotientStar (locallyCompactIdeal c)
scoped instance localCalkinZero [Nontrivial L] : Zero (LocalCalkin c) := zeroOfRing (localCalkinRing c)
scoped instance localCalkinOne [Nontrivial L] : One (LocalCalkin c) := oneOfRing (localCalkinRing c)
scoped instance localCalkinAdd [Nontrivial L] : Add (LocalCalkin c) := addOfRing (localCalkinRing c)
scoped instance localCalkinMul [Nontrivial L] : Mul (LocalCalkin c) := mulOfRing (localCalkinRing c)
scoped instance localCalkinSub [Nontrivial L] : Sub (LocalCalkin c) := subOfRing (localCalkinRing c)
scoped instance localCalkinNeg [Nontrivial L] : Neg (LocalCalkin c) := negOfRing (localCalkinRing c)

def localCalkinMap [Nontrivial L] : L →⋆ₐ[ℝ] LocalCalkin c := (locallyCompactIdeal c).quotientStarHom

scoped instance localCalkinFunLike [Nontrivial L] :
    FunLike (L →⋆ₐ[ℝ] LocalCalkin c) L (LocalCalkin c) := StarAlgHom.instFunLike

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem mem_compactIdealReal (T : D) : T ∈ (compactIdealReal M).ideal ↔ T.val ∈ K := by
  simp only [compactIdealReal,TwoSidedIdeal.mem_mk']
  rfl

instance adjointablePositive : Fact (∀ s : D, ∀ a : ℝ, 0 < a → IsUnit (algebraMap ℝ D a+star s*s)) :=
  ⟨adjointable_isUnit_add_star_mul M⟩

abbrev Calkin [Nontrivial D] := (compactIdealReal M).Quotient

def calkinMap [Nontrivial D] : D →⋆ₐ[ℝ] Calkin c := (compactIdealReal M).quotientStarHom

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem calkin_commute [Nontrivial D] (T : L) (a : A) : Commute (calkinMap c (π a)) (calkinMap c T.val) := by
  show calkinMap c (π a) * calkinMap c T.val = calkinMap c T.val * calkinMap c (π a)
  apply sub_eq_zero.mp
  rw [← map_mul,← map_mul,← map_sub]
  apply (RealCStar.ClosedStarIdeal.quotientStarHom_eq_zero (compactIdealReal M)).2
  apply (mem_compactIdealReal c _).2
  rw [← neg_sub]
  exact Submodule.neg_mem _ (T.property a)

end Bost.KK.Uniqueness
