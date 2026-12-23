module

public import Bost.KK.Descent.Factorization.MatrixRepresentation
public import Bost.KK.Uniqueness.LocalQuotient
public import Bost.KK.Category
public import Bost.KK.Fiber.KasparovCycle

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.Factorization

open Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "FF" => c.operator
local notation "Γ" => c.grading

set_option backward.isDefEq.respectTransparency false

local instance : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def repHom : X.alg.carrier →⋆ₙₐ[𝕜] ↥(c.E.hilbert.adjointable) where
  toFun := Uniqueness.repAdj c.toKasparovCycle
  map_zero' := Subtype.ext (map_zero c.representation)
  map_add' a b := Subtype.ext (map_add c.representation a b)
  map_mul' a b := Subtype.ext (map_mul c.representation a b)
  map_smul' r a := Subtype.ext (map_smul c.representation r a)
  map_star' a := Uniqueness.repAdj_star c.toKasparovCycle a |>.symm

def evenProjection : D := (1/2 : ℝ) • (1+Γ)

theorem evenProjection_star : star (evenProjection c)=evenProjection c := by
  rw [evenProjection,star_smul,star_add,star_one,c.grading_star,star_trivial]

private theorem half_add_one_sq {R : Type*} [Ring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] (x : R) (hx : x*x=1) :
    ((1/2:ℝ) • (1+x))*((1/2:ℝ) • (1+x))=(1/2:ℝ) • (1+x) := by
  have h : (1+x)*(1+x)=(2:ℝ) • (1+x) := by
    rw [two_smul]
    simp only [mul_add,add_mul,one_mul,mul_one,hx]
    abel
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,h,smul_smul]
  congr 1
  norm_num

theorem evenProjection_sq : evenProjection c * evenProjection c=evenProjection c :=
  half_add_one_sq c.grading c.grading_square

theorem evenProjection_comm (a : X.alg.carrier) : evenProjection c * repHom c a=repHom c a*evenProjection c := by
  rw [evenProjection,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one]
  congr 2
  exact Subtype.ext (c.representation_even a)

theorem operator_evenProjection : FF*evenProjection c=(1-evenProjection c)*FF := by
  have h : FF*Γ=-(Γ*FF) := by rw [c.operator_odd,neg_neg]
  rw [evenProjection,mul_smul_comm,mul_add,mul_one,h,sub_mul,one_mul,smul_mul_assoc,add_mul,one_mul]
  module

def cycleCompactIdeal := Uniqueness.compactIdealReal (M)

abbrev cycleQuotient := (cycleCompactIdeal c).Quotient

abbrev cycleQuotientMap := (cycleCompactIdeal c).quotientStarHom

def quotientRep : X.alg.carrier →ₙ+* cycleQuotient c where
  toFun a := cycleQuotientMap c (repHom c a)
  map_zero' := by rw [map_zero,map_zero]
  map_add' a b := by rw [map_add,map_add]
  map_mul' a b := by rw [map_mul,map_mul]

theorem quotient_compact_zero (T : D) (hT : T.val ∈ (M).compactOperators) : cycleQuotientMap c T=0 :=
  (ClosedStarIdeal.quotientStarHom_eq_zero (cycleCompactIdeal c)).mpr
    ((Uniqueness.mem_compactIdealReal c.toKasparovCycle T).2 hT)

theorem quotient_F_comm (a : X.alg.carrier) :
    cycleQuotientMap c FF * quotientRep c a = quotientRep c a * cycleQuotientMap c FF := by
  change cycleQuotientMap c FF * cycleQuotientMap c (repHom c a) =
    cycleQuotientMap c (repHom c a) * cycleQuotientMap c FF
  apply sub_eq_zero.mp
  rw [← map_mul,← map_mul,← map_sub]
  exact quotient_compact_zero c _ (c.compact_commutator a)

theorem quotient_F_sq_rep (a : X.alg.carrier) :
    quotientRep c a * (cycleQuotientMap c FF * cycleQuotientMap c FF) = quotientRep c a := by
  have hz := quotient_compact_zero c ((FF*FF-1)*repHom c a) (c.compact_square a)
  change cycleQuotientMap c ((FF*FF-1)*repHom c a) = 0 at hz
  rw [map_mul,map_sub,map_mul,map_one,sub_mul,one_mul,sub_eq_zero] at hz
  change (cycleQuotientMap c FF*cycleQuotientMap c FF)*quotientRep c a=quotientRep c a at hz
  let p := cycleQuotientMap c FF
  let r := quotientRep c a
  have h : p*r=r*p := quotient_F_comm c a
  change r*(p*p)=r
  calc
    r*(p*p) = (r*p)*p := (mul_assoc _ _ _).symm
    _ = (p*r)*p := congrArg (· * p) h.symm
    _ = p*(r*p) := mul_assoc _ _ _
    _ = p*(p*r) := congrArg (p * ·) h.symm
    _ = (p*p)*r := (mul_assoc _ _ _).symm
    _ = r := hz

def quotientPair : MatrixPair (R := cycleQuotient c) (C := X.alg.carrier) where
  rep := quotientRep c
  rep_star a := by
    change star (cycleQuotientMap c (repHom c a)) = cycleQuotientMap c (repHom c (star a))
    rw [← map_star (cycleQuotientMap c), map_star (repHom c)]
  p := cycleQuotientMap c (evenProjection c)
  p_star := by rw [← map_star,evenProjection_star]
  p_sq := by rw [← map_mul,evenProjection_sq]
  F := cycleQuotientMap c c.operator
  F_star := by rw [← map_star,hc]
  F_odd := by
    have h := congrArg (cycleQuotientMap c) (operator_evenProjection c)
    simp only [map_mul,map_sub,map_one] at h
    exact h
  p_comm a := by
    change cycleQuotientMap c (evenProjection c) * cycleQuotientMap c (repHom c a) =
      cycleQuotientMap c (repHom c a) * cycleQuotientMap c (evenProjection c)
    rw [← map_mul,← map_mul,evenProjection_comm]
  F_comm := quotient_F_comm c
  F_sq_rep := quotient_F_sq_rep c

end Bost.KK.Factorization
