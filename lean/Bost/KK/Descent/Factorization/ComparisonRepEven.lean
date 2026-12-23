module

public import Bost.KK.Descent.Factorization.CycleAlgebraAction
public import Bost.KK.Descent.Factorization.ComparisonRepHom

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar
open TripleModule

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "A" => cycleAlgebra c hc
local notation "W" => (EquivariantHilbertModule.hilbert (TripleModule.equiv c.E))

local instance cycleComparisonRepCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleComparisonRepRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleComparisonRepRealStarModule : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

def evenRep (a : X.alg.carrier) : D := P*repHom c a

theorem evenRep_zero : evenRep c 0=0 := by rw [evenRep,map_zero,mul_zero]
theorem evenRep_add (a b : X.alg.carrier) : evenRep c (a+b)=evenRep c a+evenRep c b := by rw [evenRep,evenRep,evenRep,map_add,mul_add]
theorem evenRep_smul (r : 𝕜) (a : X.alg.carrier) : evenRep c (r • a)=r • evenRep c a := by rw [evenRep,evenRep,map_smul,mul_smul_comm]
private theorem projection_mul_generic {R : Type*} [Ring R] (p a b : R)
    (hp : p*p=p) (ha : p*a=a*p) : p*(a*b)=(p*a)*(p*b) := by
  calc
    p*(a*b) = p*p*a*b := by rw [hp,mul_assoc]
    _ = p*(p*a)*b := by rw [mul_assoc p p]
    _ = p*(a*p)*b := by rw [ha]
    _ = (p*a)*(p*b) := by rw [← mul_assoc p a p,mul_assoc (p*a) p]

theorem evenRep_mul (a b : X.alg.carrier) : evenRep c (a*b)=evenRep c a*evenRep c b := by
  change P*repHom c (a*b)=(P*repHom c a)*(P*repHom c b)
  rw [map_mul]
  exact projection_mul_generic P (repHom c a) (repHom c b) (evenProjection_sq c) (evenProjection_comm c a)

theorem evenRep_star (a : X.alg.carrier) : evenRep c (star a)=star (evenRep c a) := by
  rw [evenRep,evenRep,star_mul,evenProjection_star,← map_star]
  exact evenProjection_comm c (star a)

theorem evenRep_equivariant (g : G) (a : X.alg.carrier) :
    translateAction c g (evenRep c a) = evenRep c (X.alg.action g a) := by
  change translateAction c g (P*repHom c a)=P*repHom c (X.alg.action g a)
  exact (map_mul (translateAction c g) P (repHom c a)).trans
    (congrArg₂ (·*·) (translate_evenProjection c g) (translate_rep c g a))

def evenRepHom : X.alg.carrier →⋆ₙₐ[𝕜] D where
  toFun := evenRep c
  map_zero' := evenRep_zero c
  map_add' := evenRep_add c
  map_mul' := evenRep_mul c
  map_smul' := evenRep_smul c
  map_star' := evenRep_star c


end Bost.KK.Factorization
