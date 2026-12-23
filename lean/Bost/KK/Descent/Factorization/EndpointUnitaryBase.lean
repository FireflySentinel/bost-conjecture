module

public import Bost.KK.Descent.Factorization.EndpointZeroCycle
public import Bost.KK.Descent.Factorization.EndpointUnitaryMatrix

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group TripleModule


universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance endpointUnitaryBaseCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance endpointUnitaryBaseRealAlgebra : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _

set_option backward.isDefEq.respectTransparency false

def endpointUnitary : (W).adjointable := matrix (M) (endpointUnitaryMatrix c)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem endpointUnitaryMatrix_unitary :
    (endpointUnitaryMatrix c)ᴴ*endpointUnitaryMatrix c=1 ∧
      endpointUnitaryMatrix c*(endpointUnitaryMatrix c)ᴴ=1 := by
  obtain ⟨hpq,hqp⟩ := projection_cross_zero c
  have hq : star Q=Q := by rw [star_sub,star_one,evenProjection_star]
  have hqq : Q*Q=Q := by rw [mul_sub,mul_one,hqp,sub_zero]
  have hsum : P+Q=1 := by rw [← add_sub_assoc,add_sub_cancel_left]
  exact endpointMatrix_unitary P Q (evenProjection_star c) hq (evenProjection_sq c) hqq hpq hqp hsum

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpointUnitary_star_mul : star (endpointUnitary c)*endpointUnitary c=1 := by
  let A := endpointUnitaryMatrix c
  change star (matrix (M) A)*matrix (M) A=1
  exact (congrArg (fun T : (W).adjointable => T*matrix (M) A) (matrix_star (M) A)).trans
    ((matrix_mul (M) Aᴴ A).symm.trans
      ((congrArg (matrix (M)) (endpointUnitaryMatrix_unitary c).1).trans (matrix_one (M))))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpointUnitary_mul_star : endpointUnitary c*star (endpointUnitary c)=1 := by
  let A := endpointUnitaryMatrix c
  change matrix (M) A*star (matrix (M) A)=1
  exact (congrArg (fun T : (W).adjointable => matrix (M) A*T) (matrix_star (M) A)).trans
    ((matrix_mul (M) A Aᴴ).symm.trans
      ((congrArg (matrix (M)) (endpointUnitaryMatrix_unitary c).2).trans (matrix_one (M))))

def endpointEquivCLM : (W).V ≃L[𝕜] (W).V :=
  ContinuousLinearEquiv.equivOfInverse (endpointUnitary c).val (star (endpointUnitary c)).val
    (fun x => congrArg (fun T : (W).adjointable => T.val x) (endpointUnitary_star_mul c))
    (fun x => congrArg (fun T : (W).adjointable => T.val x) (endpointUnitary_mul_star c))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpointEquiv_inner (x y : (W).V) :
    (W).inner (endpointEquivCLM c x) (endpointEquivCLM c y)=(W).inner x y := by
  change (W).inner ((endpointUnitary c).val x) ((endpointUnitary c).val y)=_
  rw [(W).isAdjoint_star]
  exact congrArg (fun T : (W).adjointable => (W).inner x (T.val y)) (endpointUnitary_star_mul c)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem endpointUnitary_equivariant (g : G) :
    (TripleModule.equiv c.E).translate g (endpointUnitary c)=endpointUnitary c := by
  let f := (translateAction c g).toRingHom
  have hp : f P=P := translate_evenProjection c g
  have hq : f Q=Q := by rw [map_sub,map_one,hp]
  have h : (endpointUnitaryMatrix c).map f=endpointUnitaryMatrix c :=
    (endpointMatrix_map f P Q).trans (congrArg₂ endpointMatrix hp hq)
  exact (matrix_translate c.E g _).trans (congrArg (matrix (M)) h)

end Bost.KK.Factorization
