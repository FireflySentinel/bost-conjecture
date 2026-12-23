module

public import Bost.Criterion.GammaLift.SectionIso

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement Criterion.Haar Criterion.Gamma

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] (Z : CocompactSubspace G S)

local notation "Dz" => spaceObj (G := G) ℂ Z

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

def sectionInverse (A : Obj.{u} ℂ G) : EquivHom (sectionObj (Y := Z) A) ((Dz).tensor A) where
  toHom := NonUnitalStarAlgHom.ofClass
    (StarAlgEquiv.ofBijective (sectionTensor Z A) (sectionTensor_bijective Z A)).symm
  equivariant g x := by
    let e := StarAlgEquiv.ofBijective (sectionTensor Z A) (sectionTensor_bijective Z A)
    refine (sectionTensor_bijective Z A).1 ?_
    have h1 (y : C₀(Z, A.alg.carrier)) : sectionTensor Z A (e.symm y) = y := e.apply_symm_apply y
    refine (h1 _).trans (Eq.trans ?_ ((sectionHom Z A).equivariant g (e.symm _)).symm)
    exact congrArg (sectionAction (Y := Z) A g) (h1 _).symm

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem sectionHom_inverse (A : Obj.{u} ℂ G) :
    (sectionInverse Z A).comp (sectionHom Z A) = EquivHom.id (sectionObj (Y := Z) A) :=
  EquivHom.ext fun y => (StarAlgEquiv.ofBijective (sectionTensor Z A)
    (sectionTensor_bijective Z A)).apply_symm_apply y

omit [T2Space G] [SecondCountableTopology G] [ProperSMul G S] in
theorem inverse_sectionHom (A : Obj.{u} ℂ G) :
    (sectionHom Z A).comp (sectionInverse Z A) = EquivHom.id ((Dz).tensor A) :=
  EquivHom.ext fun x => (StarAlgEquiv.ofBijective (sectionTensor Z A)
    (sectionTensor_bijective Z A)).symm_apply_apply x

end Bost.Criterion.GammaLift
