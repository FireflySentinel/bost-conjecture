module

public import Bost.Criterion.GammaLift.StageSupported
public import Bost.Criterion.GammaLift.SectionCenter

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement Criterion.Haar Criterion.Haar.Top Criterion.Gamma
  Bost.Amenable.HigsonKasparov OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {Z : CocompactSubspace G S} (P : ProperSupportedObject.{max u v,v} G)

local notation "Dz" => spaceObj (G := G) ℂ Z


attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

local instance properSMulOp : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod

variable (W : CocompactSubspace G (Z × P.space))

variable {L : CocompactSubspace G S} (f : StageMap W L)

omit [T2Space G] [SecondCountableTopology G] in
theorem secVal_supportedCentral (h : C₀(L, ℂ))
    (e : (supportedObj (Y := Z) P W).alg.carrier) :
    secVal P W (((supportedCentral P W f).hom h).fst e) =
      sectionMul P (liftedFunction P W f h) (secVal P W e) := rfl

omit [T2Space G] [SecondCountableTopology G] in
theorem sectionInverse_supportedOp (h : C₀(L, ℂ)) (g : C₀(P.space, ℂ))
    (hg : ∀ x : W, g (x : Z × P.space).2 = h (f.map x))
    (e : (supportedObj (Y := Z) P W).alg.carrier) :
    (sectionInverse Z P.obj).toHom (secVal P W (((supportedCentral P W f).hom h).fst e)) =
      ((tensorCentralAction P Dz).hom g).fst
        ((sectionInverse Z P.obj).toHom (secVal P W e)) := by
  have h2 : sectionMul P (liftedFunction P W f h) (secVal P W e) =
      rightConst P g (secVal P W e) := by
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change secVal P W e y * P.centerHom (slice y (liftedFunction P W f h)) =
      secVal P W e y * P.centerHom g
    have h1 := (show secVal P W e ∈ supportedAlgebra P W from e.property) y
      (slice y (liftedFunction P W f h) - g) fun t ht => by
        change liftedFunction P W f h (y, t) - g t = 0
        rw [liftedFunction_apply P W f h ⟨(y, t), ht⟩, hg ⟨(y, t), ht⟩, sub_self]
    rw [map_sub, mul_sub, sub_eq_zero] at h1
    exact h1
  refine (congrArg (sectionInverse Z P.obj).toHom
    ((secVal_supportedCentral P W f h e).trans h2)).trans ?_
  exact (tensor_center_sectionInverse P g (secVal P W e)).symm

end Bost.Criterion.GammaLift
