module

public import Bost.Criterion.GammaLift.SectionCenter
public import Bost.Criterion.GammaLift.StageApprox
public import Bost.Criterion.GammaLift.SupportApprox
public import Bost.Criterion.Gamma.ProperDescentAction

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

local instance properSMulProper : ProperSMul G (Z × P.space) := Bost.Simplicial.properSMul_prod

variable (W : CocompactSubspace G (Z × P.space))

omit [T2Space G] in
theorem sectionInverse_mem_piece (C : Compacts P.space)
    (hC : ∀ x ∈ (W : Set (Z × P.space)), x.2 ∈ pieceOpen (G := G) C)
    (e : (supportedObj (Y := Z) P W).alg.carrier) :
    (sectionInverse Z P.obj).toHom (secVal P W e) ∈
      ((tensorCentralAction P Dz).supportStage (pieceOpen (G := G) C)).algebra := by
  refine mem_supportStage_of_approx (tensorCentralAction P Dz) (pieceOpen (G := G) C) _
    fun ε hε => ?_
  obtain ⟨g, hg, hn⟩ := exists_rightConst_close P W C hC (secVal P W e) e.property ε hε
  refine ⟨g, hg, ?_⟩
  refine lt_of_eq_of_lt (congrArg (fun z => ‖(sectionInverse Z P.obj).toHom (secVal P W e) - z‖)
    (tensor_center_sectionInverse P g (secVal P W e))) ?_
  exact lt_of_le_of_lt (norm_equivHom_sub_le (sectionInverse Z P.obj) _ _) hn

end Bost.Criterion.GammaLift
