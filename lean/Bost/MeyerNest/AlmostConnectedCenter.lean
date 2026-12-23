module

public import Bost.MeyerNest.GammaProper
public import Bost.MeyerNest.DoubledInducedCoefficient
public import Bost.MeyerNest.DoubledInducedIso
public import Bost.MeyerNest.AlmostConnectedReindex
public import Bost.MeyerNest.AlmostConnectedScalar

@[expose] public noncomputable section

open Set Topology CategoryTheory TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.Analytic Bost.Statement Bost.LocallyCompact Bost.Lafforgue
open Bost.Lafforgue.Dirac Bost.LieQuotient Bost.Amenable.HigsonKasparov Bost.Criterion.Haar

universe u v w

section Stabilizer

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] (M : SymmetricModel H)

local notation "S" => M.rangeSymGroup
local notation "D" => Lafforgue.SymGroup.V (Lafforgue.SymGroup.doubled S)
local notation "C" => Lafforgue.SymGroup.chart (Lafforgue.SymGroup.doubled S)
local notation "F" => CliffordFibre D
local notation "V" => Lafforgue.SymGroup.V S
local notation "x₀" => M.homogeneousChart (QuotientGroup.mk (1 : H))

attribute [local instance] Bost.LieQuotient.SymmetricModel.doubledInducedAction

omit [T2Space H] in
theorem doubledStabilizerObject_action_eq_doubledRow (p : M.Ktilde) (b : C₀(V,F)) :
    M.doubledStabilizerObject.alg.action p b = M.doubledRow (p : H) x₀ b := by
  rfl

omit [T2Space H] in
theorem doubledStabilizerObject_action_liftScalarHom (p : M.Ktilde)
    (f f' : C₀(ULift.{w} V,ℂ))
    (hf : ∀ z, f' (ULift.up z) = f (ULift.up ((M.toChartGroup (p : H))⁻¹ • z))) :
    M.doubledStabilizerObject.alg.action p (liftScalarHom F f) = liftScalarHom F f' :=
  (doubledStabilizerObject_action_eq_doubledRow M p _).trans
    (liftScalarHom_row
      (fun z => (C).cliffordTransport (Lafforgue.SymGroup.doubledDiagonal S (M.toChartGroup (p : H))) (M.coordinates (x₀,z)))
      (fun z => (p : H)⁻¹ • z) (M.doubledRow (p : H) x₀) (fun b z => M.doubledRow_apply (p : H) x₀ b z) f f'
      (fun z => (hf z).trans (congrArg (fun k : M.rangeSymGroup.G => f (ULift.up (k • z)))
        (map_inv M.toChartGroup (p : H)).symm)))

def doubledStabilizerCenter : C₀(ULift.{w} V,ℂ) →⋆ₙₐ[ℂ] M.doubledStabilizerObject.alg.carrier :=
  liftScalarHom F

omit [T2Space H] in
theorem doubledStabilizerCenter_commute (f : C₀(ULift.{w} V,ℂ))
    (a : M.doubledStabilizerObject.alg.carrier) : Commute (doubledStabilizerCenter.{w} M f) a :=
  liftScalarHom_commute F f a

omit [T2Space H] in
theorem doubledStabilizerCenter_dense :
    Dense {a : M.doubledStabilizerObject.alg.carrier |
      ∃ f b, doubledStabilizerCenter.{w} M f * b = a} :=
  liftScalarHom_dense F

omit [T2Space H] in
theorem doubledStabilizerCenter_action (p : M.Ktilde) (f f' : C₀(ULift.{w} V,ℂ))
    (hf : ∀ z, f' (ULift.up z) = f (ULift.up ((M.toChartGroup (p : H))⁻¹ • z))) :
    M.doubledStabilizerObject.alg.action p (doubledStabilizerCenter.{w} M f) =
      doubledStabilizerCenter.{w} M f' :=
  doubledStabilizerObject_action_liftScalarHom M p f f' hf

end Stabilizer

variable {U : Type v} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U]
  (M : SymmetricModel U) [SecondCountableTopology M.chartGroup]

abbrev stabilizerPreimage : Subgroup U := M.rangeModel.Ktilde.comap M.toChartGroup

abbrev stabilizerPulled : Obj.{0} ℂ (stabilizerPreimage M) :=
  M.rangeModel.doubledStabilizerObject.pullback
    (comapSubgroupHom M.toChartGroup M.rangeModel.Ktilde)
    (continuous_comapSubgroupHom M.toChartGroup M.rangeModel.Ktilde M.continuous_toChartGroup)

abbrev stabilizerCoefficient : Obj.{max u v} ℂ (stabilizerPreimage M) :=
  reindexCoefficient.{u,v} M.toChartGroup M.continuous_toChartGroup M.rangeModel.Ktilde
    M.rangeModel.doubledStabilizerObject

abbrev StabilizerSpace : Type (max u v) := ULift.{max u v} (Lafforgue.SymGroup.V M.rangeModel.rangeSymGroup)

def stabilizerChartHom : stabilizerPreimage M →* M.rangeModel.rangeSymGroup.G :=
  (M.rangeModel.toChartGroup.comp M.toChartGroup).comp (stabilizerPreimage M).subtype

omit [IsTopologicalGroup U] [LocallyCompactSpace U] [T2Space U]
  [SecondCountableTopology U] [SecondCountableTopology M.chartGroup] in
theorem continuous_stabilizerChartHom : Continuous (stabilizerChartHom M) :=
  (M.rangeModel.continuous_toChartGroup.comp M.continuous_toChartGroup).comp continuous_subtype_val

instance stabilizerAction : MulAction (stabilizerPreimage M) (StabilizerSpace.{u,v} M) :=
  liftedAction.{v,max u v} M.rangeModel.rangeSymGroup (stabilizerChartHom M)

instance stabilizerContinuousSMul : ContinuousSMul (stabilizerPreimage M) (StabilizerSpace.{u,v} M) :=
  liftedContinuousSMul.{v,max u v} M.rangeModel.rangeSymGroup (stabilizerChartHom M)
    (continuous_stabilizerChartHom M)

instance : LocallyCompactSpace (StabilizerSpace.{u,v} M) :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

instance : SecondCountableTopology (StabilizerSpace.{u,v} M) :=
  Homeomorph.ulift.isInducing.secondCountableTopology

def stabilizerCenter : C₀(StabilizerSpace.{u,v} M,ℂ) →⋆ₙₐ[ℂ]
    (stabilizerCoefficient.{u,v} M).alg.carrier :=
  coefficientCenter.{v,max u v} (stabilizerPulled M)
    (doubledStabilizerCenter.{max u v} M.rangeModel)

omit [IsTopologicalGroup U] [LocallyCompactSpace U] [T2Space U]
  [SecondCountableTopology U] in
theorem stabilizerCenter_commute (f : C₀(StabilizerSpace.{u,v} M,ℂ))
    (a : (stabilizerCoefficient.{u,v} M).alg.carrier) : Commute (stabilizerCenter M f) a :=
  coefficientCenter_commute.{v,max u v} (stabilizerPulled M) _
    (doubledStabilizerCenter_commute M.rangeModel) f a

omit [IsTopologicalGroup U] [LocallyCompactSpace U] [T2Space U]
  [SecondCountableTopology U] in
theorem stabilizerCenter_dense : Dense {a : (stabilizerCoefficient.{u,v} M).alg.carrier |
    ∃ f a', stabilizerCenter.{u,v} M f * a' = a} :=
  coefficientCenter_dense.{v,max u v} (stabilizerPulled M) _
    (doubledStabilizerCenter_dense M.rangeModel)

omit [IsTopologicalGroup U] [LocallyCompactSpace U] [T2Space U]
  [SecondCountableTopology U] in
theorem stabilizerCenter_equivariant (k : stabilizerPreimage M)
    (f f' : C₀(StabilizerSpace.{u,v} M,ℂ)) (hf : ∀ z, f' z = f (k⁻¹ • z)) :
    (stabilizerCoefficient.{u,v} M).alg.action k (stabilizerCenter M f) = stabilizerCenter M f' := by
  refine coefficientCenter_action.{v,max u v} (stabilizerPulled M) _ k f f' ?_
  refine doubledStabilizerCenter_action M.rangeModel
    (comapSubgroupHom M.toChartGroup M.rangeModel.Ktilde k) f f' fun z => ?_
  refine (hf (ULift.up z)).trans (congrArg f (congrArg ULift.up ?_))
  change stabilizerChartHom M k⁻¹ • z = _
  rw [map_inv]
  rfl

def stabilizerTensorProper (P : ProperSupportedObject.{max u v,v} (stabilizerPreimage M)) :
    ProperSupportedObject.{max u v,v} (stabilizerPreimage M) :=
  letI : IsClosed (stabilizerPreimage M : Set U) :=
    M.rangeModel.isClosed_Ktilde.preimage M.continuous_toChartGroup
  letI : LocallyCompactSpace (stabilizerPreimage M) :=
    (M.rangeModel.isClosed_Ktilde.preimage M.continuous_toChartGroup).locallyCompactSpace
  tensorProper (suspProper P) (stabilizerCoefficient.{u,v} M) (stabilizerCenter.{u,v} M)
    (stabilizerCenter_commute M) (stabilizerCenter_dense M) (stabilizerCenter_equivariant M)

omit [IsTopologicalGroup U] [LocallyCompactSpace U] [T2Space U]
  [SecondCountableTopology U] in
theorem stabilizerTensorProper_obj (P : ProperSupportedObject.{max u v,v} (stabilizerPreimage M)) :
    (stabilizerTensorProper.{u,v} M P).obj = P.obj.susp.tensor (stabilizerCoefficient.{u,v} M) := rfl

end Bost.MeyerNest
