module

public import Bost.KK.External.GeneralCycle
public import Bost.KK.External.ExteriorFibreData

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar] (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  (p : ContinuousKasparovCycle.{v,0,u,u,u} α (sectionAction (J := I) β))

local instance exteriorHomotopySep : SeparableSpace C(I,B) := separableSpace_pathCoefficients
local notation "PathCoeff" => C(I,MinimalTensor B N)
local instance exteriorPathCoeffSep : SeparableSpace (PathCoeff) := separableSpace_pathCoefficients
local notation "DomainCoeff" => MinimalTensor C(I,B) N
local instance exteriorPathOrder : PartialOrder (PathCoeff) := CStarAlgebra.spectralOrder _
local instance exteriorPathStarOrder : StarOrderedRing (PathCoeff) := CStarAlgebra.spectralOrderedRing _


local notation "P₁" => p.exterior ν
local notation "qPath" => tensorPathHom (B := B) (N := N)
local notation "hPath" => tensorPathHom_surjective (B := B) (N := N)
local notation "hEquiv" => tensorPathHom_equivariant β ν

abbrev exteriorPath : ContinuousKasparovCycle.{v,0,u+1,u+1,u+1} (minimalAction α ν) (sectionAction (J := I) (minimalAction β ν)) :=
  CoefficientQuotient.quotientCycle qPath hPath hEquiv (P₁)

variable {c : ContinuousKasparovCycle.{v,0,u,u,u} α β} (t : I)
  (ev : KasparovFiberEvaluation p.toKasparovCycle t c.toKasparovCycle)

def exteriorFibreEvaluation :
    KasparovFiberEvaluation (exteriorPath ν p).toKasparovCycle t (c.exterior ν).toKasparovCycle := by
  let data := TensorModel.exteriorFibreData ν p (Linking.operatorEmbedding (N := N) p.E.hilbert)
    (Linking.equivariantEmbedding (N := N) p.E) (Linking.operatorEmbedding (N := N) c.E.hilbert)
    (Linking.equivariantEmbedding (N := N) c.E) t ev
  let fiber := CoefficientQuotient.fibreEvaluation (P₁) (c.exterior ν) qPath hPath hEquiv t data
  exact fiber

def exteriorHomotopy {c d : ContinuousKasparovCycle.{v,0,u,u,u} α β} (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (c.exterior ν) (d.exterior ν) where
  pathCycle := exteriorPath ν h.pathCycle
  start := exteriorFibreEvaluation ν h.pathCycle 0 h.start
  finish := exteriorFibreEvaluation ν h.pathCycle 1 h.finish

end Bost.KK.External
