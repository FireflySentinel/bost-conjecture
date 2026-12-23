module

public import Bost.Almost.NormalizedGraphData
public import Bost.Almost.HodgeGraphDifferential
public import Bost.Almost.PairRenorm

@[expose] public section

noncomputable section
open Set LinearPMap ContinuousLinearMap Topology

namespace Bost.Lafforgue.Dirac

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : E →ₗ.[ℂ] E} (hc : d.IsClosed) (hd : Dense (d.domain : Set E))
    (hsq : ∀ x : d.domain, ∃ h : d x ∈ d.domain, d ⟨d x,h⟩=0)
    (hT : IsSelfAdjoint (d+d†)) (hgap : ‖res hT-kernelProjection hT‖ < 1)

local notation "e" => hodgeGraphEquiv hc hd hsq hT hgap
local notation "K" => differentialKernelProjection hc
local notation "F" => phase hT
local notation "W" => phaseGraphWeight hT

variable (Ug : G →* (d.graph →L[ℂ] d.graph))

include hd hsq in
def hodgeNormalizedAction : G →* (E →L[ℂ] E) where
  toFun g := renormConjugation (e).symm (Ug g)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    rw [renormConjugation_apply,map_one,_root_.one_apply_eq_self,ContinuousLinearEquiv.symm_symm,(e).symm_apply_apply,_root_.one_apply_eq_self]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    rw [renormConjugation_apply,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,renormConjugation_apply,renormConjugation_apply,ContinuousLinearEquiv.symm_symm,(e).apply_symm_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hd hsq in
theorem hodgeNormalizedAction_apply (g : G) (x : E) :
    hodgeNormalizedAction hc hd hsq hT hgap Ug g x=(e).symm (Ug g (e x)) := rfl

variable (U : G →* (E →L[ℂ] E))
    (hU : ∀ g (x : d.graph), (Ug g x).val.1=U g x.val.1)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hd hsq hU in
theorem hodgeNormalizedAction_weight (g : G) :
    (K+W*(1-K))*hodgeNormalizedAction hc hd hsq hT hgap Ug g=U g*(K+W*(1-K)) := by
  apply ContinuousLinearMap.ext
  intro x
  have he := hU g (e x)
  rw [← (e).apply_symm_apply (Ug g (e x)),hodgeGraphEquiv_apply,hodgeGraphEquiv_apply] at he
  exact he

def graphSecond : d.graph →L[ℂ] E := (snd ℂ E E).comp d.graph.subtypeL

def graphSecondDefect (g : G) : d.graph →L[ℂ] E := (graphSecond (d:=d)).comp (Ug g)-(U g).comp (graphSecond (d:=d))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hd hsq in
theorem hodgeNormalizedAction_derivative (g : G) :
    normalizedGraphDerivativeDefect K F U (hodgeNormalizedAction hc hd hsq hT hgap Ug) g =
      (graphSecondDefect Ug U g).comp (e).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  have he := congrArg (fun z : d.graph => z.val.2) ((e).apply_symm_apply (Ug g (e x)))
  rw [hodgeGraphEquiv_apply] at he
  change hodgeGraphDifferential hc hT ((e).symm (Ug g (e x)))=(Ug g (e x)).val.2 at he
  change hodgeGraphDifferential hc hT ((e).symm (Ug g (e x)))-U g (hodgeGraphDifferential hc hT x)=(Ug g (e x)).val.2-U g (e x).val.2
  rw [he,hodgeGraphEquiv_apply]

end Bost.Lafforgue.Dirac
