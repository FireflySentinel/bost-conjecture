module

public import Bost.Almost.GraphInterpolationCompact
public import Bost.Almost.GraphInterpolationCore

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped unitInterval

namespace Bost.Lafforgue.Dirac

section Rep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q : Type*} [Group Q]

def linearRepEquiv (U : Q →* (E →L[ℂ] E)) (g : Q) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.equivOfInverse (U g) (U g⁻¹)
    (fun x => by change (U g⁻¹*U g) x=x; rw [← map_mul,inv_mul_cancel,map_one,_root_.one_apply_eq_self])
    (fun x => by change (U g*U g⁻¹) x=x; rw [← map_mul,mul_inv_cancel,map_one,_root_.one_apply_eq_self])

def linearRepEquivHom (U : Q →* (E →L[ℂ] E)) : Q →* (E ≃L[ℂ] E) where
  toFun := linearRepEquiv U
  map_one' := ContinuousLinearEquiv.ext (funext fun x => by change U 1 x=x; rw [map_one,_root_.one_apply_eq_self])
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun x => by change U (g*h) x=(U g*U h) x; rw [map_mul])

@[simp] theorem linearRepEquivHom_apply (U : Q →* (E →L[ℂ] E)) (g : Q) (x : E) :
    U g x = linearRepEquivHom U g x := rfl

end Rep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : Type*} [Group Q] [TopologicalSpace Q]
  (P : E →L[ℂ] E) (hP : 0 ≤ P) (hI : Function.Injective P) (U V : Q →* (E →L[ℂ] E))
  (hUV : ∀ g, P*V g=U g*P)

include hP hI hUV in
def graphInterpolationRepresentation (t : I) : Q →* (E ≃L[ℂ] E) :=
  linearRepEquivHom (graphActionInterpMonoidHom P hP U V hUV hI t)

omit [TopologicalSpace Q] in
include hP in
theorem graphActionInterp_norm (t : I) (g : Q) : ‖graphActionInterp P U V t g‖ ≤ 2*‖U g‖+‖V g‖ := by
  unfold graphActionInterp
  refine (norm_add_le _ _).trans ?_
  have h : ‖graphWeightRatio P t*(V g-U g)‖ ≤ ‖V g‖+‖U g‖ := ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (graphWeightRatio_norm P hP t))).trans (norm_sub_le _ _)
  linarith

include hP hI in
theorem graphActionInterp_continuous (hU : ∀ x : E, Continuous fun g => U g x)
    (hK : ∀ g, IsCompactOperator (V g-U g)) (hKC : Continuous fun g => V g-U g) (x : E) :
    Continuous fun z : I × Q => graphActionInterp P U V z.1 z.2 x := by
  have hc := graphWeightRatio_mul_compact_family_continuous P hP hI (fun g => V g-U g) hK hKC
  exact ((hU x).comp continuous_snd).add (hc.clm_apply continuous_const)

omit [TopologicalSpace Q] in
include hP hI hUV in
theorem graphInterpolationRepresentation_core (t : I) (g : Q) (x : E) :
    graphInterpolationRepresentation P hP hI U V hUV t g (graphCoreEmbed P t x)=
      graphCoreEmbed P t (linearRepEquivHom V g x) :=
  congrArg (fun T : E →L[ℂ] E => T x) (graphCoreEmbed_action P hP U V hUV hI t g)

end Bost.Lafforgue.Dirac
