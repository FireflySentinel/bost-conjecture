module

public import Bost.Amenable.HigsonKasparovDiracClasses
public import Bost.Amenable.HigsonKasparovDiracCycle
public import Bost.Amenable.HigsonKasparovProperConjugation

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Bost.KK.External Bost.Statement OAI.Pureness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G} {H : HilbertObj D}
  (F : CrossedLift P H.module) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P) (hF : ∀ a, Continuous fun g => F.map g a) (τ : ExtensionLift P H.module)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart H.module)

local notation "A" => P.obj.alg.carrier

local instance theoremOrderD : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance theoremStarOrderD : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def targetIso : (diracCycle F hD d hF τ hL).target.module.hilbert.V ≃ₗᵢ[ℂ] essential F hD :=
  letI := small_essential F hD d hF
  moduleIso (essentialEquivariant F hD d).hilbert

omit [T2Space G] in
theorem targetIso_right (b : D.alg.carrier)
    (x : (diracCycle F hD d hF τ hL).target.module.hilbert.V) :
    modelInclusion F hD (diracCycle F hD d hF τ hL).target.module.hilbert
        (targetIso F hD d hF τ hL)
        ((diracCycle F hD d hF τ hL).target.module.hilbert.right b x) =
      (stinespring F hD).right b (modelInclusion F hD
        (diracCycle F hD d hF τ hL).target.module.hilbert (targetIso F hD d hF τ hL) x) := by
  let := small_essential F hD d hF
  exact congrArg (inclusionE F hD)
    ((moduleIso (essentialEquivariant F hD d).hilbert).apply_symm_apply _)

omit [T2Space G] in
theorem targetIso_inner (x y : (diracCycle F hD d hF τ hL).target.module.hilbert.V) :
    (diracCycle F hD d hF τ hL).target.module.hilbert.inner x y =
      (stinespring F hD).inner
        (modelInclusion F hD (diracCycle F hD d hF τ hL).target.module.hilbert
          (targetIso F hD d hF τ hL) x)
        (modelInclusion F hD (diracCycle F hD d hF τ hL).target.module.hilbert
          (targetIso F hD d hF τ hL) y) := rfl

omit [T2Space G] in
theorem targetIso_act (g : G) (a : A)
    (y : (diracCycle F hD d hF τ hL).target.module.hilbert.V) (m : (stinespring F hD).V)
    (h : modelInclusion F hD (diracCycle F hD d hF τ hL).target.module.hilbert
      (targetIso F hD d hF τ hL) y = (rep F hD a).val m) :
    modelInclusion F hD (diracCycle F hD d hF τ hL).target.module.hilbert
        (targetIso F hD d hF τ hL) ((diracCycle F hD d hF τ hL).target.module.act g y) =
      (leftAdjointable F hD (move g ⟨1, a⟩)).val m := by
  let := small_essential F hD d hF
  have h1 : targetIso F hD d hF τ hL ((diracCycle F hD d hF τ hL).target.module.act g y) =
      translation F hD d g (targetIso F hD d hF τ hL y) :=
    (moduleIso (essentialEquivariant F hD d).hilbert).apply_symm_apply _
  exact (congrArg (essential F hD).subtypeL h1).trans
    (translation_rep F hD d g a m (targetIso F hD d hF τ hL y) h)

omit [T2Space G] in
theorem targetIso_product (a : A)
    (y : (diracCycle F hD d hF τ hL).target.module.hilbert.V) :
    targetIso F hD d hF τ hL (((diracCycle F hD d hF τ hL).product a).val y) =
      repValue F hD a (properOperator F hD d 1 (targetIso F hD d hF τ hL y)) := by
  let := small_essential F hD d hF
  have h1 (T : (essentialModule F hD).adjointable)
      (z : (diracCycle F hD d hF τ hL).target.module.hilbert.V) :
      targetIso F hD d hF τ hL ((diracShrink F hD d hF T).val z) =
        T.val (targetIso F hD d hF τ hL z) :=
    (moduleIso (essentialEquivariant F hD d).hilbert).apply_symm_apply _
  have h2 : ((diracCycle F hD d hF τ hL).product a).val y =
      (diracShrink F hD d hF (repM F hD d a)).val
        ((diracShrink F hD d hF (properM F hD d 1)).val y) := rfl
  rw [h2]
  refine (h1 (repM F hD d a) _).trans ?_
  exact congrArg (repM F hD d a).val (h1 (properM F hD d 1) y)

omit [T2Space G] in
theorem targetIso_star_product (a : A)
    (y : (diracCycle F hD d hF τ hL).target.module.hilbert.V) :
    targetIso F hD d hF τ hL ((star ((diracCycle F hD d hF τ hL).product a)).val y) =
      properOperator F hD d 1 (repValue F hD (star a) (targetIso F hD d hF τ hL y)) := by
  let := small_essential F hD d hF
  have h1 (T : (essentialModule F hD).adjointable)
      (z : (diracCycle F hD d hF τ hL).target.module.hilbert.V) :
      targetIso F hD d hF τ hL ((diracShrink F hD d hF T).val z) =
        T.val (targetIso F hD d hF τ hL z) :=
    (moduleIso (essentialEquivariant F hD d).hilbert).apply_symm_apply _
  have h2 : star ((diracCycle F hD d hF τ hL).product a) =
      diracShrink F hD d hF (properM F hD d 1) *
        diracShrink F hD d hF (repM F hD d (star a)) := by
    change star (diracRepresentation F hD d hF a * diracOperator F hD d hF) =
      diracOperator F hD d hF * diracRepresentation F hD d hF (star a)
    rw [star_mul, diracOperator_selfAdjoint, ← map_star (diracRepresentation F hD d hF)]
  rw [h2]
  refine (h1 (properM F hD d 1) _).trans ?_
  exact congrArg (properM F hD d 1).val (h1 (repM F hD d (star a)) y)

theorem oddEta_diracCycle
    (α : AsymptoticMorphism (suspensionAction P.obj.alg.action 1) H.compacts.alg.action)
    (u : QuasicentralUnit H.compacts.alg.action H.compactsInclusion (range (liftOperator τ)))
    (hα : ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
      H.compactsInclusion (α.map t (scalarCoefficientSection f a)) -
        cfc (extendZero cubeCoordinate f) (H.compactsInclusion (u.unit t)) * liftOperator τ a)
      atTop (𝓝 0)) :
    oddEta P.obj D (Quotient.mk (oddHomotopySetoid P.obj D) (diracCycle F hD d hF τ hL)) =
      Quotient.mk (moduleHomotopySetoid P.obj.susp D) ⟨H, α⟩ := by
  set c := diracCycle F hD d hF τ hL with hc
  have hp (a : A) (y : c.target.module.hilbert.V) :
      modelInclusion F hD c.target.module.hilbert (targetIso F hD d hF τ hL) ((c.product a).val y) =
        (rep F hD a * baseProjector F hD + leftSeries F hD d 1 a).val
          (modelInclusion F hD c.target.module.hilbert (targetIso F hD d hF τ hL) y) :=
    (congrArg (inclusionE F hD) (targetIso_product F hD d hF τ hL a y)).trans
      (inclusionE_rep_proper F hD d 1 a (targetIso F hD d hF τ hL y))
  have hps (a : A) (y : c.target.module.hilbert.V) :
      modelInclusion F hD c.target.module.hilbert (targetIso F hD d hF τ hL)
          ((star (c.product a)).val y) =
        (rep F hD (star a) * baseProjector F hD + rightSeries F hD d 1 (star a)).val
          (modelInclusion F hD c.target.module.hilbert (targetIso F hD d hF τ hL) y) :=
    (congrArg (inclusionE F hD) (targetIso_star_product F hD d hF τ hL a y)).trans
      (inclusionE_proper_rep F hD d 1 (star a) (targetIso F hD d hF τ hL y))
  obtain ⟨ψ, hψ⟩ := c.exists_isEta
  rw [oddEta_mk c ψ hψ]
  exact (classes_lift_eq_product F hD c (targetIso F hD d hF τ hL) τ d
    (targetIso_right F hD d hF τ hL) (targetIso_inner F hD d hF τ hL) hL
    (targetIso_act F hD d hF τ hL) hp hps α u hα ψ hψ).symm

end Bost.Amenable.HigsonKasparov.ProperExtension
