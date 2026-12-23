module

public import Bost.Analytic.GradedHomotopyTransport
public import Bost.KK.External.GradedExteriorPathData
public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public noncomputable section

open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace
open scoped unitInterval

namespace Bost.KK.External

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

section GradeEval

variable {G : Type*} [Group G] {B C N L L' : Type u}
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra N]
  [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra L'] [SeparableSpace N]
  {M : HilbertModule.{0,u,u} ℂ B} {K : HilbertModule.{0,u,u} ℂ C}
  (e : TensorModel.ModuleEmbedding (N := N) (L₀ := L) M)
  (e' : TensorModel.ModuleEmbedding (N := N) (L₀ := L') K)
  {ν : IsometricAction ℂ G N} (κ : CoefficientGrading ν)
  (q : B →⋆ₙₐ[ℂ] C) (f : M.V →L[ℂ] K.V)
  (hi : ∀ x y, K.inner (f x) (f y) = q (M.inner x y))

local notation "FF" => TensorModel.exteriorEvaluation e e' f

omit [SeparableSpace N] in
include hi in
private theorem exteriorEval_gradeVector (x : (TensorModel.hilb e).V) :
    FF (TensorModel.gradeVector κ e x) = TensorModel.gradeVector κ e' (FF x) := by
  let J := (TensorModel.gradeVector κ e).toContinuousLinearMap
  let J' := (TensorModel.gradeVector κ e').toContinuousLinearMap
  have h : (FF).comp J = J'.comp FF := by
    apply TensorModel.ext_tmul e
    intro y n
    change FF (TensorModel.gradeVector κ e (TensorModel.tmul e y n)) =
      TensorModel.gradeVector κ e' (FF (TensorModel.tmul e y n))
    rw [TensorModel.gradeVector_tmul,TensorModel.exteriorEvaluation_tmul e e' q f hi,
      TensorModel.exteriorEvaluation_tmul e e' q f hi,TensorModel.gradeVector_tmul]
  exact DFunLike.congr_fun h x

end GradeEval

section QuotientGradeEval

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [SeparableSpace B] [SeparableSpace C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  (p : ContinuousKasparovCycle.{_,0,_,_,u} α β) (c : ContinuousKasparovCycle.{_,0,_,_,u} α γ)
  (κA : CoefficientGrading α) (κB : CoefficientGrading β) (κC : CoefficientGrading γ)
  (jP : GradingTransport p κA κB) (jC : GradingTransport c κA κC)
  (q : B →⋆ₙₐ[ℂ] C(I,C)) (hq : Function.Surjective q)
  (he : ∀ g b, q (β g b) = sectionAction γ g (q b))
  (hgrade : ∀ b, q (κB.grade b) = (κC.sectionGrading (J := I)).grade (q b))
  (t : I) (d : CoefficientQuotient.FibreData p c q t)

local instance gradeEvalPathOrder : PartialOrder C(I,C) := CStarAlgebra.spectralOrder _
local instance gradeEvalPathStarOrder : StarOrderedRing C(I,C) := CStarAlgebra.spectralOrderedRing _
local instance gradeEvalPathSep : SeparableSpace C(I,C) := separableSpace_pathCoefficients

local notation "QQ" => CoefficientQuotient.quotientCycle q hq he p
local notation "EVAL" => CoefficientQuotient.fibreEvaluation p c q hq he t d
local notation "JQ" => CoefficientQuotient.quotientGradingTransport p κA κB (κC.sectionGrading (J := I)) jP q hq he hgrade

omit [SeparableSpace C] in
include hgrade in
theorem quotientEvaluation_transport (hd : ∀ x, d.map (jP.J x) = jC.J (d.map x))
    (x : (QQ).E.hilbert.V) :
    (EVAL).map ((JQ).J x) = jC.J ((EVAL).map x) := by
  let M := p.E.hilbert
  let ev := CoefficientQuotient.evaluation M q hq
  let F := (EVAL).map
  refine (CoefficientQuotient.dense_evaluation M q hq).induction_on x
    (isClosed_eq (F.continuous.comp (JQ).J.continuous) (jC.J.continuous.comp F.continuous)) fun y => ?_
  change F ((JQ).J (ev y)) = jC.J (F (ev y))
  rw [CoefficientQuotient.quotientGradingTransport_eval]
  change CoefficientQuotient.fibreMap p c q hq he t d (ev (jP.J y)) =
    jC.J (CoefficientQuotient.fibreMap p c q hq he t d (ev y))
  rw [CoefficientQuotient.fibreMap_apply,CoefficientQuotient.fibreMap_apply]
  exact hd y

end QuotientGradeEval

section GradedPath

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar] (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  (κ : CoefficientGrading ν)

local instance gradedExteriorEvaluationSep : SeparableSpace C(I,B) := separableSpace_pathCoefficients
local notation "PathCoeff" => C(I,MinimalTensor B N)
local instance gradedExteriorEvaluationCoeffSep : SeparableSpace (PathCoeff) := separableSpace_pathCoefficients
local instance gradedExteriorEvaluationOrder : PartialOrder (PathCoeff) := CStarAlgebra.spectralOrder _
local instance gradedExteriorEvaluationStarOrder : StarOrderedRing (PathCoeff) := CStarAlgebra.spectralOrderedRing _
local notation "κA" => minimalCoefficientGrading κ α
local notation "κB" => minimalCoefficientGrading κ β
local notation "κP" => minimalCoefficientGrading κ (sectionAction (J := I) β)
local notation "κQ" => CoefficientGrading.sectionGrading (J := I) (minimalCoefficientGrading κ β)
local notation "qPath" => tensorPathHom (B := B) (N := N)
local notation "hPath" => tensorPathHom_surjective (B := B) (N := N)
local notation "hEquiv" => tensorPathHom_equivariant β ν

variable (c : ContinuousKasparovCycle.{v,0,u,u,u} α β)
variable (p : ContinuousKasparovCycle.{v,0,u,u,u} α (sectionAction (J := I) β))

local notation "P₁" => p.exterior ν
local notation "jP" => TensorModel.exteriorGradingTransport p (Linking.operatorEmbedding (N := N) p.E.hilbert) ν
    (Linking.equivariantEmbedding (N := N) p.E) κ

variable (t : I) (ev : KasparovFiberEvaluation p.toKasparovCycle t c.toKasparovCycle)

local notation "eP" => Linking.embedding (N := N) p.E.hilbert
local notation "eC" => Linking.embedding (N := N) c.E.hilbert

local notation "Q₁" => exteriorPath ν p
local notation "E₁" => exteriorFibreEvaluation ν p t ev


theorem exteriorFibreEvaluation_transport (x : (Q₁).E.hilbert.V) :
    (E₁).map ((exteriorPathTransport ν κ p).J x) = (exteriorTransport ν κ c).J ((E₁).map x) := by
  have h := quotientEvaluation_transport (P₁) (c.exterior ν) (κA) (κP) (κB) (jP)
    (exteriorTransport ν κ c) qPath hPath hEquiv (tensorPathHom_grade ν κ (β := β)) t
    (TensorModel.exteriorFibreData ν p (Linking.operatorEmbedding (N := N) p.E.hilbert)
      (Linking.equivariantEmbedding (N := N) p.E) (Linking.operatorEmbedding (N := N) c.E.hilbert)
      (Linking.equivariantEmbedding (N := N) c.E) t ev)
    (exteriorEval_gradeVector (eP) (eC) κ (evalHom t) ev.map ev.inner) x
  exact h

def gradedExteriorFibreEvaluation : GradedFiberEvaluation (gradedExteriorPath ν κ p) t (gradedExterior ν κ c) :=
  GradingTransport.fiberEvaluation (κA) (κB) (exteriorPathTransport ν κ p) (exteriorTransport ν κ c) t
    (E₁) (exteriorFibreEvaluation_transport ν κ c p t ev)

def gradedExteriorHomotopy {c d : ContinuousKasparovCycle.{v,0,u,u,u} α β} (h : ContinuousKasparovHomotopy c d) :
    GradedKasparovHomotopy (gradedExterior ν κ c) (gradedExterior ν κ d) where
  pathCycle := gradedExteriorPath ν κ h.pathCycle
  start := gradedExteriorFibreEvaluation ν κ c h.pathCycle 0 h.start
  finish := gradedExteriorFibreEvaluation ν κ d h.pathCycle 1 h.finish

theorem gradedExterior_classRel {c d : ContinuousKasparovCycle.{v,0,u,u,u} α β}
    (h : (Quotient.mk (continuousKasparovHomotopySetoid α β) c : ContinuousKasparovHomotopyClasses α β) = Quotient.mk _ d) :
    GradedClassRel (gradedExterior ν κ c) (gradedExterior ν κ d) := by
  have hr := Quotient.exact h
  clear h
  change Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d)) c d at hr
  induction hr with
  | rel c d h => exact Relation.EqvGen.rel _ _ ⟨gradedExteriorHomotopy ν κ h.some⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end GradedPath

end Bost.KK.External
