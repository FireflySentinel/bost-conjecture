module

public import Bost.KK.External.ExteriorCycle
public import Bost.KK.External.TensorFibreMap
public import Bost.KK.External.PathMap
public import Bost.KK.External.QuotientFibre
public import Bost.KK.External.TensorDense

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.External.TensorModel

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {A B N L L' : Type u}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra L']
  [SeparableSpace B] [SeparableSpace N] {α : IsometricAction ℂ G A} [α.PreservesStar]
  {β : IsometricAction ℂ G B} [β.PreservesStar] (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]
  (p : ContinuousKasparovCycle.{v,0,u,u,u} α (sectionAction (J := I) β))
  {e : ModuleEmbedding (N := N) (L₀ := L) p.E.hilbert} (o : OperatorEmbedding e)
  {δ : IsometricAction ℂ G L} [δ.PreservesStar] (s : EquivariantEmbedding e δ)

local instance exteriorFibreDataSep : SeparableSpace C(I,B) := separableSpace_pathCoefficients
local notation "PathCoeff" => C(I,MinimalTensor B N)
local instance exteriorPathCoeffSep : SeparableSpace (PathCoeff) := separableSpace_pathCoefficients
local notation "DomainCoeff" => MinimalTensor C(I,B) N
local instance exteriorPathOrder : PartialOrder (PathCoeff) := CStarAlgebra.spectralOrder _
local instance exteriorPathStarOrder : StarOrderedRing (PathCoeff) := CStarAlgebra.spectralOrderedRing _


local notation "P₁" => exterior p o ν s
local notation "qPath" => tensorPathHom (B := B) (N := N)
local notation "hPath" => tensorPathHom_surjective (B := B) (N := N)
local notation "hEquiv" => tensorPathHom_equivariant β ν

variable {c : ContinuousKasparovCycle.{v,0,u,u,u} α β}
  {e' : ModuleEmbedding (N := N) (L₀ := L') c.E.hilbert} (o' : OperatorEmbedding e')
  {δ' : IsometricAction ℂ G L'} [δ'.PreservesStar] (s' : EquivariantEmbedding e' δ') (t : I)
  (ev : KasparovFiberEvaluation p.toKasparovCycle t c.toKasparovCycle)

local notation "C₂" => exterior c o' ν s'
local notation "F" => exteriorEvaluation e e' ev.map
local notation "qT" => tensorPathEval (B := B) (N := N) t

theorem exteriorEval_inner (x y : (P₁).E.hilbert.V) :
    (C₂).E.hilbert.inner (F x) (F y) = qT ((P₁).E.hilbert.inner x y) :=
  exteriorEvaluation_inner e e' (evalHom t) ev.map ev.inner x y

omit [SeparableSpace B] [SeparableSpace N] [α.PreservesStar] [β.PreservesStar] in
theorem exteriorEval_dense : DenseRange F :=
  exteriorEvaluation_dense e e' (evalHom t) ev.map ev.inner ev.dense

theorem exteriorEval_right (x : (P₁).E.hilbert.V) (b : DomainCoeff) :
    F ((P₁).E.hilbert.right b x) = (C₂).E.hilbert.right (qT b) (F x) :=
  exteriorEvaluation_right e e' (evalHom t) ev.map ev.inner ev.right x b

theorem exteriorEval_action (g : G) (x : (P₁).E.hilbert.V) : F ((P₁).E.act g x) = (C₂).E.act g (F x) := by
  have h : (F).comp ((P₁).E.act g).toLinearIsometry.toContinuousLinearMap = ((C₂).E.act g).toLinearIsometry.toContinuousLinearMap.comp F := by
    apply ext_tmul e
    intro y n
    change F (act ν s g (tmul e y n)) = act ν s' g (F (tmul e y n))
    rw [act_tmul,exteriorEvaluation_tmul e e' (evalHom t) ev.map ev.inner,
      exteriorEvaluation_tmul e e' (evalHom t) ev.map ev.inner,act_tmul,ev.action]
  exact DFunLike.congr_fun h x

theorem exteriorEval_grading (x : (P₁).E.hilbert.V) : F ((P₁).grading.val x) = (C₂).grading.val (F x) :=
  exteriorEvaluation_amp e e' (evalHom t) ev.map ev.inner o o' p.grading c.grading ev.grading x

theorem exteriorEval_operator (x : (P₁).E.hilbert.V) : F ((P₁).operator.val x) = (C₂).operator.val (F x) :=
  exteriorEvaluation_amp e e' (evalHom t) ev.map ev.inner o o' p.operator c.operator ev.operator x

theorem exteriorEval_representation (a : MinimalTensor A N) (x : (P₁).E.hilbert.V) :
    F ((P₁).representation a x) = (C₂).representation a (F x) := by
  let Δ : MinimalTensor A N →L[ℂ] ((C₂).E.hilbert.V) := (F).comp ((exteriorRepCLM p o).flip x) - ((exteriorRepCLM c o').flip (F x))
  have hbot : IsClosed ((⊥ : Submodule ℂ ((C₂).E.hilbert.V)) : Set ((C₂).E.hilbert.V)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({0} : Set ((C₂).E.hilbert.V)))
  have h (b : A) (n : N) : Δ (minimalElementary b n) ∈ (⊥ : Submodule ℂ ((C₂).E.hilbert.V)) := by
    change F ((exteriorRep p o) (minimalElementary b n) x) - (exteriorRep c o') (minimalElementary b n) (F x) = 0
    apply sub_eq_zero.mpr
    have h₁ := exteriorRep_elementary p o b n
    have h₂ := exteriorRep_elementary c o' b n
    have hop := exteriorEvaluation_amp e e' (evalHom t) ev.map ev.inner o o'
      (p.toKasparovCycle.adjointableRepresentation b) (c.toKasparovCycle.adjointableRepresentation b)
      (ev.representation b) ((lmul e n).val x)
    have hmul := exteriorEvaluation_lmul e e' (evalHom t) ev.map ev.inner n x
    have h₃ := congrArg (fun y => (amp o' (c.toKasparovCycle.adjointableRepresentation b)).val y) hmul
    exact (congrArg (fun S : (hilb e).V →L[ℂ] (hilb e).V => F (S x)) h₁).trans
      (hop.trans (h₃.trans (congrArg (fun S : (hilb e').V →L[ℂ] (hilb e').V => S (F x)) h₂).symm))
  exact sub_eq_zero.mp (ContinuousKasparovCycle.tensorLinear_mem_of_elementary Δ _ hbot h a)

def exteriorFibreData : CoefficientQuotient.FibreData (P₁) (C₂) qPath t where
  map := F
  dense := exteriorEval_dense p (e := e) (e' := e') t ev
  right := exteriorEval_right ν p o s o' s' t ev
  inner := exteriorEval_inner ν p o s o' s' t ev
  action := exteriorEval_action ν p o s o' s' t ev
  grading := exteriorEval_grading ν p o s o' s' t ev
  representation := exteriorEval_representation ν p o s o' s' t ev
  operator := exteriorEval_operator ν p o s o' s' t ev

end Bost.KK.External.TensorModel
