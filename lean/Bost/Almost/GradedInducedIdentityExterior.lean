module

public import Bost.Almost.GradedInducedIdentityBase
public import Bost.KK.External.ExteriorHomomorphism

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped BoundedContinuousFunction

namespace Bost.Lafforgue.Dirac

universe u

theorem intertwine_of_dense_span {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NonUnitalCStarAlgebra A]
    (T : H ≃ₗᵢ[ℂ] A) (J : H →ₗᵢ[ℂ] H) (g : A →⋆ₙₐ[ℂ] A) (s : Set H) (hs : Dense (Submodule.span ℂ s : Set H))
    (h : ∀ x ∈ s, T (J x) = g (T x)) (x : H) : T (J x) = g (T x) := by
  refine closure_minimal (t := {y | T (J y) = g (T y)}) ?_
    (isClosed_eq (T.continuous.comp J.continuous) ((nonUnitalStarHom_continuous g).comp T.continuous)) (hs x)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp only [Set.mem_ofPred_eq,map_zero]
  | add a b _ _ ha hb => simp only [Set.mem_ofPred_eq,map_add] at ha hb ⊢; rw [ha,hb]
  | smul r a _ ha => simp only [Set.mem_ofPred_eq,map_smul] at ha ⊢; rw [ha]

section StandardGrade

variable {G B N L : Type} [Group G] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L]
  {M : HilbertModule.{0,0,0} ℂ B} (e : TensorModel.ModuleEmbedding (N := N) (L₀ := L) M) (f : M.V →L[ℂ] B)
  (hf : Function.Surjective f) (hi : ∀ x y, star (f x) * f y = M.inner x y)
  {ν : IsometricAction ℂ G N} (κ : CoefficientGrading ν)

include hf hi in
theorem standardTensorIso_grade (x : (TensorModel.hilb e).V) :
    TensorModel.standardTensorIso e f hf hi (TensorModel.gradeVector κ e x) =
      minimalTensorGrade κ B (TensorModel.standardTensorIso e f hf hi x) := by
  refine intertwine_of_dense_span (TensorModel.standardTensorIso e f hf hi) (TensorModel.gradeVector κ e)
    (minimalTensorGrade κ B) _ (TensorModel.dense_tmul_span e) ?_ x
  rintro _ ⟨⟨b,n⟩,rfl⟩
  change TensorModel.standardTensorIso e f hf hi (TensorModel.gradeVector κ e (TensorModel.tmul e b n)) =
    minimalTensorGrade κ B (TensorModel.standardTensorIso e f hf hi (TensorModel.tmul e b n))
  rw [TensorModel.gradeVector_tmul,TensorModel.standardTensorIso_tmul,TensorModel.standardTensorIso_tmul,
    minimalTensorGrade_elementary]

theorem tensorHilbert_subsingleton {L : Type} [NonUnitalCStarAlgebra L] {M : HilbertModule.{0,0,0} ℂ B}
    (e : TensorModel.ModuleEmbedding (N := N) (L₀ := L) M) [Subsingleton M.V] : Subsingleton (TensorModel.hilb e).V := by
  have h : ContinuousLinearMap.id ℂ (TensorModel.hilb e).V = 0 := by
    apply TensorModel.ext_tmul e
    intro x n
    change TensorModel.tmul e x n = 0
    rw [Subsingleton.elim x 0,← TensorModel.tmulCLM_apply]
    exact DFunLike.congr_fun (map_zero (TensorModel.tmulCLM e)) n
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩

end StandardGrade

section ExteriorUnit

variable {G B N : Type} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]
  [SeparableSpace B] [SeparableSpace N] {α β : IsometricAction ℂ G B} [α.PreservesStar] [β.PreservesStar]
  (c : ContinuousKasparovCycle.{0,0,0,0,0} α β) (ν : IsometricAction ℂ G N) [ν.PreservesStar] [ν.StronglyContinuous]

theorem tensorExterior_grading_of_one {L₀ : Type} [NonUnitalCStarAlgebra L₀]
    {e : TensorModel.ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : TensorModel.OperatorEmbedding e)
    {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : TensorModel.EquivariantEmbedding e δ)
    (h : c.grading = 1) : (TensorModel.exterior c o ν equiv).grading = 1 :=
  Subtype.ext (ContinuousLinearMap.ext fun x =>
    (congrArg (fun T : c.E.hilbert.adjointable => (TensorModel.amp o T).val x) h).trans
      (DFunLike.congr_fun (congrArg Subtype.val (map_one (TensorModel.amp o))) x))

theorem tensorExterior_operator_of_zero {L₀ : Type} [NonUnitalCStarAlgebra L₀]
    {e : TensorModel.ModuleEmbedding (N := N) (L₀ := L₀) c.E.hilbert} (o : TensorModel.OperatorEmbedding e)
    {δ : IsometricAction ℂ G L₀} [δ.PreservesStar] (equiv : TensorModel.EquivariantEmbedding e δ)
    (h : c.operator = 0) : (TensorModel.exterior c o ν equiv).operator = 0 :=
  Subtype.ext (ContinuousLinearMap.ext fun x =>
    (congrArg (fun T : c.E.hilbert.adjointable => (TensorModel.amp o T).val x) h).trans
      (DFunLike.congr_fun (congrArg Subtype.val (map_zero (TensorModel.amp o))) x))

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exterior_grading_of_one (h : c.grading = 1) : (ContinuousKasparovCycle.exterior c ν).grading = 1 :=
  tensorExterior_grading_of_one c ν _ _ h

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exterior_operator_of_zero (h : c.operator = 0) : (ContinuousKasparovCycle.exterior c ν).operator = 0 :=
  tensorExterior_operator_of_zero c ν _ _ h

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exterior_grade_standard [β.StronglyContinuous] (κ : CoefficientGrading ν) (f : c.E.hilbert.V →L[ℂ] B)
    (hf : Function.Surjective f) (hi : ∀ x y, star (f x) * f y = c.E.hilbert.inner x y)
    (x : (ContinuousKasparovCycle.exterior c ν).E.hilbert.V) :
    TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi ((exteriorTransport ν κ c).J x) =
      minimalTensorGrade κ B (TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi x) :=
  standardTensorIso_grade (Linking.embedding (N := N) c.E.hilbert) f hf hi κ x

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exterior_standard_inner [β.StronglyContinuous] (f : c.E.hilbert.V →L[ℂ] B)
    (hf : Function.Surjective f) (hi : ∀ x y, star (f x) * f y = c.E.hilbert.inner x y)
    (x y : (ContinuousKasparovCycle.exterior c ν).E.hilbert.V) :
    star (TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi x) * TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi y = (ContinuousKasparovCycle.exterior c ν).E.hilbert.inner x y :=
  TensorModel.standardTensorIso_inner (Linking.embedding (N := N) c.E.hilbert) f hf hi x y

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exterior_standard_right [β.StronglyContinuous] (f : c.E.hilbert.V →L[ℂ] B)
    (hf : Function.Surjective f) (hi : ∀ x y, star (f x) * f y = c.E.hilbert.inner x y)
    (x : (ContinuousKasparovCycle.exterior c ν).E.hilbert.V) (b : MinimalTensor B N) :
    TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi ((ContinuousKasparovCycle.exterior c ν).E.hilbert.right b x) = TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi x * b :=
  KasparovCycle.homomorphismWitness_right
    (U := (TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi).toLinearIsometry.toContinuousLinearMap)
    (c := (ContinuousKasparovCycle.exterior c ν).toKasparovCycle)
    (TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi).surjective (exterior_standard_inner c ν f hf hi) b x

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exterior_standard_act [β.StronglyContinuous] (f : c.E.hilbert.V →L[ℂ] B)
    (hf : Function.Surjective f) (hi : ∀ x y, star (f x) * f y = c.E.hilbert.inner x y)
    (ha : ∀ g x, f (c.E.act g x) = β g (f x)) (g : G) (x : (ContinuousKasparovCycle.exterior c ν).E.hilbert.V) :
    TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi ((ContinuousKasparovCycle.exterior c ν).E.act g x) = minimalAction β ν g (TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi x) :=
  TensorModel.exteriorHomAction c ν (Linking.equivariantEmbedding (N := N) c.E) f hf hi ha g x

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar in
theorem exterior_standard_representation (f : c.E.hilbert.V →L[ℂ] B)
    (hf : Function.Surjective f) (hi : ∀ x y, star (f x) * f y = c.E.hilbert.inner x y)
    (hr : ∀ a x, f (c.representation a x) = a * f x) (a : MinimalTensor B N)
    (x : (ContinuousKasparovCycle.exterior c ν).E.hilbert.V) :
    TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi ((ContinuousKasparovCycle.exterior c ν).representation a x) = a * TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi x :=
  (TensorModel.exteriorHomRep c (Linking.operatorEmbedding (N := N) c.E.hilbert)
    (NonUnitalStarAlgHom.id ℂ B) f hf hi hr a x).trans
    (congrArg (fun φ : MinimalTensor B N →⋆ₙₐ[ℂ] MinimalTensor B N =>
      φ a * TensorModel.standardTensorIso (Linking.embedding (N := N) c.E.hilbert) f hf hi x)
      (minimalMapBoth_id (A := B) (D := N)))

end ExteriorUnit

end Bost.Lafforgue.Dirac
