module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Bost.Analytic.SeparablePathCoefficients
public import Bost.Analytic.KasparovPathAction
public import Bost.KK.External.TensorDense
public import Bost.KK.External.TensorAlgebra
public import Bost.Analytic.SectionDensity

@[expose] public section

noncomputable section
open OAI.WeakPureInfiniteness Bost.Analytic TopologicalSpace
open scoped unitInterval


namespace Bost.KK.External

universe u v

variable {B N : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N]

def evalHom (t : I) : C(I,B) →⋆ₙₐ[ℂ] B where
  toFun f := f t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def tensorPathEval (t : I) : MinimalTensor C(I,B) N →⋆ₙₐ[ℂ] MinimalTensor B N :=
  minimalMapBoth (evalHom t) (NonUnitalStarAlgHom.id ℂ N)

def tensorPathEvalCLM (t : I) : MinimalTensor C(I,B) N →L[ℂ] MinimalTensor B N where
  toLinearMap :=
    { toFun := tensorPathEval t
      map_add' := map_add (tensorPathEval t)
      map_smul' := map_smul (tensorPathEval t) }
  cont := nonUnitalStarHom_continuous (tensorPathEval t)

theorem norm_tensorPathEvalCLM_le (t : I) : ‖tensorPathEvalCLM (B := B) (N := N) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖tensorPathEval t x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le (tensorPathEval t) x

@[simp] theorem tensorPathEval_elementary (t : I) (f : C(I,B)) (n : N) :
    tensorPathEval t (minimalElementary f n) = minimalElementary (f t) n :=
  minimalMapBoth_elementary (evalHom t) (NonUnitalStarAlgHom.id ℂ N) f n

theorem continuous_path_elementary (f : C(I,B)) (n : N) : Continuous fun t : I => (minimalElementary (f t) n : MinimalTensor B N) := by
  let J := (spatialBilinear B N).flip n
  have h := J.continuous.comp f.continuous
  have hh := h.subtype_mk (fun t => spatialElementary_mem (f t) n)
  exact hh

theorem continuous_tensorPathEval (z : MinimalTensor C(I,B) N) : Continuous fun t : I => tensorPathEval t z := by
  let F : I → (MinimalTensor C(I,B) N →L[ℂ] MinimalTensor B N) := tensorPathEvalCLM
  have hs : Dense (Submodule.span ℂ (Set.range fun p : C(I,B) × N => minimalElementary p.1 p.2) : Set (MinimalTensor C(I,B) N)) := dense_minimalElementary
  have hC : ∀ x ∈ Set.range (fun p : C(I,B) × N => minimalElementary p.1 p.2), Continuous fun t : I => F t x := by
    rintro _ ⟨⟨f,n⟩,rfl⟩
    have hp := (continuous_path_elementary f n).congr fun t => (tensorPathEval_elementary t f n).symm
    exact hp
  have hh := @ContinuousKasparovCycle.continuous_of_dense_bounded_span I (MinimalTensor C(I,B) N) (MinimalTensor B N)
    _ _ _ _ _ F 1 zero_le_one (norm_tensorPathEvalCLM_le (B := B) (N := N)) _ hs hC z
  exact hh

def tensorPathHom : MinimalTensor C(I,B) N →⋆ₙₐ[ℂ] C(I,MinimalTensor B N) where
  toFun z := ⟨fun t => tensorPathEval t z,continuous_tensorPathEval z⟩
  map_zero' := ContinuousMap.ext fun t => map_zero (tensorPathEval t)
  map_add' x y := ContinuousMap.ext fun t => map_add (tensorPathEval t) x y
  map_mul' x y := ContinuousMap.ext fun t => map_mul (tensorPathEval t) x y
  map_smul' r x := ContinuousMap.ext fun t => map_smul (tensorPathEval t) r x
  map_star' x := ContinuousMap.ext fun t => map_star (tensorPathEval t) x

@[simp] theorem tensorPathHom_apply (z : MinimalTensor C(I,B) N) (t : I) : tensorPathHom z t = tensorPathEval t z := rfl

theorem tensorPathHom_surjective : Function.Surjective (tensorPathHom (B := B) (N := N)) := by
  let S := Submodule.span ℂ (Set.range (fun p : B × N => minimalElementary p.1 p.2))
  let p : MinimalTensor C(I,B) N →+ C(I,MinimalTensor B N) :=
    { toFun := tensorPathHom
      map_zero' := map_zero tensorPathHom
      map_add' := map_add tensorPathHom }
  have hu : DenseRange (S.subtype : S → MinimalTensor B N) := by
    intro z
    have hS : (S : Set (MinimalTensor B N)) ⊆ Set.range (S.subtype : S → MinimalTensor B N) := fun x hx => ⟨⟨x,hx⟩,rfl⟩
    exact closure_mono hS (dense_minimalElementary z)
  have hSec (f : C(I,ℝ)) (w : MinimalTensor B N) (hw : w ∈ S) :
      ∃ z : MinimalTensor C(I,B) N, ∀ t, p z t = f t • w := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨b,n⟩,rfl⟩ := hw
      let q : C(I,B) := ⟨fun t => (f t : ℂ) • b,(Complex.continuous_ofReal.comp f.continuous).smul continuous_const⟩
      refine ⟨minimalElementary q n,fun t => ?_⟩
      change tensorPathEval t (minimalElementary q n) = f t • minimalElementary b n
      rw [tensorPathEval_elementary]
      apply Subtype.ext
      change spatialElementary ((f t : ℂ) • b) n = f t • spatialElementary b n
      rw [spatialElementary_smul_left]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (f t) (spatialElementary b n)).symm
    | zero => exact ⟨0,fun _ => by simp [p]⟩
    | add w w' _ _ h₁ h₂ =>
      obtain ⟨z,hz⟩ := h₁
      obtain ⟨z',hz'⟩ := h₂
      exact ⟨z+z',fun t => by rw [map_add,ContinuousMap.add_apply,hz,hz',smul_add]⟩
    | smul r w _ hw =>
      obtain ⟨z,hz⟩ := hw
      refine ⟨r • z,fun t => ?_⟩
      change tensorPathHom (r • z) t = f t • (r • w)
      rw [map_smul,ContinuousMap.smul_apply]
      change r • p z t = _
      rw [hz,smul_comm]
  have hDense := denseRange_of_elementarySections p S.subtype hu
    (fun f w => hSec f w.val w.property)
  have hclosed := nonUnitalStarHom_isClosed_range (tensorPathHom (B := B) (N := N))
  intro z
  exact closure_minimal (by intro x hx; exact hx) hclosed (hDense z)

variable [SeparableSpace B] [SeparableSpace N]
local instance pathMapSep : SeparableSpace C(I,B) := separableSpace_pathCoefficients

variable {G : Type v} [Group G] [TopologicalSpace G]
  (β : IsometricAction ℂ G B) (ν : IsometricAction ℂ G N) [β.PreservesStar] [ν.PreservesStar]

omit [TopologicalSpace G] in
omit [SeparableSpace B] [SeparableSpace N] in
theorem tensorPathEval_equivariant (t : I) (g : G) (z : MinimalTensor C(I,B) N) :
    tensorPathEval t (minimalAction (sectionAction (J := I) β) ν g z) = minimalAction β ν g (tensorPathEval t z) := by
  have h₁ := minimalMapBoth_comp (actionHom (sectionAction (J := I) β) g) (actionHom ν g) (evalHom t) (NonUnitalStarAlgHom.id ℂ N)
  have h₂ := minimalMapBoth_comp (evalHom t) (NonUnitalStarAlgHom.id ℂ N) (actionHom β g) (actionHom ν g)
  have he : (evalHom t).comp (actionHom (sectionAction (J := I) β) g) = (actionHom β g).comp (evalHom t) := rfl
  have hn : (NonUnitalStarAlgHom.id ℂ N).comp (actionHom ν g) = (actionHom ν g).comp (NonUnitalStarAlgHom.id ℂ N) := rfl
  change ((minimalMapBoth (evalHom t) (NonUnitalStarAlgHom.id ℂ N)).comp (minimalMapBoth (actionHom (sectionAction (J := I) β) g) (actionHom ν g))) z =
    ((minimalMapBoth (actionHom β g) (actionHom ν g)).comp (minimalMapBoth (evalHom t) (NonUnitalStarAlgHom.id ℂ N))) z
  rw [← h₁,← h₂,he,hn]

omit [TopologicalSpace G] [SeparableSpace B] [SeparableSpace N] in
theorem tensorPathHom_equivariant (g : G) (z : MinimalTensor C(I,B) N) :
    tensorPathHom (minimalAction (sectionAction (J := I) β) ν g z) =
      sectionAction (J := I) (minimalAction β ν) g (tensorPathHom z) :=
  ContinuousMap.ext fun t => tensorPathEval_equivariant β ν t g z

end Bost.KK.External
