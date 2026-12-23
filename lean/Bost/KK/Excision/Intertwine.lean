module

public import Bost.KK.Excision.Embedding
public import Bost.KK.Excision.Homotopy

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped ZeroAtInfty CStarAlgebra Matrix.Norms.L2Operator

namespace Bost.KK.Excision.SemiSplit

open Analytic Statement Criterion Criterion.Universal BottMatrix BottClifford BottTensor Family

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {J A Q : Obj.{u} ℂ G}
  {i : EquivHom J A} {p : EquivHom A Q} (E : SemiSplit i p)

local notation "H" => EuclideanSpace ℂ (Fin 2 × Fin 8)
local notation "M₀" => selfHilbertModule (𝕜 := ℂ) (B := J.alg.carrier)
local notation "L₁" => HilbertTensor.hilb (𝕜 := ℂ) M₀ H
local notation "L₂" => HilbertTensor.hilb (𝕜 := ℂ) E.dilation.hilbert H

local instance intertwineOrder : PartialOrder J.alg.carrier := CStarAlgebra.spectralOrder _
local instance intertwineStarOrder : StarOrderedRing J.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance intertwineCStar : Fact (IsCStar ℂ J.alg.carrier) := ⟨J.admissible.2.1⟩
local instance : (selfEquivariantModule J.alg.action).StronglyContinuous :=
  ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := J.alg.action) x⟩
local instance intertwineStarRing₁ : StarRing (L₁).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _
local instance intertwineStarRing₂ : StarRing (L₂).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable _

theorem cliffLinear_vectorA (x : openCube 8) :
    cliffLinear ℂ ((arcFrame 1).w x) =
      (scale x : ℂ) • ((clampFirst x : ℂ) • C ℂ 0 + cliffLinear ℂ (tail x)) := by
  have h : (vectorA x).ofLp = scale x • (clampFirst x • coordinate 0 + tail x) := by
    change scale x • Function.update (point x) 0 (clampFirst x) = _
    refine congrArg (scale x • ·) (funext fun k => ?_)
    by_cases hk : k = 0
    · rw [hk, Function.update_self, Pi.add_apply, Pi.smul_apply, tail_zero, add_zero,
        coordinate, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Function.update_of_ne hk, Pi.add_apply, Pi.smul_apply, coordinate,
        Pi.single_eq_of_ne hk, smul_zero, zero_add, tail, Function.update_of_ne hk]
  rw [arcFrame_one, h, cliffLinear_smul, cliffLinear_add, cliffLinear_smul]
  rfl

theorem diagonalTotal_embedding (x : openCube 8) (y : (L₁).V) :
    (E.diagonalTotal x).val (E.embedding y) =
      E.embedding ((frameAt J (arcFrame 1) x).val y) := by
  have h1 : E.unit₀.val (E.embedding y) = E.embedding ((BottCycle.matrixAmp J (C ℂ 0)).val y) :=
    (E.embedding_matrix _ y).symm
  have h2 : (E.clifford x).val (E.embedding y) =
      E.embedding ((BottCycle.matrixAmp J (cliffLinear ℂ (tail x))).val y) :=
    (E.embedding_matrix _ y).symm
  have h3 : (frameAt J (arcFrame 1) x).val y = (scale x : ℂ) •
      ((clampFirst x : ℂ) • (BottCycle.matrixAmp J (C ℂ 0)).val y +
        (BottCycle.matrixAmp J (cliffLinear ℂ (tail x))).val y) := by
    have h : frameAt J (arcFrame 1) x = (scale x : ℂ) •
        ((clampFirst x : ℂ) • BottCycle.matrixAmp J (C ℂ 0) +
          BottCycle.matrixAmp J (cliffLinear ℂ (tail x))) := by
      rw [frameAt, cliffLinear_vectorA, map_smul, map_add, map_smul]
    exact congrArg (fun T : (L₁).adjointable => T.val y) h
  change (scale x : ℂ) • ((coeff E.dilation (E.blockSymm (clampFirst x))).val
      (E.unit₀.val (E.embedding y)) + (E.clifford x).val (E.embedding y)) =
    E.embedding ((frameAt J (arcFrame 1) x).val y)
  rw [h1, h2, embedding_block, h3, map_smul, map_add, map_smul]

def embeddingField : C₀(openCube 8, (L₁).V) →L[ℂ] C₀(openCube 8, (L₂).V) :=
  Suspension.constField E.embedding

def rangeEmbedding : (L₁).V →ₗᵢ[ℂ] (L₂).V where
  toLinearMap := E.embedding.toLinearMap
  norm_map' x := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    change ‖E.embedding x‖ ^ 2 = ‖x‖ ^ 2
    rw [← (L₂).inner_norm, E.embedding_inner, (L₁).inner_norm]

theorem exists_embeddingField (a : J.alg.carrier) (y : C₀(openCube 8, (L₂).V)) :
    ∃ z : C₀(openCube 8, (L₁).V), ∀ x,
      E.embedding (z x) = (coeff E.dilation (E.idealRep a)).val (y x) := by
  let e := E.rangeEmbedding.equivRange
  have hm (x : openCube 8) : (coeff E.dilation (E.idealRep a)).val (y x) ∈
      LinearMap.range E.rangeEmbedding.toLinearMap := E.embedding_range_rep a (y x)
  let f : openCube 8 → (L₁).V := fun x => e.symm ⟨_, hm x⟩
  have hf (x) : E.embedding (f x) = (coeff E.dilation (E.idealRep a)).val (y x) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hm x⟩)
  have hc : Continuous f := e.symm.continuous.comp
    (((coeff E.dilation (E.idealRep a)).val.continuous.comp y.continuous).subtype_mk hm)
  have h0 : Filter.Tendsto f (Filter.cocompact (openCube 8)) (nhds 0) := by
    have h : Filter.Tendsto (fun x => (coeff E.dilation (E.idealRep a)).val (y x))
        (Filter.cocompact (openCube 8)) (nhds 0) := by
      have h1 := ((coeff E.dilation (E.idealRep a)).val.continuous.tendsto 0).comp
        (ZeroAtInftyContinuousMapClass.zero_at_infty y)
      rw [map_zero] at h1
      exact h1
    refine squeeze_zero_norm (a := fun x => ‖(coeff E.dilation (E.idealRep a)).val (y x)‖)
      (fun x => ?_) (by simpa using h.norm)
    rw [← hf]
    exact (E.rangeEmbedding.norm_map (f x)).ge
  exact ⟨⟨⟨f, hc⟩, h0⟩, hf⟩

end Bost.KK.Excision.SemiSplit
