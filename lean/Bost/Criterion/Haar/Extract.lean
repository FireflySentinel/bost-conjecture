module

public import Bost.Criterion.Haar.Entry

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open Universal ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact (E)

local notation "H₁" => {z : V.H // ‖z‖ = 1}
local notation "T" => tmul (𝕜 := 𝕜) B V.H

local notation "C" => (fun z : {v : V.H // ‖v‖ = 1} => create (pointV V z) X)
local notation "D" => (fun z : {v : V.H // ‖v‖ = 1} => annihilate (pointV V z) X)

variable (i j : {v : V.H // ‖v‖ = 1})

theorem left_isometry : Isometry (selfLeft (𝕜 := 𝕜) («B» := B)) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  apply le_antisymm
  · exact opNorm_le_bound _ (norm_nonneg _) (norm_mul_le a)
  · by_cases ha : a = 0
    · simp [ha]
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr ha)).mp
    have h := (selfLeft (𝕜 := 𝕜) a).le_opNorm (star a)
    rwa [selfLeft_apply, CStarRing.norm_self_mul_star, norm_star] at h

def compressOp : ((M).V →L[𝕜] (M).V) →L[𝕜] (B →L[𝕜] B) :=
  (compL 𝕜 B (M).V B ((D) i)).comp ((compL 𝕜 B (M).V (M).V).flip ((C) j))

theorem compressOp_apply (R : (M).V →L[𝕜] (M).V) (a : B) :
    compressOp V X i j R a = (D) i (R ((C) j a)) := rfl

theorem compressOp_rankOne (x y : (M).V) :
    compressOp V X i j ((M).rankOne x y) = selfLeft ((D) i x * star ((D) j y)) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [compressOp_apply, (M).rankOne_apply, point_right, point_inner, selfLeft_apply, mul_assoc]

theorem compressOp_range (a : K) : ∃ b : B, selfLeft b = compressOp V X i j a.val.val := by
  let W := (ContinuousLinearMap.mul 𝕜 B).toLinearMap.range
  have hw : IsClosed (W : Set (B →L[𝕜] B)) := (left_isometry X).isClosedEmbedding.isClosed_range
  have hs : Submodule.span 𝕜 (Set.range fun p : (M).V × (M).V => (M).rankOne p.1 p.2) ≤
      W.comap (compressOp V X i j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change compressOp V X i j ((M).rankOne x y) ∈ W
    rw [compressOp_rankOne]
    exact ⟨_,rfl⟩
  exact closure_minimal (fun z hz => hs hz) (hw.preimage (compressOp V X i j).continuous) a.property

def readEntry (a : K) : B := Classical.choose (compressOp_range V X i j a)

theorem selfLeft_readEntry (a : K) :
    selfLeft (readEntry V X i j a) = compressOp V X i j a.val.val :=
  Classical.choose_spec (compressOp_range V X i j a)

theorem readEntry_apply (a : K) (b : B) :
    readEntry V X i j a * b = (D) i (a.val.val ((C) j b)) :=
  congrArg (fun r : B →L[𝕜] B => r b) (selfLeft_readEntry V X i j a)


def fromEmbedding {𝕜 U W Z : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [NormedAddCommGroup W]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 U] [NormedSpace 𝕜 W] [NormedSpace 𝕜 Z]
    (e : W →L[𝕜] Z) (he : Isometry e) (f : U →L[𝕜] Z) (g : U → W) (hg : ∀ a, e (g a) = f a) :
    U →L[𝕜] W where
  toFun := g
  map_add' a b := he.injective (by rw [map_add,hg,hg,hg,map_add])
  map_smul' r a := he.injective (by simp only [RingHom.id_apply, map_smul,hg])
  cont := he.isEmbedding.continuous_iff.mpr (by rw [show e ∘ g = f from funext hg]; exact f.continuous)

def compressCompact : K →L[𝕜] (B →L[𝕜] B) where
  toFun a := compressOp V X i j a.val.val
  map_add' a b := map_add (compressOp V X i j) a.val.val b.val.val
  map_smul' r a := map_smul (compressOp V X i j) r a.val.val
  cont := (compressOp V X i j).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

def extractEntry : K →L[𝕜] B :=
  fromEmbedding (ContinuousLinearMap.mul 𝕜 B) (left_isometry X)
    (compressCompact V X i j) (readEntry V X i j) (selfLeft_readEntry V X i j)

end Bost.Criterion.Haar
