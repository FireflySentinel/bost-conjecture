module

public import Bost.KK.RealTensor.StableData
public import Bost.KK.RealTensor.StableFull

@[expose] public noncomputable section

namespace Bost.KK.RealTensor

open Analytic Statement Criterion.Universal

universe u

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {X : Obj.{u} ℝ PUnit.{1}} (D : CornerData X)

def compactCoefficient : (CornerCompact D).alg.carrier →⋆ₙₐ[ℝ] D.E.hilbert.adjointable where
  toFun k := (show compact D.E from k).val
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem compactCoefficient_corner (b : X.alg.carrier) :
    compactCoefficient D (D.corner.toHom b) = CornerData.cornerAdj D b := rfl

theorem corner_compression_surj (k : (CornerCompact D).alg.carrier) : ∃ b,
    D.corner.toHom b = cornerLeft D (star (cornerLeft D (star k))) := by
  obtain ⟨b, hb⟩ := compression_mem_corner D (show compact D.E from k).val
    (show compact D.E from k).property
  refine ⟨b, cornerCompact_ext D (hb.trans ?_)⟩
  change _ = CornerData.cornerProjection D *
    star (CornerData.cornerProjection D * star (show compact D.E from k).val)
  rw [star_mul, star_star, CornerData.cornerProjection_star, mul_assoc]

theorem corner_compact_dense (Z : Submodule ℝ (CornerCompact D).alg.carrier)
    (hZ : IsClosed (Z : Set (CornerCompact D).alg.carrier))
    (h : ∀ k l, star (cornerLeft D (star k)) * cornerLeft D l ∈ Z)
    (m : (CornerCompact D).alg.carrier) : m ∈ Z := by
  let e : (CornerCompact D).alg.carrier →ₗ[ℝ] D.E.hilbert.adjointable :=
    LinearMap.ofClass (compactCoefficient D)
  let W : Submodule ℝ D.E.hilbert.adjointable := Z.map e
  have hW : IsClosed (W : Set D.E.hilbert.adjointable) := by
    have hc : IsClosed {T : D.E.hilbert.adjointable | T.val ∈ D.E.hilbert.compactOperators} :=
      D.E.hilbert.isClosed_compactOperators.preimage continuous_subtype_val
    exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ hZ
  have hd := dense_compact_sandwich D W hW (fun k l hk hl => by
    let k' : (CornerCompact D).alg.carrier := (⟨k, hk⟩ : compact D.E)
    let l' : (CornerCompact D).alg.carrier := (⟨l, hl⟩ : compact D.E)
    refine ⟨star (cornerLeft D (star k')) * cornerLeft D l', h k' l', ?_⟩
    change star (CornerData.cornerProjection D * star k) *
      (CornerData.cornerProjection D * l) = k * CornerData.cornerProjection D * l
    rw [star_mul, star_star, CornerData.cornerProjection_star, mul_assoc, mul_assoc,
      ← mul_assoc (CornerData.cornerProjection D), CornerData.cornerProjection_square])
  obtain ⟨n, hn, he⟩ := hd (show compact D.E from m).val (show compact D.E from m).property
  have hnm : n = m := cornerCompact_ext D he
  exact hnm ▸ hn

end Bost.KK.RealTensor
