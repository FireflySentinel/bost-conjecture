module

public import Bost.KK.External.TensorAlgebra
public import Bost.Analytic.HilbertModuleDirectSum
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

noncomputable section
open OAI.WeakPureInfiniteness Bost.Analytic ContinuousLinearMap TopologicalSpace

namespace Bost.KK.External

universe u

variable {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

def unitizeRepresentation (π : SpatialRepresentation A D) :
    SpatialRepresentation (Unitization ℂ A) (Unitization ℂ D) where
  left := π.left
  right := π.right
  leftRep := (Unitization.starLift π.leftRep).toNonUnitalStarAlgHom
  rightRep := (Unitization.starLift π.rightRep).toNonUnitalStarAlgHom

theorem unitizeRepresentation_precomp (π : SpatialRepresentation A D) :
    precompBoth (unitizeRepresentation π) (Unitization.inrNonUnitalStarAlgHom ℂ A)
      (Unitization.inrNonUnitalStarAlgHom ℂ D) = π := by
  obtain ⟨L,R,p,q⟩ := π
  have hp : (Unitization.starLift p).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A) = p :=
    Unitization.starLift.symm_apply_apply p
  have hq : (Unitization.starLift q).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ D) = q :=
    Unitization.starLift.symm_apply_apply q
  change SpatialRepresentation.mk L R
    ((Unitization.starLift p).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A))
    ((Unitization.starLift q).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ D)) =
    SpatialRepresentation.mk L R p q
  rw [hp,hq]

def unitizedEmbedding : MinimalTensor A D →⋆ₙₐ[ℂ] MinimalTensor (Unitization ℂ A) (Unitization ℂ D) :=
  minimalMapBoth (Unitization.inrNonUnitalStarAlgHom ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ D)

theorem norm_unitizedEmbedding (z : MinimalTensor A D) : ‖unitizedEmbedding z‖ = ‖z‖ := by
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le unitizedEmbedding z)
  change ‖z.val‖ ≤ ‖(unitizedEmbedding z).val‖
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro π
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (unitizedEmbedding z).val (unitizeRepresentation π)
  change ‖(minimalMapBoth (Unitization.inrNonUnitalStarAlgHom ℂ A)
    (Unitization.inrNonUnitalStarAlgHom ℂ D) z).val (unitizeRepresentation π)‖ ≤ _ at h
  have he := congrArg (fun ρ : SpatialRepresentation A D => ‖z.val ρ‖) (unitizeRepresentation_precomp π)
  rw [minimalMapBoth_component] at h
  exact he.symm.trans_le h

def unitizedEmbeddingLin : MinimalTensor A D →ₗ[ℂ] MinimalTensor (Unitization ℂ A) (Unitization ℂ D) where
  toFun := unitizedEmbedding
  map_add' := map_add unitizedEmbedding
  map_smul' := map_smul unitizedEmbedding

def unitizedIso : MinimalTensor A D ≃ₗᵢ[ℂ] LinearMap.range
    (unitizedEmbeddingLin (A := A) (D := D)) :=
  (⟨(unitizedEmbeddingLin (A := A) (D := D)),
    norm_unitizedEmbedding⟩ : MinimalTensor A D →ₗᵢ[ℂ]
      MinimalTensor (Unitization ℂ A) (Unitization ℂ D)).equivRange

abbrev unitizedRange := LinearMap.range
  (unitizedEmbeddingLin (A := A) (D := D))

theorem isClosed_unitizedRange : IsClosed (unitizedRange (A := A) (D := D) :
    Set (MinimalTensor (Unitization ℂ A) (Unitization ℂ D))) := by
  exact nonUnitalStarHom_isClosed_range (unitizedEmbedding (A := A) (D := D))

theorem unitizedEmbedding_mul_left (a : Unitization ℂ A) (b : A) (d : D) :
    minimalElementary a 1 * unitizedEmbedding (minimalElementary b d) =
      minimalElementary (a * b : Unitization ℂ A) (d : Unitization ℂ D) := by
  apply Subtype.ext
  change spatialElementary a 1 * spatialElementary (b : Unitization ℂ A) (d : Unitization ℂ D) =
    spatialElementary (a * b : Unitization ℂ A) (d : Unitization ℂ D)
  simpa only [one_mul] using (spatialElementary_mul a (b : Unitization ℂ A) 1 (d : Unitization ℂ D)).symm

theorem unitizedLeft_mem (a : Unitization ℂ A) (z : MinimalTensor A D) :
    minimalElementary a 1 * unitizedEmbedding z ∈ unitizedRange (A := A) (D := D) := by
  let W := unitizedRange (A := A) (D := D)
  have hclosed := isClosed_unitizedRange (A := A) (D := D)
  have hc : IsClosed {x : MinimalTensor A D | minimalElementary a 1 * unitizedEmbedding x ∈ W} :=
    hclosed.preimage (continuous_const.mul (nonUnitalStarHom_continuous unitizedEmbedding))
  have hs : (Submodule.span ℂ (Set.range fun p : A × D => minimalElementary p.1 p.2) : Set (MinimalTensor A D))
      ⊆ {x | minimalElementary a 1 * unitizedEmbedding x ∈ W} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨b,d⟩,rfl⟩ := hx
      change minimalElementary a 1 * unitizedEmbedding (minimalElementary b d) ∈ W
      rw [unitizedEmbedding_mul_left]
      change ∃ x : MinimalTensor A D, unitizedEmbedding x = _
      refine ⟨minimalElementary (a.fst • b + a.snd * b) d, ?_⟩
      rw [unitizedEmbedding, minimalMapBoth_elementary]
      change minimalElementary ((a.fst • b + a.snd * b : A) : Unitization ℂ A) (d : Unitization ℂ D) = _
      have he : ((a.fst • b + a.snd * b : A) : Unitization ℂ A) = a * (b : Unitization ℂ A) := by
        apply Unitization.ext <;> simp
      rw [he]
    | zero => change minimalElementary a 1 * unitizedEmbedding 0 ∈ W; rw [map_zero,mul_zero]; exact W.zero_mem
    | add x y _ _ hx hy =>
      change minimalElementary a 1 * unitizedEmbedding (x+y) ∈ W
      rw [map_add,mul_add]; exact W.add_mem hx hy
    | smul r x _ hx =>
      change minimalElementary a 1 * unitizedEmbedding (r • x) ∈ W
      rw [map_smul,mul_smul_comm]; exact W.smul_mem r hx
  exact closure_minimal hs hc (dense_minimalElementary z)

def unitizedLeft (a : Unitization ℂ A) : MinimalTensor A D →L[ℂ] MinimalTensor A D :=
  (unitizedIso (A := A) (D := D)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.mul ℂ _ (minimalElementary a 1)).comp
      ((unitizedEmbeddingLin (A := A) (D := D)).mkContinuous 1
        (fun z => by rw [one_mul]; exact (norm_unitizedEmbedding z).le))).codRestrict
      unitizedRange (unitizedLeft_mem a))

theorem unitizedLeft_spec (a : Unitization ℂ A) (z : MinimalTensor A D) :
    unitizedEmbedding (unitizedLeft a z) = minimalElementary a 1 * unitizedEmbedding z :=
  congrArg Subtype.val ((unitizedIso (A := A) (D := D)).apply_symm_apply
    ⟨_,unitizedLeft_mem a z⟩)

theorem unitizedEmbedding_mul_right (a : Unitization ℂ D) (b : A) (d : D) :
    minimalElementary 1 a * unitizedEmbedding (minimalElementary b d) =
      minimalElementary (b : Unitization ℂ A) (a * d : Unitization ℂ D) := by
  apply Subtype.ext
  change spatialElementary 1 a * spatialElementary (b : Unitization ℂ A) (d : Unitization ℂ D) =
    spatialElementary (b : Unitization ℂ A) (a * d : Unitization ℂ D)
  simpa only [one_mul] using (spatialElementary_mul (1 : Unitization ℂ A) (b : Unitization ℂ A) a (d : Unitization ℂ D)).symm

theorem unitizedRight_mem (a : Unitization ℂ D) (z : MinimalTensor A D) :
    minimalElementary 1 a * unitizedEmbedding z ∈ unitizedRange (A := A) (D := D) := by
  let W := unitizedRange (A := A) (D := D)
  have hclosed := isClosed_unitizedRange (A := A) (D := D)
  have hc : IsClosed {x : MinimalTensor A D | minimalElementary 1 a * unitizedEmbedding x ∈ W} :=
    hclosed.preimage (continuous_const.mul (nonUnitalStarHom_continuous unitizedEmbedding))
  have hs : (Submodule.span ℂ (Set.range fun p : A × D => minimalElementary p.1 p.2) : Set (MinimalTensor A D))
      ⊆ {x | minimalElementary 1 a * unitizedEmbedding x ∈ W} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨b,d⟩,rfl⟩ := hx
      change minimalElementary 1 a * unitizedEmbedding (minimalElementary b d) ∈ W
      rw [unitizedEmbedding_mul_right]
      change ∃ x : MinimalTensor A D, unitizedEmbedding x = _
      refine ⟨minimalElementary b (a.fst • d + a.snd * d), ?_⟩
      rw [unitizedEmbedding, minimalMapBoth_elementary]
      change minimalElementary (b : Unitization ℂ A) ((a.fst • d + a.snd * d : D) : Unitization ℂ D) = _
      have he : ((a.fst • d + a.snd * d : D) : Unitization ℂ D) = a * (d : Unitization ℂ D) := by
        apply Unitization.ext <;> simp
      rw [he]
    | zero => change minimalElementary 1 a * unitizedEmbedding 0 ∈ W; rw [map_zero,mul_zero]; exact W.zero_mem
    | add x y _ _ hx hy =>
      change minimalElementary 1 a * unitizedEmbedding (x+y) ∈ W
      rw [map_add,mul_add]; exact W.add_mem hx hy
    | smul r x _ hx =>
      change minimalElementary 1 a * unitizedEmbedding (r • x) ∈ W
      rw [map_smul,mul_smul_comm]; exact W.smul_mem r hx
  exact closure_minimal hs hc (dense_minimalElementary z)

def unitizedRight (a : Unitization ℂ D) : MinimalTensor A D →L[ℂ] MinimalTensor A D :=
  (unitizedIso (A := A) (D := D)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.mul ℂ _ (minimalElementary 1 a)).comp
      ((unitizedEmbeddingLin (A := A) (D := D)).mkContinuous 1
        (fun z => by rw [one_mul]; exact (norm_unitizedEmbedding z).le))).codRestrict
      unitizedRange (unitizedRight_mem a))

theorem unitizedRight_spec (a : Unitization ℂ D) (z : MinimalTensor A D) :
    unitizedEmbedding (unitizedRight a z) = minimalElementary 1 a * unitizedEmbedding z :=
  congrArg Subtype.val ((unitizedIso (A := A) (D := D)).apply_symm_apply
    ⟨_,unitizedRight_mem a z⟩)

theorem unitizedEmbedding_injective : Function.Injective (unitizedEmbedding (A := A) (D := D)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply norm_eq_zero.mp
  rw [← norm_unitizedEmbedding x, hx, norm_zero]

theorem unitizedLeft_elementary (a : Unitization ℂ A) (b : A) (d : D) :
    unitizedLeft a (minimalElementary b d) = minimalElementary (a.fst • b + a.snd*b) d := by
  apply unitizedEmbedding_injective
  rw [unitizedLeft_spec,unitizedEmbedding_mul_left,unitizedEmbedding,minimalMapBoth_elementary]
  change minimalElementary (a*(b : Unitization ℂ A)) (d : Unitization ℂ D) =
    minimalElementary ((a.fst • b + a.snd*b : A) : Unitization ℂ A) (d : Unitization ℂ D)
  congr 1
  apply Unitization.ext <;> simp

theorem unitizedRight_elementary (a : Unitization ℂ D) (b : A) (d : D) :
    unitizedRight a (minimalElementary b d) = minimalElementary b (a.fst • d + a.snd*d) := by
  apply unitizedEmbedding_injective
  rw [unitizedRight_spec,unitizedEmbedding_mul_right,unitizedEmbedding,minimalMapBoth_elementary]
  change minimalElementary (b : Unitization ℂ A) (a*(d : Unitization ℂ D)) =
    minimalElementary (b : Unitization ℂ A) ((a.fst • d + a.snd*d : D) : Unitization ℂ D)
  congr 1
  apply Unitization.ext <;> simp

theorem norm_unitizedLeft_le (a : Unitization ℂ A) : ‖unitizedLeft a (D := D)‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [← norm_unitizedEmbedding (unitizedLeft a x),unitizedLeft_spec]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_unitizedEmbedding]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_spatialElementary_le a (1 : Unitization ℂ D)).trans_eq (by rw [norm_one,mul_one])

theorem norm_unitizedRight_le (a : Unitization ℂ D) : ‖unitizedRight a (A := A)‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [← norm_unitizedEmbedding (unitizedRight a x),unitizedRight_spec]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_unitizedEmbedding]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_spatialElementary_le (1 : Unitization ℂ A) a).trans_eq (by rw [norm_one,one_mul])

end Bost.KK.External
