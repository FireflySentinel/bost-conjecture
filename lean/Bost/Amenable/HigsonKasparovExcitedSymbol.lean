module

public import Bost.Amenable.HigsonKasparovExcitedScale
public import Bost.Amenable.HigsonKasparovExcitedContinuity
public import Bost.Amenable.HigsonKasparovExcitedCompact

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace unitInterval

namespace Bost.Amenable.HigsonKasparov

open FockSpace ContinuousField

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)

local notation "N" => OriginNormal H

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem conj_secondQuantization_vacuum {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] (U : K ≃ₗᵢ[ℝ] K') :
    (secondQuantizationEquiv U).conjStarAlgEquiv
        (rankOne ℂ (FockSpace.vacuum (H := K)) FockSpace.vacuum) =
      rankOne ℂ (FockSpace.vacuum (H := K')) FockSpace.vacuum := by
  refine ContinuousLinearMap.ext fun w => ?_
  set V := secondQuantizationEquiv U
  have hv : V FockSpace.vacuum = FockSpace.vacuum := secondQuantization_vacuum U
  change V (⟪FockSpace.vacuum, V.symm w⟫_ℂ • FockSpace.vacuum) =
    ⟪FockSpace.vacuum, w⟫_ℂ • FockSpace.vacuum
  rw [map_smul, hv, ← V.inner_map_map, V.apply_symm_apply, hv]

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPoint_mul_vacuum (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    excitedPoint h l s g x *
      rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum = 0 := by
  by_cases hl : 0 < (l : ℝ)
  · rw [excitedPoint_of_pos h hl, mul_assoc, sub_mul, one_mul,
      (isStarProjection_rankOne_self FockSpace.norm_vacuum).isIdempotentElem.eq, sub_self,
      mul_zero]
  · rw [excitedPoint_of_not_pos h hl, zero_mul]

omit [TopologicalSpace.SeparableSpace H] in
theorem vacuum_mul_excitedPoint (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum * excitedPoint h l s g x = 0 := by
  by_cases hl : 0 < (l : ℝ)
  swap
  · rw [excitedPoint_of_not_pos h hl, mul_zero]
  rw [excitedPoint_of_pos h hl, ← mul_assoc]
  have hv := ((normalWeight h (affineOriginStage H)).perturb
    (Real.sqrt s / l) s).oddTransform_isVacuum
  have e : rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum *
      ((normalWeight h (affineOriginStage H)).perturb
        (Real.sqrt s / l) s).oddTransform.fieldHom g x =
      g x • rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum :=
    OddTransform.rankOne_mul_fieldAt hv x g
  rw [e, smul_mul_assoc, mul_sub, mul_one,
    (isStarProjection_rankOne_self FockSpace.norm_vacuum).isIdempotentElem.eq, sub_self,
    smul_zero]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] in
theorem isCompactOperator_conj_add_smul {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (V : E ≃ₗᵢ[ℂ] F) (a b : E →L[ℂ] E) (ha : IsCompactOperator a)
    (hb : IsCompactOperator b) (c : ℂ) :
    IsCompactOperator (V.conjStarAlgEquiv (a + c • b)) := by
  have h : IsCompactOperator (a + c • b) := by
    rw [FunLike.coe_add, FunLike.coe_smul]
    exact ha.add (hb.smul c)
  exact (h.comp_clm V.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
    V.toLinearIsometry.toContinuousLinearMap

def excitedSymbol (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) : Fock H →L[ℂ] Fock H :=
  (secondQuantizationEquiv originNormalIso).conjStarAlgEquiv
    (excitedPoint h l s g x + g x • rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum)

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedSymbol_add (l : I) (s : OpenTime) (g g' : C₀(ℝ, ℂ)) (x : ℝ) :
    excitedSymbol h l s (g + g') x = excitedSymbol h l s g x + excitedSymbol h l s g' x := by
  have e : excitedPoint h l s (g + g') x + (g + g') x •
        rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum =
      (excitedPoint h l s g x + g x • rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum) +
        (excitedPoint h l s g' x +
          g' x • rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum) := by
    have e₁ : excitedPoint h l s (g + g') = excitedPoint h l s g + excitedPoint h l s g' :=
      map_add (excitedPoint h l s) g g'
    rw [e₁, ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.add_apply, add_smul]
    exact add_add_add_comm _ _ _ _
  unfold excitedSymbol
  rw [e, map_add]

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedSymbol_smul (l : I) (s : OpenTime) (c : ℂ) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    excitedSymbol h l s (c • g) x = c • excitedSymbol h l s g x := by
  have e : excitedPoint h l s (c • g) x + (c • g) x •
        rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum =
      c • (excitedPoint h l s g x +
        g x • rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum) := by
    have e₁ : excitedPoint h l s (c • g) = c • excitedPoint h l s g :=
      map_smul (excitedPoint h l s) c g
    rw [e₁, ZeroAtInftyContinuousMap.smul_apply, ZeroAtInftyContinuousMap.smul_apply, smul_add,
      smul_assoc]
  unfold excitedSymbol
  rw [e, map_smul]

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedSymbol_star (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    excitedSymbol h l s (star g) x = star (excitedSymbol h l s g x) := by
  have e : excitedPoint h l s (star g) x + (star g) x •
        rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum =
      star (excitedPoint h l s g x +
        g x • rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum) := by
    have e₁ : excitedPoint h l s (star g) = star (excitedPoint h l s g) :=
      map_star (excitedPoint h l s) g
    rw [e₁, ZeroAtInftyContinuousMap.star_apply, ZeroAtInftyContinuousMap.star_apply, star_add,
      star_smul, (isStarProjection_rankOne_self FockSpace.norm_vacuum).isSelfAdjoint.star_eq]
  unfold excitedSymbol
  rw [e, map_star]

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedSymbol_mul (l : I) (s : OpenTime) (g g' : C₀(ℝ, ℂ)) (x : ℝ) :
    excitedSymbol h l s (g * g') x = excitedSymbol h l s g x * excitedSymbol h l s g' x := by
  have e : excitedPoint h l s (g * g') x + (g * g') x •
        rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum =
      (excitedPoint h l s g x + g x • rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum) *
        (excitedPoint h l s g' x +
          g' x • rankOne ℂ (FockSpace.vacuum (H := N)) FockSpace.vacuum) := by
    have e₁ : excitedPoint h l s (g * g') = excitedPoint h l s g * excitedPoint h l s g' :=
      map_mul (excitedPoint h l s) g g'
    rw [e₁, ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.mul_apply, add_mul,
      mul_add, mul_add, mul_smul_comm, excitedPoint_mul_vacuum, smul_zero, add_zero,
      smul_mul_assoc, vacuum_mul_excitedPoint, smul_zero, zero_add, smul_mul_smul_comm,
      (isStarProjection_rankOne_self FockSpace.norm_vacuum).isIdempotentElem.eq]
  unfold excitedSymbol
  rw [e, map_mul]

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_excitedSymbol_le_add (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    ‖excitedSymbol h l s g x‖ ≤ ‖excitedPoint h l s g x‖ + ‖g x‖ := by
  rw [excitedSymbol, StarAlgEquiv.norm_map]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, norm_rankOne, FockSpace.norm_vacuum, mul_one, mul_one]

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_excitedSymbol_le (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    ‖excitedSymbol h l s g x‖ ≤ 2 * ‖g‖ := by
  refine (norm_excitedSymbol_le_add h l s g x).trans ?_
  rw [two_mul]
  refine add_le_add (norm_excitedPoint_le h l s g x) ?_
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact g.toBCF.norm_coe_le_norm x

omit [TopologicalSpace.SeparableSpace H] in
theorem compact_excitedSymbol (l : I) (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    IsCompactOperator (excitedSymbol h l s g x) :=
  isCompactOperator_conj_add_smul (secondQuantizationEquiv originNormalIso)
    (excitedPoint h l s g x)
    (rankOne ℂ (FockSpace.vacuum (H := N)) (FockSpace.vacuum (H := N)))
    (compact_excitedPoint h l s g x) (TensorHilbert.isCompactOperator_rankOne _ _) (g x)

omit [TopologicalSpace.SeparableSpace H] in
theorem continuous_excitedSymbol (g : C₀(ℝ, ℂ)) :
    Continuous fun p : I × OpenTime × ℝ => excitedSymbol h p.1 p.2.1 g p.2.2 := by
  have hc : Continuous (secondQuantizationEquiv
      (originNormalIso (H := H))).conjStarAlgEquiv :=
    (AddMonoidHomClass.isometry_of_norm
      (secondQuantizationEquiv (originNormalIso (H := H))).conjStarAlgEquiv
      fun T => StarAlgEquiv.norm_map _ T).continuous
  exact hc.comp ((continuous_excitedPoint h g).add
    ((g.continuous.comp (continuous_snd.comp continuous_snd)).smul continuous_const))

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedSymbol_one (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    excitedSymbol h 1 s g x =
      fiberHom h (affineOriginStage H) (openTime s) (originElement g) x := by
  rw [fiberHom_originElement, excitedSymbol]
  refine congrArg _ ?_
  have h1 : (0 : ℝ) < ((1 : I) : ℝ) := by
    rw [Set.Icc.coe_one]
    exact one_pos
  have e : Real.sqrt (s : ℝ) / ((1 : I) : ℝ) = Real.sqrt s := by
    rw [Set.Icc.coe_one, div_one]
  rw [excitedPoint_of_pos h h1, e]
  exact (OddTransform.fieldHom_eq_excitedHom_add
    ((normalWeight h (affineOriginStage H)).perturb (Real.sqrt s) s).oddTransform_isVacuum
    FockSpace.norm_vacuum g x).symm

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedSymbol_zero (s : OpenTime) (g : C₀(ℝ, ℂ)) (x : ℝ) :
    excitedSymbol h 0 s g x = g x • rankOne ℂ (FockSpace.vacuum (H := H)) FockSpace.vacuum := by
  rw [excitedSymbol, excitedPoint_zero, zero_add, map_smul, conj_secondQuantization_vacuum]

end Bost.Amenable.HigsonKasparov
