module

public import Bost.Amenable.Asymptotic.CalkinFamily
public import Bost.Amenable.Asymptotic.CentralUnit

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

local notation "T" => Set.Ici (1 : ℝ)

variable {E : Type*} [CStarAlgebra E] {h p q : E} {k : T → E} (F : PairFamily h p q k)
  {X : Type*} [TopologicalSpace X] (e : X → ℝ) (he : IsOpenEmbedding e)

namespace PairFamily

def symbol (f : C₀(X, ℂ)) : contFns (trivialUnitAction C(I, E)) :=
  have : IsStarNormal F.weightElement :=
    (show IsSelfAdjoint F.weightElement from Subtype.ext
      (BoundedContinuousFunction.ext F.isSelfAdjoint_segmentWeight)).isStarNormal
  unitCalculus (trivialUnitAction C(I, E)) e he F.weightElement f * constElement (p * q)

theorem symbol_val (f : C₀(X, ℂ)) (t : T) : (F.symbol e he f).val t =
    cfc (extendZero e f) (segmentWeight h k t) * ContinuousMap.const I (p * q) := by
  have : IsStarNormal F.weightElement :=
    (show IsSelfAdjoint F.weightElement from Subtype.ext
      (BoundedContinuousFunction.ext F.isSelfAdjoint_segmentWeight)).isStarNormal
  have : IsStarNormal (F.weightElement.val t) := (F.isSelfAdjoint_segmentWeight t).isStarNormal
  change (unitCalculus (trivialUnitAction C(I, E)) e he F.weightElement f).val t * _ = _
  rw [unitCalculus_val]
  rfl

variable (he0 : (0 : ℝ) ∉ range e) (he1 : (1 : ℝ) ∉ range e)

include he0 in
omit he in
theorem extendZero_at_zero (f : C₀(X, ℂ)) : extendZero e f 0 = 0 := by
  change Function.extend e f 0 (0 : ℂ).re = 0
  exact extend_eq_zero e f he0

include he1 in
omit he in
theorem extendZero_at_one (f : C₀(X, ℂ)) : extendZero e f 1 = 0 := by
  change Function.extend e f 0 (1 : ℂ).re = 0
  exact extend_eq_zero e f he1

theorem quotient_symbol (f : C₀(X, ℂ)) :
    (vanishing (trivialUnitAction C(I, E))).quotientStarHom (F.symbol e he f) =
      cfc (extendZero e f) ((vanishing (trivialUnitAction C(I, E))).quotientStarHom
        F.weightElement) *
        ((vanishing (trivialUnitAction C(I, E))).quotientStarHom (constElement p) *
          (vanishing (trivialUnitAction C(I, E))).quotientStarHom (constElement q)) := by
  set J := vanishing (trivialUnitAction C(I, E)) with hJ
  have hsa : IsSelfAdjoint F.weightElement :=
    Subtype.ext (BoundedContinuousFunction.ext F.isSelfAdjoint_segmentWeight)
  have : IsStarNormal F.weightElement := hsa.isStarNormal
  have : IsStarNormal (J.quotientStarHom F.weightElement) :=
    (hsa.map J.quotientStarHom).isStarNormal
  have e1 : J.quotientStarHom (cfc (extendZero e f) F.weightElement) =
      cfc (extendZero e f) (J.quotientStarHom F.weightElement) :=
    StarAlgHom.map_cfc (S := ℂ) J.quotientStarHom (extendZero e f) F.weightElement
      (continuous_extendZero e he f).continuousOn J.quotientStarHom_continuous inferInstance
      inferInstance
  have e2 : constElement (p * q) = constElement p * constElement q :=
    Subtype.ext (BoundedContinuousFunction.ext fun t => rfl)
  change J.quotientStarHom (cfc (extendZero e f) F.weightElement * constElement (p * q)) = _
  rw [map_mul, e1, e2, map_mul]

theorem tendsto_of_quotient_eq (X Y : contFns (trivialUnitAction C(I, E)))
    (hXY : (vanishing (trivialUnitAction C(I, E))).quotientStarHom X =
      (vanishing (trivialUnitAction C(I, E))).quotientStarHom Y) :
    Tendsto (fun t => X.val t - Y.val t) atTop (𝓝 0) := by
  have h := (vanishing (trivialUnitAction C(I, E))).quotientStarHom_eq_zero.mp
    (show (vanishing (trivialUnitAction C(I, E))).quotientStarHom (X - Y) = 0 by
      rw [map_sub, hXY, sub_self])
  exact (mem_vanishing _ (X - Y)).mp h

include he0 he1

theorem tendsto_symbol_mul (f g : C₀(X, ℂ)) :
    Tendsto (fun t => (F.symbol e he (f * g)).val t -
      (F.symbol e he f).val t * (F.symbol e he g).val t) atTop (𝓝 0) := by
  refine tendsto_of_quotient_eq (F.symbol e he (f * g))
    (F.symbol e he f * F.symbol e he g) ?_
  rw [map_mul, F.quotient_symbol, F.quotient_symbol, F.quotient_symbol,
    F.projectionPair_quotient.cfc_mul_product _ _ (continuous_extendZero e he f)
      (continuous_extendZero e he g) (extendZero_at_zero e he0 f)
      (extendZero_at_one e he1 f)]
  have h : extendZero e (f * g) = fun z => extendZero e f z * extendZero e g z := funext fun z =>
    extendZero_cases (P := fun a b c => c = a * b) e f g (f * g) (fun _ => rfl)
      (mul_zero 0).symm he.injective z
  rw [h]

theorem tendsto_symbol_star (f : C₀(X, ℂ)) :
    Tendsto (fun t => (F.symbol e he (star f)).val t - star ((F.symbol e he f).val t))
      atTop (𝓝 0) := by
  refine tendsto_of_quotient_eq (F.symbol e he (star f)) (star (F.symbol e he f)) ?_
  rw [map_star, F.quotient_symbol, F.quotient_symbol,
    F.projectionPair_quotient.star_cfc_product _ (continuous_extendZero e he f)
      (extendZero_at_zero e he0 f) (extendZero_at_one e he1 f)]
  have h : extendZero e (star f) = fun z => star (extendZero e f z) := funext fun z =>
    extendZero_cases (P := fun a b _ => b = star a) e f (star f) f (fun _ => rfl)
      (star_zero ℂ).symm he.injective z
  rw [h]

theorem tendsto_symbol_invariant (τ : E →⋆ₐ[ℂ] E) (hτc : Continuous τ) (hτh : τ h = h)
    (hτk : Tendsto (fun t => τ (k t) - k t) atTop (𝓝 0))
    (hp : (1 - h) * (τ p - p) = 0)
    (hp' : Tendsto (fun t => (1 - k t) * (τ p - p)) atTop (𝓝 0))
    (hq : h * (τ q - q) = 0) (hq' : ∀ t, k t * (τ q - q) = 0) (f : C₀(X, ℂ)) :
    Tendsto (fun t => (⟨τ, hτc⟩ : C(E, E)).comp ((F.symbol e he f).val t) -
      (F.symbol e he f).val t) atTop (𝓝 0) := by
  set J := vanishing (trivialUnitAction C(I, E)) with hJ
  let τI : C(I, E) →⋆ₐ[ℂ] C(I, E) := ContinuousMap.compStarAlgHom I τ hτc
  have hτIc : Continuous τI := ContinuousMap.continuous_postcomp (⟨τ, hτc⟩ : C(E, E))
  let τB (Y : contFns (trivialUnitAction C(I, E))) : contFns (trivialUnitAction C(I, E)) :=
    ⟨Y.val.comp τI (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact NonUnitalStarAlgHom.norm_apply_le τI _), continuous_of_discreteTopology⟩
  have hsa : IsSelfAdjoint F.weightElement :=
    Subtype.ext (BoundedContinuousFunction.ext F.isSelfAdjoint_segmentWeight)
  have : IsStarNormal F.weightElement := hsa.isStarNormal
  have hτsym : τB (F.symbol e he f) =
      cfc (extendZero e f) (τB F.weightElement) * (constElement (τ p) * constElement (τ q)) := by
    refine Subtype.ext (BoundedContinuousFunction.ext fun t => ?_)
    have : IsStarNormal (F.weightElement.val t) := (F.isSelfAdjoint_segmentWeight t).isStarNormal
    have hτsa : IsSelfAdjoint (τB F.weightElement) := Subtype.ext
      (BoundedContinuousFunction.ext fun s => (F.isSelfAdjoint_segmentWeight s).map τI)
    have : IsStarNormal (τB F.weightElement) := hτsa.isStarNormal
    have : IsStarNormal ((τB F.weightElement).val t) :=
      ((F.isSelfAdjoint_segmentWeight t).map τI).isStarNormal
    have h1 : (cfc (extendZero e f) (τB F.weightElement)).val t =
        cfc (extendZero e f) (τI (segmentWeight h k t)) :=
      StarAlgHom.map_cfc (S := ℂ) (evalFns (trivialUnitAction C(I, E)) t) (extendZero e f)
        (τB F.weightElement) (continuous_extendZero e he f).continuousOn
        (continuous_evalFns (trivialUnitAction C(I, E)) t) inferInstance inferInstance
    have h2 : τI (cfc (extendZero e f) (segmentWeight h k t)) =
        cfc (extendZero e f) (τI (segmentWeight h k t)) :=
      StarAlgHom.map_cfc (S := ℂ) τI (extendZero e f) (segmentWeight h k t)
        (continuous_extendZero e he f).continuousOn hτIc
        (F.isSelfAdjoint_segmentWeight t).isStarNormal
        ((F.isSelfAdjoint_segmentWeight t).map τI).isStarNormal
    change τI ((F.symbol e he f).val t) =
      (cfc (extendZero e f) (τB F.weightElement)).val t *
        (ContinuousMap.const I (τ p) * ContinuousMap.const I (τ q))
    rw [F.symbol_val, map_mul, h1, h2]
    refine congrArg _ (ContinuousMap.ext fun _ => map_mul τ p q)
  have hwτ : J.quotientStarHom (τB F.weightElement) = J.quotientStarHom F.weightElement := by
    rw [← sub_eq_zero, ← map_sub]
    refine J.quotientStarHom_eq_zero.mpr ((mem_vanishing _ _).mpr ?_)
    refine tendsto_segment_zero (τ h - h) (fun t => τ (k t) - k t) (sub_eq_zero.mpr hτh) hτk _
      fun t ρ => ?_
    change τ (segmentWeight h k t ρ) - segmentWeight h k t ρ = _
    change τ (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t) -
      (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t) = _
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    abel
  have hfix : J.quotientStarHom (τB (F.symbol e he f)) =
      J.quotientStarHom (F.symbol e he f) := by
    have : IsStarNormal (τB F.weightElement) := (show IsSelfAdjoint (τB F.weightElement) from
      Subtype.ext (BoundedContinuousFunction.ext fun s =>
        (F.isSelfAdjoint_segmentWeight s).map τI)).isStarNormal
    have : IsStarNormal (J.quotientStarHom (τB F.weightElement)) := by
      rw [hwτ]
      exact (hsa.map J.quotientStarHom).isStarNormal
    have e1 : J.quotientStarHom (cfc (extendZero e f) (τB F.weightElement)) =
        cfc (extendZero e f) (J.quotientStarHom (τB F.weightElement)) :=
      StarAlgHom.map_cfc (S := ℂ) J.quotientStarHom (extendZero e f) (τB F.weightElement)
        (continuous_extendZero e he f).continuousOn J.quotientStarHom_continuous inferInstance
        inferInstance
    rw [hτsym, map_mul, e1, hwτ, map_mul, F.quotient_symbol]
    refine F.projectionPair_quotient.cfc_mul_invariant _ _ ?_ ?_ _ (continuous_extendZero e he f)
      (extendZero_at_zero e he0 f) (extendZero_at_one e he1 f)
    · rw [← map_one J.quotientStarHom, ← map_sub J.quotientStarHom,
        ← map_sub J.quotientStarHom, ← map_mul J.quotientStarHom]
      refine J.quotientStarHom_eq_zero.mpr ((mem_vanishing _ _).mpr ?_)
      refine tendsto_segment_zero _ _ hp hp' _ fun t ρ => ?_
      change (1 - (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t)) * (τ p - p) = _
      rw [sub_mul (1 : E) h, sub_mul (1 : E) (k t), sub_mul (1 : E), add_mul, smul_mul_assoc,
        smul_mul_assoc]
      push_cast
      module
    · rw [← map_sub J.quotientStarHom, ← map_mul J.quotientStarHom]
      refine J.quotientStarHom_eq_zero.mpr ((mem_vanishing _ _).mpr ?_)
      refine tendsto_segment_zero _ (fun _ => 0) hq tendsto_const_nhds _ fun t ρ => ?_
      change (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t) * (τ q - q) = _
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, hq']
  exact tendsto_of_quotient_eq _ _ hfix

end PairFamily

end Bost.Asymptotic
