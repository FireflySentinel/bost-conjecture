module

public import Bost.Amenable.Asymptotic.CalkinRelations
public import Bost.Amenable.Asymptotic.ContinuousElements
public import Bost.Analytic.KasparovPathAction

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic

local notation "T" => Set.Ici (1 : ℝ)

variable {G M : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra M]
  (αM : IsometricAction ℂ G M) [αM.PreservesStar] {h p q : M} (U : contFns αM)
  (hh : IsSelfAdjoint h) (hhn : ‖h‖ ≤ 1) (hU : ∀ t, IsSelfAdjoint (U.val t))
  (hUn : ∀ t, ‖U.val t‖ ≤ 1)

def familyWeight (hhG : h ∈ contElems αM) : contFns (sectionAction (J := I) αM) := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (segmentWeight h U.val)
    (continuous_segmentWeight h U.val U.val.continuous) 1
    (norm_segmentWeight_le h U.val hhn hUn), ?_⟩
  refine continuous_iff_continuousAt.mpr fun g₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun g : G => ‖αM g h - αM g₀ h‖) (𝓝 g₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((show Continuous fun g : G => αM g h from hhG).tendsto g₀)
  have h2 : Tendsto (fun g : G => ‖translateFun αM g U.val - translateFun αM g₀ U.val‖)
      (𝓝 g₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((show Continuous fun g : G => translateFun αM g U.val from U.property).tendsto g₀)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h3
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun ρ => ?_
  change ‖αM g (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • U.val t) -
    αM g₀ (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • U.val t)‖ ≤ _
  rw [map_add, map_add, αM.smul_toMonoidHom, αM.smul_toMonoidHom, αM.smul_toMonoidHom,
    αM.smul_toMonoidHom, add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ρ.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ρ.property.2
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ρ.property.2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ρ.property.1)).trans ?_
    exact (translateFun αM g U.val - translateFun αM g₀ U.val).norm_coe_le_norm t

include hh hU in
theorem isSelfAdjoint_familyWeight (hhG : h ∈ contElems αM) :
    IsSelfAdjoint (familyWeight αM U hhn hUn hhG) :=
  Subtype.ext (BoundedContinuousFunction.ext fun t => isSelfAdjoint_segmentWeight h U.val hh hU t)

def familyConstant (x : M) (hx : x ∈ contElems αM) : contFns (sectionAction (J := I) αM) :=
  constFns (sectionAction (J := I) αM) (ContinuousMap.const I x) (by
    have h : Continuous fun y : M => ContinuousMap.const I y := ContinuousMap.continuous_const'
    exact (h.comp (show Continuous fun g : G => αM g x from hx)).congr fun g =>
      ContinuousMap.ext fun _ => rfl)

variable {X : Type*} [TopologicalSpace X] (e : X → ℝ) (he : IsOpenEmbedding e)

include hh hU in
def familySymbol (hhG : h ∈ contElems αM) (hpq : p * q ∈ contElems αM) (f : C₀(X, ℂ)) :
    contFns (sectionAction (J := I) αM) :=
  have : IsStarNormal (familyWeight αM U hhn hUn hhG) :=
    (isSelfAdjoint_familyWeight αM U hh hhn hU hUn hhG).isStarNormal
  unitCalculus (sectionAction (J := I) αM) e he (familyWeight αM U hhn hUn hhG) f *
    familyConstant αM (p * q) hpq

theorem familySymbol_val (hhG : h ∈ contElems αM) (hpq : p * q ∈ contElems αM) (f : C₀(X, ℂ))
    (t : T) : (familySymbol αM U hh hhn hU hUn e he hhG hpq f).val t =
      cfc (extendZero e f) (segmentWeight h U.val t) * ContinuousMap.const I (p * q) := by
  have : IsStarNormal (familyWeight αM U hhn hUn hhG) :=
    (isSelfAdjoint_familyWeight αM U hh hhn hU hUn hhG).isStarNormal
  have : IsStarNormal ((familyWeight αM U hhn hUn hhG).val t) :=
    (isSelfAdjoint_segmentWeight h U.val hh hU t).isStarNormal
  change (unitCalculus (sectionAction (J := I) αM) e he (familyWeight αM U hhn hUn hhG) f).val t *
    _ = _
  rw [unitCalculus_val]
  rfl

theorem continuous_familySymbol (hhG : h ∈ contElems αM) (hpq : p * q ∈ contElems αM) :
    Continuous fun f : C₀(X, ℂ) => familySymbol αM U hh hhn hU hUn e he hhG hpq f := by
  have : IsStarNormal (familyWeight αM U hhn hUn hhG) :=
    (isSelfAdjoint_familyWeight αM U hh hhn hU hUn hhG).isStarNormal
  have hc : Continuous (unitCalculus (sectionAction (J := I) αM) e he
      (familyWeight αM U hhn hUn hhG)) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun x =>
      (NonUnitalStarAlgHom.norm_apply_le _ x).trans_eq (one_mul _).symm
  exact hc.mul continuous_const

theorem familySymbol_add (hhG : h ∈ contElems αM) (hpq : p * q ∈ contElems αM) (f g : C₀(X, ℂ)) :
    familySymbol αM U hh hhn hU hUn e he hhG hpq (f + g) =
      familySymbol αM U hh hhn hU hUn e he hhG hpq f +
        familySymbol αM U hh hhn hU hUn e he hhG hpq g := by
  have : IsStarNormal (familyWeight αM U hhn hUn hhG) :=
    (isSelfAdjoint_familyWeight αM U hh hhn hU hUn hhG).isStarNormal
  change unitCalculus _ e he _ (f + g) * _ = unitCalculus _ e he _ f * _ +
    unitCalculus _ e he _ g * _
  rw [map_add, add_mul]

theorem familySymbol_smul (hhG : h ∈ contElems αM) (hpq : p * q ∈ contElems αM) (c : ℂ)
    (f : C₀(X, ℂ)) : familySymbol αM U hh hhn hU hUn e he hhG hpq (c • f) =
      c • familySymbol αM U hh hhn hU hUn e he hhG hpq f := by
  have : IsStarNormal (familyWeight αM U hhn hUn hhG) :=
    (isSelfAdjoint_familyWeight αM U hh hhn hU hUn hhG).isStarNormal
  change unitCalculus _ e he _ (c • f) * _ = c • (unitCalculus _ e he _ f * _)
  rw [map_smul, smul_mul_assoc]

end Bost.Asymptotic
