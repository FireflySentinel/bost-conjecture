module

public import Bost.LocallyCompact.CompactEndomorphismAction
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

noncomputable section
open MeasureTheory

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)

local notation "K" => E.CompactEndomorphismAlgebra
local notation "J" => E.hilbert.compactOperators

def compactCoefficientOperator : K →ₗᵢ[ℂ] ↥(J) where
  toLinearMap :=
    { toFun := fun T => ⟨(E.compactEndomorphism T).val,E.compactEndomorphism_mem T⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  norm_map' _ := rfl

def compactCoefficientOperatorEquiv : K ≃ₗᵢ[ℂ] ↥(J) :=
  LinearIsometryEquiv.ofSurjective E.compactCoefficientOperator
    (fun T => ⟨E.mkCompactEndomorphism (E.hilbert.compactAdjointableCLM T) T.property, rfl⟩)

omit [TopologicalSpace G] in
theorem compactCoefficientOperatorEquiv_symm_apply (T : ↥(J)) :
    (E.compactEndomorphism (E.compactCoefficientOperatorEquiv.symm T)).val = T.val :=
  congrArg Subtype.val (E.compactCoefficientOperatorEquiv.apply_symm_apply T)

variable {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)

omit [TopologicalSpace G] in
theorem integrable_compactCoefficient (f : Lp J 1 ν) :
    Integrable (fun t => E.compactCoefficientOperatorEquiv.symm (Lp.instCoeFun.coe f t)) ν := by
  have hf := L1.integrable_coeFn f
  let I₀ := E.compactCoefficientOperatorEquiv.symm
  exact hf.norm.mono' (I₀.continuous.comp_aestronglyMeasurable hf.1)
    (ae_of_all _ fun t => (I₀.norm_map (Lp.instCoeFun.coe f t)).le)

def compactCoefficientL1 (f : Lp J 1 ν) : Lp K 1 ν :=
  (memLp_one_iff_integrable.mpr (E.integrable_compactCoefficient ν f)).toLp
    (fun t => E.compactCoefficientOperatorEquiv.symm (Lp.instCoeFun.coe f t))

omit [TopologicalSpace G] in
theorem compactCoefficientL1_ae (f : Lp J 1 ν) :
    (fun t => (E.compactEndomorphism (E.compactCoefficientL1 ν f t)).val) =ᵐ[ν]
      fun t => (Lp.instCoeFun.coe f t).val := by
  have h := MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (E.integrable_compactCoefficient ν f))
  filter_upwards [h] with t ht
  change E.compactCoefficientL1 ν f t = E.compactCoefficientOperatorEquiv.symm (Lp.instCoeFun.coe f t) at ht
  rw [ht,E.compactCoefficientOperatorEquiv_symm_apply]

end Bost.Analytic.EquivariantHilbertModule
