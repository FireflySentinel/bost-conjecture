module

public import Bost.Amenable.HigsonKasparovUnboundedTransform
public import Bost.Amenable.HigsonKasparovProperWeights

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (weight : ℕ → ℕ)

def oscillatorBlockRoot (ν : Excitation) : SpinOps ν.support.card :=
  (Real.sqrt (1+excitationEnergy weight ν))⁻¹ • (1 : SpinOps ν.support.card)

theorem norm_oscillatorBlockRoot_le (ν : Excitation) :
    ‖oscillatorBlockRoot weight ν‖ ≤ (Real.sqrt (1+excitationEnergy weight ν))⁻¹ := by
  rw [oscillatorBlockRoot,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le

theorem norm_oscillatorBlockRoot_le_one (ν : Excitation) : ‖oscillatorBlockRoot weight ν‖ ≤ 1 := by
  refine (norm_oscillatorBlockRoot_le weight ν).trans (inv_le_one_of_one_le₀ ?_)
  rw [Real.le_sqrt (by norm_num) (by linarith [excitationEnergy_nonneg weight ν]),one_pow]
  exact le_add_of_nonneg_right (excitationEnergy_nonneg weight ν)

def oscillatorRoot : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (oscillatorBlockRoot weight) 1 zero_le_one (norm_oscillatorBlockRoot_le_one weight)

theorem oscillatorBlockRoot_sq (ν : Excitation) :
    oscillatorBlockRoot weight ν * oscillatorBlockRoot weight ν = oscillatorBlockResolvent weight ν := by
  let r := (Real.sqrt (1+excitationEnergy weight ν))⁻¹
  have hr : r*r = (1+excitationEnergy weight ν)⁻¹ := by
    change (Real.sqrt (1+excitationEnergy weight ν))⁻¹ * (Real.sqrt (1+excitationEnergy weight ν))⁻¹ = _
    rw [← pow_two,inv_pow,Real.sq_sqrt (by linarith [excitationEnergy_nonneg weight ν])]
  apply ContinuousLinearMap.ext
  intro x
  change r • (r • x) = (1+excitationEnergy weight ν)⁻¹ • x
  rw [smul_smul,hr]

theorem oscillatorRoot_sq :
    oscillatorRoot weight * oscillatorRoot weight = oscillatorResolvent weight := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  change oscillatorBlockRoot weight ν (oscillatorBlockRoot weight ν (x ν)) =
    oscillatorBlockResolvent weight ν (x ν)
  exact congrArg (fun T : SpinOps ν.support.card => T (x ν)) (oscillatorBlockRoot_sq weight ν)

theorem oscillatorRoot_selfAdjoint : IsSelfAdjoint (oscillatorRoot weight) := by
  change star (oscillatorRoot weight) = oscillatorRoot weight
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  apply Eq.symm
  apply HilbertSum.fromBlocks_symmetric
  intro ν u v
  change ⟪(Real.sqrt (1+excitationEnergy weight ν))⁻¹ • u,v⟫_ℂ =
    ⟪u,(Real.sqrt (1+excitationEnergy weight ν))⁻¹ • v⟫_ℂ
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  rw [inner_smul_left,inner_smul_right]
  let r := (Real.sqrt (1+excitationEnergy weight ν))⁻¹
  change star (r:ℂ) * ⟪u,v⟫_ℂ = (r:ℂ) * ⟪u,v⟫_ℂ
  have hr : star (r:ℂ) = (r:ℂ) := Complex.conj_ofReal r
  rw [hr]

theorem oscillatorTransform_selfAdjoint : IsSelfAdjoint (oscillatorTransform weight) := by
  change star (oscillatorTransform weight) = oscillatorTransform weight
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact (oscillatorTransform_symmetric weight x y).symm

theorem oscillatorTransform_root_commute : Commute (oscillatorTransform weight) (oscillatorRoot weight) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  change oscillatorBlockTransform weight ν ((Real.sqrt (1+excitationEnergy weight ν))⁻¹ • x ν) =
    (Real.sqrt (1+excitationEnergy weight ν))⁻¹ • oscillatorBlockTransform weight ν (x ν)
  exact map_smul_of_tower _ _ _

theorem oscillatorRoot_injective : Function.Injective (oscillatorRoot weight) := by
  apply (injective_iff_map_eq_zero (f:=oscillatorRoot weight)).mpr
  intro x hx
  apply lp.ext
  funext ν
  have he := congrArg (fun y : ExcitationHilbert => y ν) hx
  change (Real.sqrt (1+excitationEnergy weight ν))⁻¹ • x ν = 0 at he
  exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith [excitationEnergy_nonneg weight ν])))

def oscillatorUnbounded : ExcitationHilbert →ₗ.[ℂ] ExcitationHilbert :=
  BoundedTransform.unbounded (oscillatorTransform weight) (oscillatorRoot weight) (oscillatorRoot_injective weight)

theorem oscillatorUnbounded_selfAdjoint : IsSelfAdjoint (oscillatorUnbounded weight) := by
  apply BoundedTransform.unbounded_selfAdjoint
  · exact oscillatorTransform_selfAdjoint weight
  · exact oscillatorRoot_selfAdjoint weight
  · exact oscillatorTransform_root_commute weight
  · rw [oscillatorTransform_sq,oscillatorRoot_sq,sub_add_cancel]

theorem oscillatorUnbounded_preimage_block (x : ExcitationHilbert) (ν : Excitation) :
    oscillatorUnbounded weight (BoundedTransform.preimage (oscillatorTransform weight) (oscillatorRoot weight)
      (oscillatorRoot_injective weight) x) ν =
      excitationOperator weight ν ((oscillatorRoot weight x) ν) := by
  change BoundedTransform.unbounded (oscillatorTransform weight) (oscillatorRoot weight) (oscillatorRoot_injective weight) _ ν = _
  rw [BoundedTransform.unbounded_preimage]
  change (Real.sqrt (1+excitationEnergy weight ν))⁻¹ • excitationOperator weight ν (x ν) =
    excitationOperator weight ν ((Real.sqrt (1+excitationEnergy weight ν))⁻¹ • x ν)
  exact (map_smul_of_tower _ _ _).symm

theorem oscillatorUnbounded_apply (x : (oscillatorUnbounded weight).domain) (ν : Excitation) :
    oscillatorUnbounded weight x ν = excitationOperator weight ν ((x : ExcitationHilbert) ν) := by
  obtain ⟨y,hy⟩ := x.property
  have he : x = BoundedTransform.preimage (oscillatorTransform weight) (oscillatorRoot weight)
      (oscillatorRoot_injective weight) y := Subtype.ext hy.symm
  rw [he,oscillatorUnbounded_preimage_block]
  rfl

end Bost.Amenable.HigsonKasparov
