module

public import Bost.Amenable.HigsonKasparovOscillatorBlock
public import Bost.Amenable.HigsonKasparovHilbertSum

@[expose] public noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

abbrev ExcitationHilbert := HilbertSum.Space (E:=ExcitationSpin)

variable (weight : ℕ → ℕ)

theorem excitationOperator_norm_le (ν : Excitation) :
    ‖excitationOperator weight ν‖ ≤ Real.sqrt (excitationEnergy weight ν) := by
  have hE := excitationEnergy_nonneg weight ν
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [pow_two,← CStarRing.norm_star_mul_self,excitationOperator_star,excitationOperator_sq,
    Real.sq_sqrt hE,norm_smul,Real.norm_eq_abs,abs_of_nonneg hE]
  exact mul_le_of_le_one_right hE (ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=ExcitationSpin ν))

def oscillatorBlockTransform (ν : Excitation) : SpinOps ν.support.card :=
  (Real.sqrt (1+excitationEnergy weight ν))⁻¹ • excitationOperator weight ν

theorem norm_oscillatorBlockTransform_le (ν : Excitation) : ‖oscillatorBlockTransform weight ν‖ ≤ 1 := by
  have hE := excitationEnergy_nonneg weight ν
  have hs : 0 < Real.sqrt (1+excitationEnergy weight ν) := Real.sqrt_pos.mpr (by positivity)
  rw [oscillatorBlockTransform,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)]
  apply (inv_mul_le_iff₀ hs).mpr
  rw [mul_one]
  exact (excitationOperator_norm_le weight ν).trans (Real.sqrt_le_sqrt (by linarith))

theorem oscillatorBlockTransform_star (ν : Excitation) :
    star (oscillatorBlockTransform weight ν) = oscillatorBlockTransform weight ν := by
  let r := (Real.sqrt (1+excitationEnergy weight ν))⁻¹
  let U := excitationOperator weight ν
  change star (r • U) = r • U
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) r U]
  calc
    star ((r:ℂ) • U) = star (r:ℂ) • star U := star_smul _ _
    _ = (r:ℂ) • U := congrArg₂ (· • ·) (Complex.conj_ofReal r) (excitationOperator_star weight ν)

def oscillatorBlockResolvent (ν : Excitation) : SpinOps ν.support.card :=
  ((1+excitationEnergy weight ν)⁻¹ : ℝ) • (1 : SpinOps ν.support.card)

theorem norm_oscillatorBlockResolvent_le (ν : Excitation) :
    ‖oscillatorBlockResolvent weight ν‖ ≤ (1+excitationEnergy weight ν)⁻¹ := by
  have hE := excitationEnergy_nonneg weight ν
  rw [oscillatorBlockResolvent,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=ExcitationSpin ν))

theorem norm_oscillatorBlockResolvent_le_one (ν : Excitation) : ‖oscillatorBlockResolvent weight ν‖ ≤ 1 :=
  (norm_oscillatorBlockResolvent_le weight ν).trans
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (excitationEnergy_nonneg weight ν)))

theorem oscillatorBlockTransform_sq (ν : Excitation) :
    oscillatorBlockTransform weight ν * oscillatorBlockTransform weight ν =
      1-oscillatorBlockResolvent weight ν := by
  let r := excitationEnergy weight ν
  have hr := excitationEnergy_nonneg weight ν
  have hs : (Real.sqrt (1+r))^2 = 1+r := Real.sq_sqrt (by positivity)
  let s := (Real.sqrt (1+r))⁻¹
  let U : SpinOps ν.support.card := excitationOperator weight ν
  have hU : U*U = r • (1:SpinOps ν.support.card) := excitationOperator_sq weight ν
  have hU' : U*U = (r:ℂ) • (1:SpinOps ν.support.card) :=
    hU.trans (RCLike.real_smul_eq_coe_smul (K:=ℂ) r (1:SpinOps ν.support.card))
  have h : s*s*r = 1-(1+r)⁻¹ := by
    change (Real.sqrt (1+r))⁻¹*(Real.sqrt (1+r))⁻¹*r = 1-(1+r)⁻¹
    rw [← pow_two,inv_pow,hs]
    have hne : 1+r ≠ 0 := (show 0 < 1+r by positivity).ne'
    field_simp [hne]
    ring
  change (s • U)*(s • U) = 1-(1+r)⁻¹ • (1:SpinOps ν.support.card)
  calc
    _ = ((s*s*r : ℝ):ℂ) • (1:SpinOps ν.support.card) := by
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) s U,smul_mul_smul_comm,hU',smul_smul]
      exact congrArg (fun c : ℂ => c • (1:SpinOps ν.support.card)) (by push_cast; rfl)
    _ = (1-(1+r)⁻¹ : ℝ) • (1:SpinOps ν.support.card) := by
      rw [h]
      exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) (1-(1+r)⁻¹) (1:SpinOps ν.support.card)).symm
    _ = _ := (sub_smul (1:ℝ) (1+r)⁻¹ (1:SpinOps ν.support.card)).trans
      (congrArg (fun z : SpinOps ν.support.card => z-(1+r)⁻¹ • (1:SpinOps ν.support.card)) (one_smul ℝ _))

def oscillatorTransform : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (oscillatorBlockTransform weight) 1 zero_le_one (norm_oscillatorBlockTransform_le weight)

def oscillatorResolvent : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (oscillatorBlockResolvent weight) 1 zero_le_one (norm_oscillatorBlockResolvent_le_one weight)

theorem oscillatorTransform_symmetric (x y : ExcitationHilbert) :
    ⟪oscillatorTransform weight x,y⟫_ℂ = ⟪x,oscillatorTransform weight y⟫_ℂ := by
  apply HilbertSum.fromBlocks_symmetric
  intro ν x y
  let F := oscillatorBlockTransform weight ν
  change ⟪F x,y⟫_ℂ = ⟪x,F y⟫_ℂ
  have hs : star F = F := oscillatorBlockTransform_star weight ν
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,hs]

theorem oscillatorTransform_sq :
    oscillatorTransform weight * oscillatorTransform weight = 1-oscillatorResolvent weight := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  change oscillatorBlockTransform weight ν (oscillatorBlockTransform weight ν (x ν)) =
    x ν - oscillatorBlockResolvent weight ν (x ν)
  exact congrArg (fun T : SpinOps ν.support.card => T (x ν)) (oscillatorBlockTransform_sq weight ν)

theorem oscillatorResolvent_compact (hw : ∀ i, i+1 ≤ weight i) : IsCompactOperator (oscillatorResolvent weight) := by
  apply HilbertSum.fromBlocks_compact
  have he : Tendsto (excitationEnergy weight) cofinite atTop := by
    apply tendsto_atTop.mpr
    intro R
    exact Filter.eventually_cofinite.mpr ((finite_excitationEnergy_sublevel weight hw R).subset
      (fun ν hν => (lt_of_not_ge hν).le))
  have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun ν => le_add_of_nonneg_left (zero_le_one' ℝ)) he)
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_oscillatorBlockResolvent_le weight) h

end Bost.Amenable.HigsonKasparov
