module

public import Bost.Amenable.HigsonKasparovRealWeightOscillator

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (w : ℕ → ℝ)

def realWeightScale (ν : Excitation) : ℝ :=
  (Real.sqrt (1+realWeightEnergy w ν))⁻¹

theorem realWeightScale_nonneg (ν : Excitation) : 0 ≤ realWeightScale w ν := by unfold realWeightScale; positivity

theorem realWeightScale_pos (ν : Excitation) : 0 < realWeightScale w ν :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [realWeightEnergy_nonneg w ν]))

theorem realWeightScale_sq (ν : Excitation) : (realWeightScale w ν)^2 = (1+realWeightEnergy w ν)⁻¹ := by
  rw [realWeightScale,inv_pow,Real.sq_sqrt (by linarith [realWeightEnergy_nonneg w ν])]

theorem realWeightScale_le_one (ν : Excitation) : realWeightScale w ν ≤ 1 := by
  rw [realWeightScale]
  apply inv_le_one_of_one_le₀
  rw [Real.le_sqrt (by norm_num) (by linarith [realWeightEnergy_nonneg w ν]),one_pow]
  linarith [realWeightEnergy_nonneg w ν]

def realWeightBoundedBlock (ν : Excitation) : SpinOps ν.support.card :=
  realWeightScale w ν • realWeightBlock w ν

def realWeightRootBlock (ν : Excitation) : SpinOps ν.support.card :=
  realWeightScale w ν • (1 : SpinOps ν.support.card)

theorem norm_realWeightBoundedBlock_le (ν : Excitation) : ‖realWeightBoundedBlock w ν‖ ≤ 1 := by
  rw [realWeightBoundedBlock,norm_smul,Real.norm_eq_abs,abs_of_nonneg (realWeightScale_nonneg w ν)]
  refine (mul_le_mul_of_nonneg_left (realWeightBlock_norm_le w ν) (realWeightScale_nonneg w ν)).trans ?_
  rw [realWeightScale,inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by linarith [realWeightEnergy_nonneg w ν])),mul_one]
  exact Real.sqrt_le_sqrt (by linarith)

theorem norm_realWeightRootBlock_le (ν : Excitation) : ‖realWeightRootBlock w ν‖ ≤ realWeightScale w ν := by
  rw [realWeightRootBlock,norm_smul,Real.norm_eq_abs,abs_of_nonneg (realWeightScale_nonneg w ν)]
  exact mul_le_of_le_one_right (realWeightScale_nonneg w ν) ContinuousLinearMap.norm_id_le

def realWeightTransform : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (realWeightBoundedBlock w) 1 zero_le_one (norm_realWeightBoundedBlock_le w)

def realWeightRoot : ExcitationHilbert →L[ℂ] ExcitationHilbert :=
  HilbertSum.fromBlocks (realWeightRootBlock w) 1 zero_le_one
    (fun ν => (norm_realWeightRootBlock_le w ν).trans (realWeightScale_le_one w ν))

theorem realWeightRoot_injective : Function.Injective (realWeightRoot w) := by
  apply (injective_iff_map_eq_zero (f:=realWeightRoot w)).mpr
  intro x hx
  apply lp.ext
  funext ν
  have he := congrArg (fun y : ExcitationHilbert => y ν) hx
  change realWeightScale w ν • x ν = 0 at he
  exact (smul_eq_zero.mp he).resolve_left (realWeightScale_pos w ν).ne'

theorem realWeightRoot_selfAdjoint : IsSelfAdjoint (realWeightRoot w) := by
  change star (realWeightRoot w) = realWeightRoot w
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  apply Eq.symm
  apply HilbertSum.fromBlocks_symmetric
  intro ν u v
  change ⟪realWeightScale w ν • u,v⟫_ℂ = ⟪u,realWeightScale w ν • v⟫_ℂ
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_left,inner_smul_right]
  have he : star (realWeightScale w ν:ℂ) = (realWeightScale w ν:ℂ) := Complex.conj_ofReal _
  change star (realWeightScale w ν:ℂ)*⟪u,v⟫_ℂ = (realWeightScale w ν:ℂ)*⟪u,v⟫_ℂ
  rw [he]

theorem realWeightTransform_selfAdjoint : IsSelfAdjoint (realWeightTransform w) := by
  change star (realWeightTransform w) = realWeightTransform w
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  apply Eq.symm
  apply HilbertSum.fromBlocks_symmetric
  intro ν u v
  let B := realWeightBoundedBlock w ν
  have hB : star B = B := by
    change star (realWeightScale w ν • realWeightBlock w ν) = _
    have he := RCLike.real_smul_eq_coe_smul (K:=ℂ) (realWeightScale w ν) (realWeightBlock w ν)
    have hreal : star (realWeightScale w ν:ℂ) = (realWeightScale w ν:ℂ) := Complex.conj_ofReal _
    rw [he,star_smul,realWeightBlock_star]
    exact (congrArg (fun z : ℂ => z • realWeightBlock w ν) hreal).trans he.symm
  have hAdj : B.adjoint = B := hB
  simpa only [hAdj] using (ContinuousLinearMap.adjoint_inner_left B v u)

theorem realWeightTransform_commute : Commute (realWeightTransform w) (realWeightRoot w) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  change realWeightBoundedBlock w ν (realWeightScale w ν • x ν) =
    realWeightScale w ν • realWeightBoundedBlock w ν (x ν)
  exact map_smul_of_tower _ _ _

theorem realWeightTransform_square_identity :
    realWeightTransform w*realWeightTransform w+realWeightRoot w*realWeightRoot w=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext ν
  let s := realWeightScale w ν
  let B := realWeightBlock w ν
  let e := realWeightEnergy w ν
  change s • B (s • B (x ν))+s • (s • x ν) = x ν
  have hB : B (B (x ν)) = e • x ν := congrArg (fun T : SpinOps ν.support.card => T (x ν)) (realWeightBlock_sq w ν)
  rw [map_smul_of_tower,hB,smul_smul,smul_smul,smul_smul,← add_smul]
  have hs : s*s = (1+e)⁻¹ := by rw [← pow_two,realWeightScale_sq]
  rw [hs]
  have he : (1+e)⁻¹*e+(1+e)⁻¹ = 1 := by
    have hne : 1+e ≠ 0 := by dsimp only [e]; linarith [realWeightEnergy_nonneg w ν]
    field_simp
    ring
  rw [he,one_smul]

def realWeightUnbounded : ExcitationHilbert →ₗ.[ℂ] ExcitationHilbert :=
  BoundedTransform.unbounded (realWeightTransform w) (realWeightRoot w) (realWeightRoot_injective w)

theorem realWeightUnbounded_selfAdjoint : IsSelfAdjoint (realWeightUnbounded w) :=
  BoundedTransform.unbounded_selfAdjoint _ _ _
    (realWeightTransform_selfAdjoint w) (realWeightRoot_selfAdjoint w) (realWeightTransform_commute w)
    (realWeightTransform_square_identity w)

theorem realWeightUnbounded_apply (x : (realWeightUnbounded w).domain) (ν : Excitation) :
    realWeightUnbounded w x ν = realWeightBlock w ν ((x : ExcitationHilbert) ν) := by
  obtain ⟨y,hy⟩ := x.property
  have he : x = BoundedTransform.preimage (realWeightTransform w) (realWeightRoot w)
      (realWeightRoot_injective w) y := Subtype.ext hy.symm
  rw [he]
  change BoundedTransform.unbounded (realWeightTransform w) (realWeightRoot w)
    (realWeightRoot_injective w) _ ν = _
  rw [BoundedTransform.unbounded_preimage]
  change realWeightScale w ν • realWeightBlock w ν (y ν) =
    realWeightBlock w ν (realWeightScale w ν • y ν)
  exact (map_smul_of_tower _ _ _).symm

theorem realWeightRoot_compact (hweightReal : ∀ i, 1 ≤ (w i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (w i)^2 ≤ R}.Finite) : IsCompactOperator (realWeightRoot w) := by
  apply HilbertSum.fromBlocks_compact
  have he : Tendsto (realWeightEnergy w) cofinite atTop := by
    apply tendsto_atTop.mpr
    intro R
    exact Filter.eventually_cofinite.mpr ((finite_realWeightEnergy_sublevel w hweightReal hp R).subset
      (fun ν hν => (lt_of_not_ge hν).le))
  have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_mono (fun ν => le_add_of_nonneg_left (zero_le_one' ℝ)) he))
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_realWeightRootBlock_le w) h

end Bost.Amenable.HigsonKasparov
