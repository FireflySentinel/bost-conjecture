module

public import Bost.Amenable.HS

@[expose] public section

noncomputable section
open MeasureTheory BoundedContinuousFunction
open scoped InnerProductSpace ComplexConjugate

namespace Bost.Amenable

variable {d : ℕ}

theorem memLp_top_bcf (φ : Eu d →ᵇ ℂ) : MemLp (φ : Eu d → ℂ) ⊤ (volume : Measure (Eu d)) :=
  memLp_top_of_bound φ.continuous.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun x => φ.norm_coe_le_norm x)

def bcfLp (φ : Eu d →ᵇ ℂ) : Lp ℂ ⊤ (volume : Measure (Eu d)) := (memLp_top_bcf φ).toLp _

theorem norm_bcfLp_le (φ : Eu d →ᵇ ℂ) : ‖bcfLp φ‖ ≤ ‖φ‖ := by
  rw [bcfLp, Lp.norm_toLp _ (memLp_top_bcf φ)]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
  rw [eLpNorm_exponent_top φ.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => φ.norm_coe_le_norm x)

def mulOpL (φ : Eu d →ᵇ ℂ) : L2 d →ₗ[ℂ] L2 d where
  toFun ξ := bcfLp φ • ξ
  map_add' ξ η := Lp.add_smul _ _ _
  map_smul' c ξ := by
    rw [RingHom.id_apply]
    exact Lp.smul_comm c (bcfLp φ) ξ |>.symm

def mulOp (φ : Eu d →ᵇ ℂ) : L2 d →L[ℂ] L2 d :=
  (mulOpL φ).mkContinuous ‖φ‖ fun ξ =>
    (Lp.norm_smul_le (bcfLp φ) ξ).trans (mul_le_mul_of_nonneg_right (norm_bcfLp_le φ) (norm_nonneg _))

theorem mulOp_ae (φ : Eu d →ᵇ ℂ) (ξ : L2 d) : (mulOp φ ξ : Eu d → ℂ) =ᵐ[volume] fun x => φ x * ξ x := by
  change ((bcfLp φ • ξ : L2 d) : Eu d → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (bcfLp φ) ξ, (memLp_top_bcf φ).coeFn_toLp] with x h1 h2
  rw [h1, Pi.smul_apply', bcfLp, h2, smul_eq_mul]

theorem norm_mulOp_le (φ : Eu d →ᵇ ℂ) : ‖mulOp φ‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem hermDLp_ae (α : Fin d → ℕ) : (hermDLp α : Eu d → ℂ) =ᵐ[volume] fun x => (hermD α x : ℂ) :=
  (memLp_hermD α).coeFn_toLp

theorem inner_mulOp_herm (φ : Eu d →ᵇ ℂ) (α β : Fin d → ℕ) :
    ⟪hermDLp α, mulOp φ (hermDLp β)⟫_ℂ = Gm φ α β := by
  rw [L2.inner_def, Gm]
  refine integral_congr_ae ?_
  filter_upwards [hermDLp_ae α, hermDLp_ae β, mulOp_ae φ (hermDLp β)] with x h1 h2 h3
  rw [h3, h1, h2, RCLike.inner_apply, Complex.conj_ofReal]
  ring

end Bost.Amenable
