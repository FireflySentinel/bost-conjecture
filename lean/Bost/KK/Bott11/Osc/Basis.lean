module

public import Bost.KK.Bott11.Plane.RealForm
public import Bost.KK.Bott11.Plane.Spinor
public import Bost.Amenable.HermiteBasis
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace
open MeasureTheory ContinuousLinearMap

namespace Bost.KK.Bott11.Osc

abbrev Level := Fin 2 → ℕ

abbrev Occ := Finset (Fin 2)

abbrev Index := Level × Occ

abbrev HZ := PiLp 2 (fun _ : Fin 2 => Plane.HS ℝ)

theorem memLp_hermite (α : Level) : MemLp (Amenable.hermD α : Plane.Euc → ℝ) 2 volume := by
  refine (Amenable.memLp_hermD α).congr_norm (Amenable.continuous_hermD α).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by rw [Complex.norm_real]

def hermiteLp (α : Level) : Plane.EucL2 ℝ := (memLp_hermite α).toLp _

theorem hermiteLp_ae (α : Level) : ⇑(hermiteLp α) =ᵐ[volume] Amenable.hermD α :=
  (memLp_hermite α).coeFn_toLp

theorem orthonormal_hermiteLp : Orthonormal ℝ hermiteLp := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [MeasureTheory.L2.inner_def, ← Amenable.integral_hermD_mul a b]
  apply integral_congr_ae
  filter_upwards [hermiteLp_ae a, hermiteLp_ae b] with t h h'
  rw [h, h', RCLike.inner_apply, conj_trivial, mul_comm]

theorem front_hermiteLp (α : Level) : Plane.front ℝ (hermiteLp α) = Amenable.hermDLp α := by
  apply Lp.ext
  filter_upwards [Plane.front_ae ℝ (hermiteLp α), hermiteLp_ae α,
    (Amenable.memLp_hermD α).coeFn_toLp] with t h h₁ h₂
  rw [h, h₁, Amenable.hermDLp, h₂]
  simp [Plane.frontScalar]

theorem eq_zero_of_inner_hermiteLp (x : Plane.EucL2 ℝ) (hx : ∀ α, ⟪hermiteLp α, x⟫_ℝ = 0) :
    x = 0 := by
  apply Plane.front_injective ℝ
  rw [map_zero]
  apply Amenable.eq_zero_of_forall_inner_hermDLp
  intro α
  rw [← front_hermiteLp, Plane.front_inner, hx, map_zero]

def spinTable (s : Occ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if 0 ∈ s then (if 1 ∈ s then !![-1, 0; 0, 1] else !![0, 1; 1, 0])
  else (if 1 ∈ s then !![0, 1; -1, 0] else !![1, 0; 0, 1])

def spinCoeff (s : Occ) (a b : Fin 2) : ℝ := (Real.sqrt 2)⁻¹ * spinTable s a b

theorem occ_cases (s : Occ) : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by
  revert s
  decide

theorem spinTable_empty : spinTable ∅ = !![1, 0; 0, 1] := by simp [spinTable]

theorem spinTable_zero : spinTable {0} = !![0, 1; 1, 0] := by simp [spinTable]

theorem spinTable_one : spinTable {1} = !![0, 1; -1, 0] := by simp [spinTable]

theorem spinTable_both : spinTable {0, 1} = !![-1, 0; 0, 1] := by simp [spinTable]

theorem spinTable_inner (s t : Occ) :
    ∑ a, ∑ b, spinTable s a b * spinTable t a b = if s = t then 2 else 0 := by
  have h01 : ({0} : Occ) ≠ {1} := by decide
  have h02 : ({0} : Occ) ≠ {0, 1} := by decide
  have h12 : ({1} : Occ) ≠ {0, 1} := by decide
  have h00 : (∅ : Occ) ≠ {0} := by decide
  have h11 : (∅ : Occ) ≠ {1} := by decide
  have h22 : (∅ : Occ) ≠ {0, 1} := by decide
  rcases occ_cases s with rfl | rfl | rfl | rfl <;>
    rcases occ_cases t with rfl | rfl | rfl | rfl <;>
    simp [spinTable_empty, spinTable_zero, spinTable_one, spinTable_both, Fin.sum_univ_two, h01,
      h02, h12, h00, h11, h22, h01.symm, h02.symm, h12.symm, h00.symm, h11.symm, h22.symm,
      one_add_one_eq_two]

theorem spinCoeff_inner (s t : Occ) :
    ∑ a, ∑ b, spinCoeff s a b * spinCoeff t a b = if s = t then 1 else 0 := by
  have h : ∑ a, ∑ b, spinCoeff s a b * spinCoeff t a b =
      (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * ∑ a, ∑ b, spinTable s a b * spinTable t a b := by
    simp only [spinCoeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h, spinTable_inner, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  split_ifs <;> simp

def twist (α : Level) : ℝ := (-1) ^ ((α 1 + 1) / 2)

theorem twist_mul_self (α : Level) : twist α * twist α = 1 := by
  rw [twist, ← mul_pow, neg_one_mul, neg_neg, one_pow]

def basisVec (i : Index) : HZ :=
  WithLp.toLp 2 fun a => WithLp.toLp 2 fun b => (twist i.1 * spinCoeff i.2 a b) • hermiteLp i.1

theorem basisVec_apply (i : Index) (a b : Fin 2) :
    basisVec i a b = (twist i.1 * spinCoeff i.2 a b) • hermiteLp i.1 := rfl

theorem inner_HZ (x y : HZ) : ⟪x, y⟫_ℝ = ∑ a, ∑ b, ⟪x a b, y a b⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => PiLp.inner_apply _ _

theorem inner_basisVec_left (i : Index) (x : HZ) :
    ⟪basisVec i, x⟫_ℝ =
      twist i.1 * ∑ a, ∑ b, spinCoeff i.2 a b * ⟪hermiteLp i.1, x a b⟫_ℝ := by
  rw [inner_HZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [basisVec_apply, real_inner_smul_left, mul_assoc]

theorem orthonormal_basisVec : Orthonormal ℝ basisVec := by
  rw [orthonormal_iff_ite]
  rintro ⟨α, s⟩ ⟨β, t⟩
  rw [inner_basisVec_left]
  have h : ∀ a b : Fin 2, ⟪hermiteLp α, basisVec (β, t) a b⟫_ℝ =
      (twist β * spinCoeff t a b) * (if α = β then 1 else 0) := fun a b => by
    rw [basisVec_apply, real_inner_smul_right,
      orthonormal_iff_ite.mp orthonormal_hermiteLp α β]
  simp only [h]
  by_cases hα : α = β
  · subst hα
    have h' : ∑ a, ∑ b, spinCoeff s a b * (twist α * spinCoeff t a b * 1) =
        twist α * ∑ a, ∑ b, spinCoeff s a b * spinCoeff t a b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [ite_eq_left rfl, h', ← mul_assoc, twist_mul_self, one_mul, spinCoeff_inner]
    simp [Prod.mk.injEq]
  · simp [hα, Prod.mk.injEq]

theorem eq_zero_of_inner_basisVec (x : HZ) (hx : ∀ i, ⟪basisVec i, x⟫_ℝ = 0) : x = 0 := by
  have h (α : Level) (a b : Fin 2) : ⟪hermiteLp α, x a b⟫_ℝ = 0 := by
    have ht : twist α ≠ 0 := fun h0 => by simpa [h0] using twist_mul_self α
    have hs (s : Occ) : ∑ a, ∑ b, spinTable s a b * ⟪hermiteLp α, x a b⟫_ℝ = 0 := by
      have h' := hx (α, s)
      rw [inner_basisVec_left] at h'
      have h'' := (mul_eq_zero.mp h').resolve_left ht
      simp only [spinCoeff, mul_assoc, ← Finset.mul_sum] at h''
      exact (mul_eq_zero.mp h'').resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
    have h0 := hs ∅
    have h1 := hs {0}
    have h2 := hs {1}
    have h3 := hs {0, 1}
    simp [spinTable_empty, spinTable_zero, spinTable_one, spinTable_both, Fin.sum_univ_two]
      at h0 h1 h2 h3
    fin_cases a <;> fin_cases b <;> simp <;> linarith
  refine PiLp.ext fun a => PiLp.ext fun b => ?_
  exact eq_zero_of_inner_hermiteLp _ fun α => h α a b

def basis : HilbertBasis Index ℝ HZ :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_basisVec (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine eq_zero_of_inner_basisVec x fun i => ?_
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨i, rfl⟩))

theorem basis_apply (i : Index) : basis i = basisVec i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

instance : TopologicalSpace.SeparableSpace HZ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Plane.HS ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Plane.EucL2 ℝ)).toHomeomorph.isInducing.secondCountableTopology
  have : SecondCountableTopology HZ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Plane.HS ℝ)).toHomeomorph.isInducing.secondCountableTopology
  infer_instance

end Bost.KK.Bott11.Osc
