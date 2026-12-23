module

public import Bost.Amenable.Spinor
public import Bost.Amenable.HermiteLadder
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

@[expose] public section

noncomputable section
open scoped InnerProductSpace ComplexConjugate

namespace Bost.Amenable

variable {m : ℕ}

def excitationWeight (n : Fin m → ℕ) : Vec m := WithLp.toLp 2 fun j => ((Real.sqrt (2*n j) : ℝ) : ℂ)

def excitationEnergy (n : Fin m → ℕ) : ℝ := 2 * ∑ j, (n j : ℝ)

theorem excitationEnergy_nonneg (n : Fin m → ℕ) : 0 ≤ excitationEnergy n := by unfold excitationEnergy; positivity

theorem excitationWeight_norm_sq (n : Fin m → ℕ) : ‖excitationWeight n‖ ^ 2 = excitationEnergy n := by
  rw [PiLp.norm_sq_eq_of_L2,excitationEnergy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change ‖((Real.sqrt (2*n j) : ℝ) : ℂ)‖ ^ 2 = 2*(n j : ℝ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

theorem excitationWeight_inner (n : Fin m → ℕ) : ⟪excitationWeight n,excitationWeight n⟫_ℂ = ((excitationEnergy n : ℝ) : ℂ) := by
  rw [PiLp.inner_apply,excitationEnergy,Finset.mul_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [RCLike.inner_apply]
  change ((Real.sqrt (2*n j) : ℝ) : ℂ) * conj (((Real.sqrt (2*n j) : ℝ) : ℂ)) = ((2*(n j : ℝ):ℝ):ℂ)
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]

theorem cl_square (v : Vec m) : cl v * cl v = ⟪v,v⟫_ℂ • 1 := by
  have h := cl_mul_cl v v
  rw [add_smul] at h
  apply smul_right_injective (Module.End ℂ (Fock m)) (show (2:ℂ) ≠ 0 by norm_num)
  simpa only [two_smul] using h

def excitationOperator (n : Fin m → ℕ) : Module.End ℂ (Fock m) := cl (excitationWeight n)

theorem excitationOperator_square (n : Fin m → ℕ) : excitationOperator n * excitationOperator n = ((excitationEnergy n : ℝ) : ℂ) • 1 := by
  rw [excitationOperator,cl_square,excitationWeight_inner]

theorem excitationOperator_selfAdjoint (n : Fin m → ℕ) (x y : Fock m) : ⟪excitationOperator n x,y⟫_ℂ = ⟪x,excitationOperator n y⟫_ℂ := inner_cl _ _ _

theorem excitationOperator_odd (n : Fin m → ℕ) : par m * excitationOperator n = -(excitationOperator n * par m) := par_cl _

def excitationActive (n : Fin m → ℕ) : Finset (Fin m) := Finset.univ.filter fun j => n j ≠ 0

def excitationSubspace (n : Fin m → ℕ) : Submodule ℂ (Fock m) :=
  Submodule.span ℂ {v | ∃ L : Finset (Fin m), L ⊆ excitationActive n ∧ eK L = v}

theorem excitationOperator_basis (n : Fin m → ℕ) (L : Finset (Fin m)) :
    excitationOperator n (eK L) = ∑ j, (((Real.sqrt (2*n j) : ℝ) : ℂ)) • (cr j (eK L)+an j (eK L)) := by
  simp only [excitationOperator,cl,crv_apply,anv,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_add_distrib,smul_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  change conj (((Real.sqrt (2*n j) : ℝ) : ℂ)) • an j (eK L) = _
  rw [Complex.conj_ofReal]

theorem excitationOperator_preserves (n : Fin m → ℕ) (x : Fock m) (hx : x ∈ excitationSubspace n) : excitationOperator n x ∈ excitationSubspace n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L,hL,rfl⟩ := hx
    rw [excitationOperator_basis]
    apply Submodule.sum_mem _
    intro j hj
    by_cases hn : n j = 0
    · simp [hn]
    · apply Submodule.smul_mem _
      apply Submodule.add_mem _
      · rw [cr_eK]
        split_ifs with hjL
        · exact (excitationSubspace n).zero_mem
        · apply (excitationSubspace n).smul_mem
          exact Submodule.subset_span ⟨insert j L,Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,hn⟩,hL⟩,rfl⟩
      · rw [an_eK]
        split_ifs with hjL
        · apply (excitationSubspace n).smul_mem
          exact Submodule.subset_span ⟨L.erase j,(Finset.erase_subset _ _).trans hL,rfl⟩
        · exact (excitationSubspace n).zero_mem
  | zero => rw [map_zero]; exact (excitationSubspace n).zero_mem
  | add x y hx hy hx' hy' => rw [map_add]; exact (excitationSubspace n).add_mem hx' hy'
  | smul a x hx hx' => rw [map_smul]; exact (excitationSubspace n).smul_mem a hx'

end Bost.Amenable
