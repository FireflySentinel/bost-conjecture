module

public import Bost.Amenable.HigsonKasparovUnboundedOscillator

@[expose] public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (weightReal : ℕ → ℝ)

def realWeightEnergy (ν : Excitation) : ℝ :=
  2 * ∑ i ∈ ν.support, (weightReal i)^2*(ν i : ℝ)

theorem realWeightEnergy_nonneg (ν : Excitation) : 0 ≤ realWeightEnergy weightReal ν := by
  unfold realWeightEnergy
  positivity

def realWeightVector (ν : Excitation) : Vec ν.support.card :=
  WithLp.toLp 2 fun j => (weightReal (excitationCoordinate ν j) * Real.sqrt (2*(ν (excitationCoordinate ν j):ℝ)):ℝ)

theorem realWeightVector_norm_sq (ν : Excitation) :
    ‖realWeightVector weightReal ν‖^2 = realWeightEnergy weightReal ν := by
  rw [EuclideanSpace.norm_sq_eq (𝕜:=ℂ),realWeightEnergy,Finset.mul_sum]
  have hs (j : Fin ν.support.card) : ‖realWeightVector weightReal ν j‖^2 =
      2*((weightReal (excitationCoordinate ν j))^2*(ν (excitationCoordinate ν j):ℝ)) := by
    change ‖((weightReal (excitationCoordinate ν j) * Real.sqrt (2*(ν (excitationCoordinate ν j):ℝ)) : ℝ):ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hs]
  let F := fun i : ℕ => 2*((weightReal i)^2*(ν i:ℝ))
  change ∑ j : Fin ν.support.card, F (excitationCoordinate ν j) = ∑ j ∈ ν.support, F j
  calc
    _ = ∑ j : ν.support, F j.val := Fintype.sum_equiv (ν.support.orderIsoOfFin rfl).toEquiv
      (fun j => F (excitationCoordinate ν j)) (fun j => F j.val) (fun _ => rfl)
    _ = _ := Finset.sum_attach ν.support F

def realWeightBlock (ν : Excitation) : SpinOps ν.support.card := clOp (realWeightVector weightReal ν)

theorem realWeightBlock_star (ν : Excitation) : star (realWeightBlock weightReal ν) = realWeightBlock weightReal ν :=
  star_clOp _

theorem realWeightBlock_sq (ν : Excitation) :
    realWeightBlock weightReal ν * realWeightBlock weightReal ν = (realWeightEnergy weightReal ν) • (1 : SpinOps ν.support.card) :=
  (clOp_sq (realWeightVector weightReal ν)).trans (congrArg (fun r : ℝ => r • (1 : SpinOps ν.support.card)) (realWeightVector_norm_sq weightReal ν))

theorem realWeightBlock_norm_le (ν : Excitation) : ‖realWeightBlock weightReal ν‖ ≤ Real.sqrt (realWeightEnergy weightReal ν) := by
  have hE := realWeightEnergy_nonneg weightReal ν
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [pow_two,← CStarRing.norm_star_mul_self,realWeightBlock_star,realWeightBlock_sq,
    Real.sq_sqrt hE,norm_smul,Real.norm_eq_abs,abs_of_nonneg hE]
  exact mul_le_of_le_one_right hE (ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=ExcitationSpin ν))

theorem realWeightEnergy_pos (hweightReal : ∀ i, weightReal i ≠ 0) {ν : Excitation} (hν : ν ≠ 0) :
    0 < realWeightEnergy weightReal ν := by
  have hn : ν.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => hν (Finsupp.support_eq_empty.mp e))
  obtain ⟨i,hi⟩ := hn
  have hni : 0 < (ν i:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  apply mul_pos (by norm_num : 0 < (2:ℝ))
  exact (mul_pos (sq_pos_of_ne_zero (hweightReal i)) hni).trans_le
    (Finset.single_le_sum (f:=fun j => (weightReal j)^2*(ν j:ℝ)) (fun j _ => by positivity) hi)

theorem realWeightEnergy_mono (μ : ℕ → ℝ) (hweightRealμ : ∀ i, (weightReal i)^2 ≤ (μ i)^2) (ν : Excitation) :
    realWeightEnergy weightReal ν ≤ realWeightEnergy μ ν := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hweightRealμ i) (Nat.cast_nonneg _)

theorem realWeightEnergy_nat (weight : ℕ → ℕ) (ν : Excitation) :
    realWeightEnergy (fun i => Real.sqrt (weight i:ℝ)) ν = excitationEnergy weight ν := by
  unfold realWeightEnergy excitationEnergy
  simp only [Real.sq_sqrt (Nat.cast_nonneg _)]

theorem finite_realWeightEnergy_sublevel (hweightReal : ∀ i, 1 ≤ (weightReal i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (weightReal i)^2 ≤ R}.Finite) (R : ℝ) :
    {ν : Excitation | realWeightEnergy weightReal ν ≤ R}.Finite := by
  let w (i : ℕ) := ⌊(weightReal i)^2⌋₊
  have hw (i : ℕ) : 1 ≤ w i := by
    exact (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hweightReal i)
  have hwp (N : ℕ) : {i : ℕ | w i ≤ N}.Finite := by
    apply (hp ((N:ℝ)+1)).subset
    intro i hi
    have he := Nat.lt_floor_add_one ((weightReal i)^2)
    have hj : (w i:ℝ) ≤ N := by exact_mod_cast hi
    exact (lt_of_lt_of_le he (show (w i:ℝ)+1 ≤ (N:ℝ)+1 from by linarith)).le
  apply (finite_excitationEnergy_sublevel_of_proper_weight w hw hwp R).subset
  intro ν hν
  change excitationEnergy w ν ≤ R
  rw [← realWeightEnergy_nat]
  refine (realWeightEnergy_mono (fun i => Real.sqrt (w i:ℝ)) weightReal (fun i => ?_) ν).trans hν
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact Nat.floor_le (sq_nonneg _)

theorem realWeightEnergy_scale (c : ℝ) (ν : Excitation) :
    realWeightEnergy (fun i => c*weightReal i) ν = c^2*realWeightEnergy weightReal ν := by
  rw [realWeightEnergy,realWeightEnergy]
  calc
    _ = 2*∑ i ∈ ν.support, c^2*((weightReal i)^2*(ν i:ℝ)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem finite_realWeightEnergy_sublevel_of_lower_bound (c : ℝ) (hc : 0 < c)
    (hlower : ∀ i, c ≤ (weightReal i)^2)
    (hp : ∀ R : ℝ, {i : ℕ | (weightReal i)^2 ≤ R}.Finite) (R : ℝ) :
    {ν : Excitation | realWeightEnergy weightReal ν ≤ R}.Finite := by
  let μ (i : ℕ) := (Real.sqrt c)⁻¹*weightReal i
  have hμ (i : ℕ) : 1 ≤ (μ i)^2 := by
    change 1 ≤ ((Real.sqrt c)⁻¹*weightReal i)^2
    rw [mul_pow,inv_pow,Real.sq_sqrt hc.le]
    exact (le_inv_mul_iff₀ hc).mpr (by simpa only [mul_one] using hlower i)
  have hmp (s : ℝ) : {i : ℕ | (μ i)^2 ≤ s}.Finite := by
    apply (hp (c*s)).subset
    intro i hi
    change ((Real.sqrt c)⁻¹*weightReal i)^2 ≤ s at hi
    rw [mul_pow,inv_pow,Real.sq_sqrt hc.le] at hi
    exact (inv_mul_le_iff₀ hc).mp hi
  apply (finite_realWeightEnergy_sublevel μ hμ hmp (c⁻¹*R)).subset
  intro ν hν
  change realWeightEnergy (fun i => (Real.sqrt c)⁻¹*weightReal i) ν ≤ c⁻¹*R
  rw [realWeightEnergy_scale,inv_pow,Real.sq_sqrt hc.le]
  exact mul_le_mul_of_nonneg_left hν (inv_nonneg.mpr hc.le)

end Bost.Amenable.HigsonKasparov
