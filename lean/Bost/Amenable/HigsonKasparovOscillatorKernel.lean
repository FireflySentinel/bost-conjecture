module

public import Bost.Amenable.HigsonKasparovOscillator
public import Bost.Amenable.HigsonKasparovVacuum

@[expose] public noncomputable section

open scoped lp InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (weight : ℕ → ℕ)

theorem excitationEnergy_zero : excitationEnergy weight 0 = 0 := by simp [excitationEnergy]

theorem excitationEnergy_pos (hw : ∀ i, 1 ≤ weight i) {ν : Excitation} (hν : ν ≠ 0) :
    0 < excitationEnergy weight ν := by
  have hn : ν.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => hν (Finsupp.support_eq_empty.mp e))
  obtain ⟨i,hi⟩ := hn
  have hni : 0 < (ν i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hwi : 0 < (weight i : ℝ) := Nat.cast_pos.mpr (hw i)
  apply mul_pos (by norm_num : 0 < (2:ℝ))
  exact (mul_pos hwi hni).trans_le
    (Finset.single_le_sum (f:=fun j => (weight j:ℝ)*(ν j:ℝ)) (fun j _ => by positivity) hi)

theorem excitationOperator_zero : excitationOperator weight 0 = 0 := by
  have h : excitationVector weight 0 = 0 := by
    ext i
    simp [excitationVector]
  rw [excitationOperator,h]
  exact (clOpRealLinear _).map_zero

theorem oscillatorBlockTransform_zero : oscillatorBlockTransform weight 0 = 0 := by
  rw [oscillatorBlockTransform,excitationOperator_zero]
  exact smul_zero (A:=SpinOps ((0 : Excitation).support.card))
    ((Real.sqrt (1+excitationEnergy weight 0))⁻¹)

def oscillatorVacuum : ExcitationHilbert :=
  lp.single 2 (0 : Excitation) (vacuum ((0 : Excitation).support.card))

theorem oscillatorVacuum_norm : ‖oscillatorVacuum‖ = 1 := by
  rw [oscillatorVacuum,lp.norm_single,norm_vacuum]
  norm_num

theorem oscillatorTransform_vacuum : oscillatorTransform weight oscillatorVacuum = 0 := by
  apply lp.ext
  funext i
  change oscillatorBlockTransform weight i (oscillatorVacuum i) = 0
  by_cases hi : i = 0
  · subst i
    rw [oscillatorBlockTransform_zero,zero_apply]
  · rw [oscillatorVacuum,lp.single_apply_ne _ _ _ hi,map_zero]

theorem oscillatorBlockTransform_injective (hw : ∀ i, 1 ≤ weight i) {ν : Excitation} (hν : ν ≠ 0) :
    Function.Injective (oscillatorBlockTransform weight ν) := by
  apply (injective_iff_map_eq_zero (f:=oscillatorBlockTransform weight ν)).mpr
  intro x hx
  have he := congrArg (fun T : SpinOps ν.support.card => T x) (oscillatorBlockTransform_sq weight ν)
  change oscillatorBlockTransform weight ν (oscillatorBlockTransform weight ν x) =
    x - ((1+excitationEnergy weight ν)⁻¹ : ℝ) • x at he
  rw [hx,map_zero] at he
  have hQ : (1+excitationEnergy weight ν)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [excitationEnergy_pos weight hw hν])
  have h : (1-(1+excitationEnergy weight ν)⁻¹ : ℝ) • x = 0 := by
    rw [sub_smul,one_smul]
    exact he.symm
  exact (smul_eq_zero.mp h).resolve_left (sub_pos.mpr hQ).ne'

theorem Fock_zero_repr (x : ExcitationSpin 0) : x = x ∅ • vacuum ((0 : Excitation).support.card) := by
  ext S
  have hs : S = ∅ := by
    have hcard : (0 : Excitation).support.card = 0 := by simp
    ext i
    exact (Nat.not_lt_zero i.val (hcard ▸ i.isLt)).elim
  subst S
  change x ∅ = x ∅ * EuclideanSpace.single (∅ : Finset (Fin ((0:Excitation).support.card))) (1:ℂ) ∅
  rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, mul_one]

theorem oscillatorTransform_kernel (hw : ∀ i, 1 ≤ weight i) (x : ExcitationHilbert) :
    oscillatorTransform weight x = 0 ↔ ∃ c : ℂ, x = c • oscillatorVacuum := by
  constructor
  · intro hx
    refine ⟨x 0 ∅,?_⟩
    apply lp.ext
    funext i
    by_cases hi : i = 0
    · subst i
      change x 0 = x 0 ∅ • lp.single 2 (0 : Excitation) (vacuum ((0 : Excitation).support.card)) 0
      rw [lp.single_apply_self]
      exact Fock_zero_repr (x 0)
    · have hzero : oscillatorBlockTransform weight i (x i) = 0 :=
        congrArg (fun y : ExcitationHilbert => y i) hx
      have hx0 : x i = 0 := oscillatorBlockTransform_injective weight hw hi (hzero.trans
        (map_zero (oscillatorBlockTransform weight i)).symm)
      change x i = x 0 ∅ • lp.single 2 (0 : Excitation) (vacuum ((0 : Excitation).support.card)) i
      rw [lp.single_apply_ne _ _ _ hi,smul_zero,hx0]
  · rintro ⟨c,rfl⟩
    rw [map_smul,oscillatorTransform_vacuum,smul_zero]

end Bost.Amenable.HigsonKasparov
