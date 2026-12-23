module

public import Bost.Amenable.HigsonKasparovSpinor
public import Bost.Amenable.HigsonKasparovEnergy

@[expose] public noncomputable section

namespace Bost.Amenable.HigsonKasparov

abbrev Excitation := ℕ →₀ ℕ

abbrev ExcitationSpin (ν : Excitation) := Fock ν.support.card

def excitationEnergy (weight : ℕ → ℕ) (ν : Excitation) : ℝ :=
  2 * ∑ i ∈ ν.support, (weight i : ℝ) * (ν i : ℝ)

theorem excitationEnergy_nonneg (weight : ℕ → ℕ) (ν : Excitation) : 0 ≤ excitationEnergy weight ν := by
  unfold excitationEnergy
  positivity

def excitationCoordinate (ν : Excitation) (i : Fin ν.support.card) : ℕ :=
  (ν.support.orderIsoOfFin rfl i).val

def excitationVector (weight : ℕ → ℕ) (ν : Excitation) : Vec ν.support.card :=
  WithLp.toLp 2 fun j => ((Real.sqrt (2*(weight (excitationCoordinate ν j):ℝ)*
    (ν (excitationCoordinate ν j):ℝ))):ℂ)

theorem excitationVector_norm_sq (weight : ℕ → ℕ) (ν : Excitation) :
    ‖excitationVector weight ν‖^2 = excitationEnergy weight ν := by
  rw [EuclideanSpace.norm_sq_eq (𝕜:=ℂ),excitationEnergy,Finset.mul_sum]
  have hsum (j : Fin ν.support.card) : ‖excitationVector weight ν j‖^2 =
      2 * ((weight (excitationCoordinate ν j):ℝ)*(ν (excitationCoordinate ν j):ℝ)) := by
    change ‖((Real.sqrt (2*(weight (excitationCoordinate ν j):ℝ)*(ν (excitationCoordinate ν j):ℝ))):ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),mul_assoc]
  simp_rw [hsum]
  let G := fun i : ℕ => 2*((weight i:ℝ)*(ν i:ℝ))
  change ∑ j : Fin ν.support.card, G (excitationCoordinate ν j) = ∑ j ∈ ν.support, G j
  calc
    _ = ∑ j : ν.support, G j.val := Fintype.sum_equiv (ν.support.orderIsoOfFin rfl).toEquiv
      (fun j => G (excitationCoordinate ν j)) (fun j => G j.val) (fun _ => rfl)
    _ = _ := Finset.sum_attach ν.support G

def excitationOperator (weight : ℕ → ℕ) (ν : Excitation) : SpinOps ν.support.card :=
  clOp (excitationVector weight ν)

theorem excitationOperator_sq (weight : ℕ → ℕ) (ν : Excitation) :
    excitationOperator weight ν * excitationOperator weight ν =
    excitationEnergy weight ν • (1 : SpinOps ν.support.card) :=
  (clOp_sq (excitationVector weight ν)).trans
    (congrArg (fun r : ℝ => r • (1 : SpinOps ν.support.card)) (excitationVector_norm_sq weight ν))

theorem excitationOperator_star (weight : ℕ → ℕ) (ν : Excitation) :
    star (excitationOperator weight ν) = excitationOperator weight ν := star_clOp _

theorem excitationOperator_odd (weight : ℕ → ℕ) (ν : Excitation) :
    spinParity ν.support.card * excitationOperator weight ν =
      -(excitationOperator weight ν * spinParity ν.support.card) := spinParity_clOp _

theorem finite_excitationEnergy_sublevel (weight : ℕ → ℕ) (hw : ∀ i, i+1 ≤ weight i) (R : ℝ) :
    {ν : Excitation | excitationEnergy weight ν ≤ R}.Finite := by
  let N := ⌈max 0 R⌉₊
  refine Set.Finite.of_finite_image (f:=fun ν : Excitation => ((ν,∅):Occupation)) ?_
    (fun _ _ _ _ h => congrArg Prod.fst h)
  apply (finite_energy_sublevel weight hw N).subset
  rintro _ ⟨ν,hν,rfl⟩
  have he : excitationEnergy weight ν = 2 * (occupationEnergy weight (ν,∅) : ℝ) := by
    simp [occupationEnergy,excitationEnergy]
  change excitationEnergy weight ν ≤ R at hν
  have hn : R ≤ (N:ℝ) := (le_max_right 0 R).trans (Nat.le_ceil _)
  have hh : (occupationEnergy weight (ν,∅) : ℝ) ≤ (N:ℝ) := by
    rw [he] at hν
    nlinarith [Nat.cast_nonneg (α:=ℝ) (occupationEnergy weight (ν,∅))]
  exact_mod_cast hh

end Bost.Amenable.HigsonKasparov
