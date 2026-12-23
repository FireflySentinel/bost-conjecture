module

public import Bost.LocallyCompact.WeightedBanachPair

@[expose] public section

noncomputable section

open Bost.Analytic

namespace Bost.Lafforgue

section Pair

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (P : Y →L[ℂ] X →L[ℂ] ℂ)
  (D : Submodule ℂ (X × X))

def pairingDualGraph : Submodule ℂ (Y × Y) where
  carrier := {y | ∀ x ∈ D, P y.2 x.1 = P y.1 x.2}
  add_mem' := by
    intro y z hy hz x hx
    change P (y.2+z.2) x.1 = P (y.1+z.1) x.2
    rw [map_add, map_add, add_apply, add_apply, hy x hx, hz x hx]
  zero_mem' := by
    intro x hx
    change P 0 x.1 = P 0 x.2
    rw [map_zero, zero_apply, zero_apply]
  smul_mem' := by
    intro a y hy x hx
    change P (a • y.2) x.1 = P (a • y.1) x.2
    rw [map_smul, map_smul, smul_apply, smul_apply, hy x hx]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem isClosed_pairingDualGraph : IsClosed (pairingDualGraph P D : Set (Y × Y)) := by
  have he : (pairingDualGraph P D : Set (Y × Y)) = ⋂ x : D, {y | P y.2 x.val.1 = P y.1 x.val.2} := by
    ext y
    exact ⟨fun hy => Set.mem_iInter.mpr fun x => hy x.val x.property, fun hy x hx => Set.mem_iInter.mp hy ⟨x,hx⟩⟩
  rw [he]
  apply isClosed_iInter
  intro x
  exact isClosed_eq ((P.flip x.val.1).continuous.comp continuous_snd)
      ((P.flip x.val.2).continuous.comp continuous_fst)

variable (E : Submodule ℂ (Y × Y))

def graphPairingCLM : E →L[ℂ] D →L[ℂ] ℂ :=
  P.bilinearComp ((ContinuousLinearMap.fst ℂ Y Y).comp E.subtypeL)
    ((ContinuousLinearMap.fst ℂ X X).comp D.subtypeL)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem graphPairingCLM_apply (x : E) (y : D) :
    graphPairingCLM P D E x y = P x.val.1 y.val.1 := rfl

omit [CompleteSpace X] [CompleteSpace Y] in
theorem graphPairingCLM_bound (hP : ‖P‖ ≤ 1) (x : E) (y : D) :
    ‖graphPairingCLM P D E x y‖ ≤ ‖x‖ * ‖y‖ := by
  change ‖P x.val.1 y.val.1‖ ≤ ‖x‖ * ‖y‖
  have h := (P.le_opNorm₂ x.val.1 y.val.1).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hP) (norm_nonneg _))
  exact h.trans (mul_le_mul (norm_fst_le x.val) (norm_fst_le y.val) (norm_nonneg _) (norm_nonneg _))

def graphBanachPair (hP : ‖P‖ ≤ 1) (hD : IsClosed (D : Set (X × X)))
    (hE : IsClosed (E : Set (Y × Y))) : BanachPair ℂ ℂ where
  Left := E
  Right := D
  leftComplete := hE.completeSpace_coe
  rightComplete := hD.completeSpace_coe
  left := ContinuousLinearMap.lsmul ℂ ℂ
  right := ContinuousLinearMap.lsmul ℂ ℂ
  pairing := graphPairingCLM P D E
  left_mul a b x := mul_smul a b x
  right_mul a b x := by
    change (a*b) • x = b • (a • x)
    rw [mul_comm, mul_smul]
  pairing_left a x y := by
    change graphPairingCLM P D E (a • x) y = _
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
  pairing_right a x y := by
    change graphPairingCLM P D E x (a • y) = _
    rw [map_smul, smul_eq_mul, mul_comm]
  pairing_bound := graphPairingCLM_bound P D E hP

end Pair

end Bost.Lafforgue
