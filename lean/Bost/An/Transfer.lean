module

public import Bost.An.Finite.Start
public import Bost.An.Conn
public import Bost.Improve
public import Bost.TransferUniverse

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
open MeasureTheory
namespace Bost.An.Rows.Scale

variable {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
    (d : Scale L a M N ε) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : Chart H} {t : Fin x.m → ℝ} {P Q : Piece}

theorem four : 4 ≤ d.X^20 :=
  (show 4 ≤ d.X by linarith [d.eight]).trans
    ((pow_one d.X).symm.le.trans (d.scale.grow (show 1 ≤ 20 by decide)))

theorem transfer (hr : d.OnRange) {δ : ℝ} (he : 8*(2*ε) ≤ δ) :
    ∃ T : TransferData L a M (N+1) 20 δ, 4 ≤ T.Λ := by
  obtain ⟨B,hB⟩ := d.path.reg.bound_real
  refine ⟨{
    S := d.Index
    pt := d.baseIndex
    ref := d.odd
    pt_not_ref := d.even_blank d.blank_base
    z := d.label
    card_supp := fun i => d.support_z _ _
    κ := d.path.ker
    Λ := d.X^20
    two_le := le_trans (by norm_num) d.four
    Λ₁ := B
    bound := fun s i A hA => hB s i A hA
    cont := fun s i A hA => d.path.reg.cont A hA s i
    norm_le := fun t A _ _ _ h1 p hi hp => (d.path_valid hr A h1 p hi hp t).norm
    almost_idem := fun t A _ _ _ h1 p hi hp => (d.path_valid hr A h1 p hi hp t).bound
    start_nil := ?_
    start_single := ?_
    start_long := ?_
    prop := d.path_end.mono he
  },d.four⟩
  · intro i j
    rw [d.path_start,Pi.add_apply,WordKer.letter_nil,zero_add,
      WordKer.const_nil,oddPart,Proj.diag_apply]
  · intro g i j
    rw [d.path_start,Pi.add_apply,WordKer.letter_singleton,WordKer.const_cons,add_zero,
      corner,col_apply]
    by_cases hi : i = d.baseIndex <;> simp [hi]
  · intro g h l
    rw [d.path_start,Pi.add_apply,WordKer.letter_cons_cons,WordKer.const_cons,zero_add]

end Bost.An.Rows.Scale

namespace Bost.An
open Rows

def RangeIdentities :=
  ∀ {H : Type} [Group H] {L : WordLen H} {a M ε : ℝ} {N : ℕ} (d : Scale L a M N ε), d.OnRange

theorem weak_of_identities (hr : RangeIdentities) {H : Type} [Group H] (L : WordLen H) :
    TransferWeak L := by
  intro a M ha
  obtain ⟨N,hN⟩ := scales (connExists L) ha M
  refine ⟨N+1,fun ε hε => ?_⟩
  obtain ⟨d⟩ := hN (ε/16) (by positivity)
  exact d.transfer (hr d) (by linarith)

theorem transfer_of_identities (hr : RangeIdentities) (H : Type*) [Group H] (L : WordLen H) :
    TransferStatement L :=
  transfer_universe (fun _ _ l => transfer_of_weak l (weak_of_identities hr l)) H L

end Bost.An
