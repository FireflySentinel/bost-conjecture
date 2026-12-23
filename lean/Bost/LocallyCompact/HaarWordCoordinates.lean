module

public import Bost.LocallyCompact.HaarWords

@[expose] public section

noncomputable section
open MeasureTheory

namespace Bost.LocallyCompact.HaarWords

variable {G : Type*} [MeasurableSpace G]

def wordAppend (m n : ℕ) : ((Fin m → HaarLabel G) × (Fin n → HaarLabel G)) ≃ᵐ (Fin (m+n) → HaarLabel G) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => HaarLabel G)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => HaarLabel G) finSumFinEquiv)

theorem wordAppend_eq_append (m n : ℕ) (z : (Fin m → HaarLabel G) × (Fin n → HaarLabel G)) :
    wordAppend m n z = Fin.append z.1 z.2 := by
  funext i
  induction i using Fin.addCases with
  | left i => rw [← finSumFinEquiv_apply_left i,wordAppend,MeasurableEquiv.trans_apply,
      MeasurableEquiv.piCongrLeft_apply_apply]; simp only [finSumFinEquiv_apply_left,Fin.append_left]; rfl
  | right i => rw [← finSumFinEquiv_apply_right i,wordAppend,MeasurableEquiv.trans_apply,
      MeasurableEquiv.piCongrLeft_apply_apply]; simp only [finSumFinEquiv_apply_right,Fin.append_right]; rfl

theorem measurePreserving_wordAppend (ν : Measure (HaarLabel G)) [SigmaFinite ν] (m n : ℕ) :
    MeasurePreserving (wordAppend (G := G) m n) ((wordMeasure ν m).prod (wordMeasure ν n))
      (wordMeasure ν (m+n)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (m+n) => ν) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ν))

end Bost.LocallyCompact.HaarWords
