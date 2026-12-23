module

public import Bost.Index.LayerJetBounds
public import Bost.Connection.Transport
public import Bost.LocallyCompact.CosetFieldJetControl

@[expose] public section

noncomputable section
open Set MeasureTheory Metric
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Cn Bost.LocallyCompact

theorem clockJet_sum {I : Type*} (S : Finset I) (l : List ℤ) (f : I → (ℤ → ℝ) → ℝ) (hf : ∀ i ∈ S, CD ∞ (f i)) :
    clockJet l (fun v => ∑ i ∈ S, f i v) = fun v => ∑ i ∈ S, clockJet l (f i) v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [clockJet,ih]
    funext v
    exact pd_sum (fun j hj => (clockJet_cd l (hf j hj)).of_le (by simp)) i v

end Bost.Index
