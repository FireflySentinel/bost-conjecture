module

public import Bost.Index.ResidualJetBounds
public import Bost.Index.Bridge

@[expose] public section

noncomputable section
open Set Function Filter
open scoped Classical ContDiff

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel

theorem clockJet_eq_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (ℤ → ℝ) → E} (h : ∀ w, OpenCuts w → f w = g w) (L : List ℤ) {v : ℤ → ℝ} (hv : OpenCuts v) :
    clockJet L f v = clockJet L g v := by
  induction L generalizing v with
  | nil => exact h v hv
  | cons i L ih =>
    simp only [clockJet,Gr.pd]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hv.perturb i] with t ht
    exact ih ht

end Bost.Index
