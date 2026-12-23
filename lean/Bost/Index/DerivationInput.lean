module

public import Bost.Index.Derivation
public import Bost.Index.ConcatTransport

@[expose] public section

noncomputable section
open Function

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact

def tailFix (n : ℤ) (w : ℤ → ℝ) : ℤ → ℝ := fun i => if i ≤ n then w i else w n + (i - n)

def OpenTo (n : ℤ) (w : ℤ → ℝ) : Prop := OpenCuts (tailFix n w)

namespace Setting

variable {X 𝒟 : Type*} [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟]

structure InputForm (n : WithTop ℕ∞) (f : Form X 𝒟) : Prop where
  smooth : ∀ L, FiniteJumps L → GCD n (f L)
  lab : ∀ L L' : ℤ → X, (∀ i ≤ (0 : ℤ), L i = L' i) → f L = f L'
  past : ∀ L w w', (∀ i ≤ (0 : ℤ), w i = w' i) → f L w = f L w'
  deg : ∀ L w J, (∃ x ∈ J, (0 : ℤ) < x) → f L w J = 0
  compat : ∀ p ≤ (0 : ℤ), ∀ (c : X) L w, FiniteJumps L → OpenTo 0 w →
    pull ((Reidx.shift 1).comp (Reidx.degen p)) (f (insL p c (drop 1 L))) w = f L w
  bdd : ∀ J, ∃ M, ∀ L w, FiniteJumps L → Concat.MonoTo 0 w → ‖f L w J‖ ≤ M
  bdd_pd : ∀ J, ∃ M, ∀ L w i, FiniteJumps L → Concat.MonoTo 0 w →
    ‖pd i (fun w => f L w J) w‖ ≤ M

end Setting

end Bost.Index
