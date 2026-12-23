module

public import Bost.Graph.Bott.Props

@[expose] public section

noncomputable section
open scoped unitInterval
open Matrix

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

namespace ExactPart

theorem continuous_Psi : Continuous Psi := by
  unfold Psi
  exact continuous_ramp.comp (continuous_const.sub (continuous_const.mul continuous_abs))

section Generic

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type*} {W : Type*} [TopologicalSpace W]

theorem continuous_skron {κ : Type*} {p : W → Matrix ι ι R} {e : W → Matrix κ κ ℂ}
    (hp : Continuous p) (he : Continuous e) : Continuous fun w => skron (p w) (e w) :=
  continuous_matrix fun x y => (he.matrix_elem x.2 y.2).smul (hp.matrix_elem x.1 y.1)

theorem continuous_diagR [DecidableEq ι] {D : W → ι → ℝ} (hD : ∀ i, Continuous fun w => D w i) :
    Continuous fun w => (diagR (D w) : Matrix ι ι R) :=
  Continuous.matrix_diagonal (continuous_pi fun i =>
    (continuous_algebraMap ℂ R).comp (Complex.continuous_ofReal.comp (hD i)))

variable [Fintype ι] [DecidableEq ι]

theorem continuous_clutchE {v : W → Matrix ι ι R} {D : W → ι → ℝ}
    {y y' : W → Matrix (Fin cdim) (Fin cdim) ℂ} (hv : Continuous v)
    (hD : ∀ i, Continuous fun w => D w i) (hy : Continuous y) (hy' : Continuous y') :
    Continuous fun w => clutchE (v w) (D w) (y w) (y' w) := by
  have hu : ∀ {z : W → Matrix (Fin cdim) (Fin cdim) ℂ}, Continuous z →
      Continuous fun w => bottU (v w) (D w) (z w) := fun hz => by
    simp only [bottU]
    exact continuous_const.add
      (continuous_skron ((continuous_diagR hD).mul hv) (hz.sub continuous_const))
  have hc := Continuous.clutch (hu hy) (hu hy')
  exact continuous_matrix fun κ μ => (hc.matrix_elem κ.2.1 μ.2.1).matrix_elem _ _

theorem continuous_step {v : W → Matrix ι ι R} {D H : W → ι → ℝ}
    {y y' : W → Matrix (Fin cdim) (Fin cdim) ℂ} (hv : Continuous v)
    (hD : ∀ i, Continuous fun w => D w i) (hH : ∀ i, Continuous fun w => H w i)
    (hy : Continuous y) (hy' : Continuous y') :
    Continuous fun w => step (v w) (D w) (H w) (y w) (y' w) := by
  have hd : Continuous fun w => (diagR (fun κ : ι × BI ℂ => H w κ.1) : Matrix _ _ R) :=
    continuous_diagR fun κ => hH κ.1
  simp only [step]
  exact continuous_const.add
    ((hd.mul ((continuous_clutchE hv hD hy hy').sub continuous_const)).mul hd)

end Generic

end ExactPart

open ExactPart

universe v

theorem towerContinuous : TowerContinuous.{v} := by
  intro R _ _ ι _ _ ρ Z _ a sh ha hsh k
  induction k with
  | zero => exact ha.comp continuous_fst
  | succ k ih =>
    have hb : Continuous fun p : Z × (axis ℂ 0 (k + 1) → I) => bottParam ρ p.2 :=
      (coord ℂ).continuous.comp ((continuous_pairRight ρ).comp continuous_snd)
    simp only [tower]
    exact continuous_step (ih.comp (continuous_fst.prodMk (continuous_pairLeft.comp continuous_snd)))
      (fun κ => continuous_ramp.comp (((hsh k (orig k κ)).comp continuous_fst).sub
        (continuous_snd.comp hb)))
      (fun κ => continuous_Psi.comp ((continuous_snd.comp hb).sub
        ((hsh k (orig k κ)).comp continuous_fst)))
      (BottData.cont_Y.comp (continuous_fst.comp hb)) (BottData.cont_Y'.comp (continuous_fst.comp hb))

end Bost.Graph.Bott
