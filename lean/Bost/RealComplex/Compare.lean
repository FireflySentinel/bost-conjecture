module

public import Bost.RealComplex.Suspensions

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

local instance (priority := high) nextDecidableEq (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜]
    (J : Type) [DecidableEq J] : DecidableEq (Next 𝕜 J) :=
  inferInstanceAs (DecidableEq ((J ⊕ J) × BI 𝕜))

local instance (priority := high) doubleDecidableEq (J : Type) [DecidableEq J] :
    DecidableEq (J ⊕ J) := instDecidableEqSum

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N N' : Type} {n : ℕ}

theorem changeAxes_id {A : Type*} [TopologicalSpace A] {a : A} {M : Type} (p : Ω^ M A a) :
    Bost.Period.changeAxes (Equiv.refl M) p = p := GenLoop.ext _ _ fun _ => rfl

theorem changeAxes_comp {A : Type*} [TopologicalSpace A] {a : A} {M M' M'' : Type}
    (f : M ≃ M') (g : M' ≃ M'') (p : Ω^ M A a) :
    Bost.Period.changeAxes g (Bost.Period.changeAxes f p) =
      Bost.Period.changeAxes (f.trans g) p := GenLoop.ext _ _ fun _ => rfl

theorem susp_changeAxes {M M' : Type} (e : M ≃ M') (p : Cubes D ι M) :
    Cubes.susp (𝕜 := ℂ) (Bost.Period.changeAxes e p) =
      Bost.Period.changeAxes (Equiv.sumCongr e (Equiv.refl (B ℂ))) (Cubes.susp (𝕜 := ℂ) p) :=
  GenLoop.ext _ _ fun _ => rfl

theorem tens_changeAxes {M M' : Type} (p : Cubes D ι N) (e : M ≃ M') (Y : Cubes ℂ κ M) :
    tens p (Bost.Period.changeAxes e Y) =
      Bost.Period.changeAxes (Equiv.sumCongr (Equiv.refl N) e) (tens p Y) :=
  GenLoop.ext _ _ fun _ => rfl

def stepF {M M' : Type} (f : M ⊕ (Fin n ⊕ Unit) ≃ M') :
    M ⊕ (Fin (n + 2) ⊕ Unit) ≃ M' ⊕ B ℂ :=
  ((Equiv.sumCongr (Equiv.refl M) (stepAxes n)).trans
    (Equiv.sumAssoc M (Fin n ⊕ Unit) (B ℂ)).symm).trans (Equiv.sumCongr f (Equiv.refl (B ℂ)))

theorem bott_step {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L) (p : Cubes D ι N)
    (f : N ⊕ (Fin n ⊕ Unit) ≃ N') {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (q : Cubes D ρ N') (h : Stably q (Bost.Period.changeAxes f (tens p (qcube L hL)))) :
    Stably (Cubes.susp (𝕜 := ℂ) q)
      (Bost.Period.changeAxes (stepF f) (tens p (qcube (dblL L) (isCliff_dbl hL)))) := by
  have h₁ := Stably.susp (𝕜 := ℂ) h
  rw [susp_changeAxes] at h₁
  have h₂ : Stably (Cubes.susp (𝕜 := ℂ) (tens p (qcube L hL)))
      (tens (tens p (qcube L hL)) yOne) := by
    rw [susp_complex]
    exact (Stably.of_expands (expands_relabel _ _)).symm
  have h₃ := (tens_assoc p (qcube L hL) yOne).trans
    (Stably.changeAxes (Stably.tens p (step_bott hL)) (Equiv.sumAssoc N (Fin n ⊕ Unit) (B ℂ)).symm)
  rw [tens_changeAxes, changeAxes_comp] at h₃
  have h₄ := Stably.changeAxes (h₂.trans h₃) (Equiv.sumCongr f (Equiv.refl (B ℂ)))
  rw [changeAxes_comp] at h₄
  exact h₁.trans h₄

def octAxes (M : Type) : M ⊕ B ℝ ≃ (((M ⊕ B ℂ) ⊕ B ℂ) ⊕ B ℂ) ⊕ B ℂ :=
  stepF (n := 5) (stepF (n := 3) (stepF (n := 1) (Equiv.refl (M ⊕ (Fin 1 ⊕ Unit)))))

variable [NormedAlgebra ℝ D] [IsScalarTower ℝ ℂ D]

theorem bott_four (p : Cubes D ι N) :
    Stably
      (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) p))))
      (Bost.Period.changeAxes (octAxes N) (Cubes.susp (𝕜 := ℝ) p)) := by
  have h₀ : Stably (Cubes.susp (𝕜 := ℂ) p)
      (Bost.Period.changeAxes (Equiv.refl (N ⊕ B ℂ)) (tens p (qcube oneL isCliff_one))) := by
    rw [changeAxes_id, susp_complex]
    exact (Stably.of_expands (expands_relabel _ _)).symm
  have h₁ := bott_step isCliff_one p (Equiv.refl (N ⊕ (Fin 1 ⊕ Unit)))
    (Cubes.susp (𝕜 := ℂ) p) h₀
  have h₂ := bott_step (isCliff_dbl isCliff_one) p
    (stepF (n := 1) (Equiv.refl (N ⊕ (Fin 1 ⊕ Unit))))
    (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) p)) h₁
  have h₃ := bott_step (isCliff_dbl (isCliff_dbl isCliff_one)) p
    (stepF (n := 3) (stepF (n := 1) (Equiv.refl (N ⊕ (Fin 1 ⊕ Unit)))))
    (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) (Cubes.susp (𝕜 := ℂ) p))) h₂
  have h₄ : Stably (tens p (qcube (dblL (dblL (dblL oneL)))
      (isCliff_dbl (isCliff_dbl (isCliff_dbl isCliff_one))))) (Cubes.susp (𝕜 := ℝ) p) := by
    change Stably (tens p (qcube L3 isCliff_L3)) _
    rw [susp_real]
    exact (Stably.tens p qcube_oct).trans (Stably.of_expands (expands_relabel _ _))
  exact h₃.trans (Stably.changeAxes h₄ (octAxes N))

end Bost.RealComplex
