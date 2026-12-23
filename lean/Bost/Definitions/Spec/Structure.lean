module

public import Definitions.Spec.Cube

@[expose] public section

open scoped unitInterval Topology

noncomputable section

namespace Bost.Spec

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix

open scoped Topology.Homotopy

variable {N : Type} [Fintype N]


variable [BottData 𝕜]

abbrev B (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] := Fin (BottData.d 𝕜) ⊕ Unit

def coord (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] : Euclid (B 𝕜) ≃ₜ BR 𝕜 :=
  (Homeomorph.sumArrowHomeomorphProdArrow.trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique Unit ℝ))).trans
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero)

def scaledCoordinates (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] :
    {f : Euclid (B 𝕜) ≃ₜ BR 𝕜 // ∀ v, 1/2 ≤ ‖v‖ → 1 ≤ ‖f v‖} := by
  refine ⟨coord 𝕜, ?_⟩
  intro v h
  change 1 ≤ ‖(2 : ℝ) • ((fun i => v (.inl i)),v (.inr ()))‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2),Prod.norm_def]
  have e : ‖v‖ ≤ max ‖fun i => v (.inl i)‖ ‖v (.inr ())‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    rintro (i|⟨⟩)
    · exact le_trans (norm_le_pi_norm (fun i => v (.inl i)) i) (le_max_left _ _)
    · exact le_max_right _ _
  linarith

abbrev Next (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (ι : Type) := (ι ⊕ ι) × BI 𝕜

end Bost.Spec
