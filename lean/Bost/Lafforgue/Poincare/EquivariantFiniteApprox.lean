module

public import Bost.Lafforgue.Poincare.EquivariantFiniteSandwich
public import Bost.Lafforgue.Poincare.EquivariantRankSum

@[expose] public section

open Set Filter Topology ContinuousLinearMap

namespace Bost.Lafforgue

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem AnticommutatorOn.exists_regularized_approx_explicit {D : Submodule ℂ (X × X)} {S B : X →L[ℂ] X}
    (hS : AnticommutatorOn D S B) (hSc : IsCompactOperator S) (hBc : IsCompactOperator B)
    (P C' L : ℕ → X →L[ℂ] X) {M : ℝ} (hM : ∀ n, ‖P n‖ ≤ M)
    (hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (hD : ∀ y, Tendsto (fun n => compactDualMap (P n) y) atTop (𝓝 y))
    (hC : Tendsto C' atTop (𝓝 0))
    (hL : ∀ n x, (P n x,L n x) ∈ D)
    (hR : ∀ n, ∀ x ∈ D, P n x.2 = (L n-C' n) x.1)
    (D' : (X →L[ℂ] X) → Prop)
    (hRank : ∀ ε, 0 < ε → ∃ R : X →L[ℂ] X, D' R ∧ ‖S-R‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (R : X →L[ℂ] X), D' R ∧ ‖S-(P n).comp (R.comp (P n))‖ ≤ ε ∧
      ‖B-((L n).comp (R.comp (P n))+(P n).comp (R.comp (L n-C' n)))‖ ≤ ε := by
  let G := fun n => (P n).comp (B.comp (P n)) + (C' n).comp (S.comp (P n)) - (P n).comp (S.comp (C' n))
  have h := bounded_smoothing_sandwich_tendsto S B hSc hBc P C' (.of_forall hM) hP hD hC
  have h₁ := Metric.tendsto_nhds.1 h.1 (ε/2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.1 h.2 (ε/2) (half_pos hε)
  obtain ⟨n,hn₁,hn₂⟩ := (h₁.and h₂).exists
  rw [dist_comm,dist_eq_norm] at hn₁ hn₂
  let C := ‖P n‖^2 + ‖L n‖*‖P n‖ + ‖P n‖*‖L n-C' n‖ + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  let δ := ε/(2*C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R,hRank',hErr⟩ := hRank δ hδ
  refine ⟨n,R,hRank',?_ ,?_⟩
  · have he : S-(P n).comp (R.comp (P n)) =
        S-(P n).comp (S.comp (P n)) + (P n).comp ((S-R).comp (P n)) := by
      ext x
      simp only [sub_apply,add_apply,comp_apply,map_sub]
      abel
    rw [he]
    have hb : ‖(P n).comp ((S-R).comp (P n))‖ ≤ ε/2 := by
      calc _ ≤ ‖P n‖*‖(S-R).comp (P n)‖ := opNorm_comp_le _ _
        _ ≤ ‖P n‖*(‖S-R‖*‖P n‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ δ*C := by
          calc _ ≤ ‖P n‖*(δ*‖P n‖) := by gcongr
            _ = δ*(‖P n‖^2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [C]; nlinarith [norm_nonneg (L n),norm_nonneg (P n),norm_nonneg (L n-C' n)]) hδ.le
        _ = ε/2 := by dsimp [δ]; field_simp
    exact (norm_add_le _ _).trans (by linarith)
  · have he : B-((L n).comp (R.comp (P n))+(P n).comp (R.comp (L n-C' n))) =
        B-G n + ((L n).comp ((S-R).comp (P n))+(P n).comp ((S-R).comp (L n-C' n))) := by
      dsimp [G]
      rw [← hS.smoothing_sandwich (hL n) (hR n)]
      apply ContinuousLinearMap.ext
      intro x
      simp only [sub_apply,add_apply,comp_apply,map_sub]
      abel
    rw [he]
    have hb : ‖(L n).comp ((S-R).comp (P n))+(P n).comp ((S-R).comp (L n-C' n))‖ ≤ ε/2 := by
      calc _ ≤ ‖(L n).comp ((S-R).comp (P n))‖ + ‖(P n).comp ((S-R).comp (L n-C' n))‖ := norm_add_le _ _
        _ ≤ ‖L n‖*‖(S-R).comp (P n)‖+‖P n‖*‖(S-R).comp (L n-C' n)‖ :=
          add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
        _ ≤ ‖L n‖*(‖S-R‖*‖P n‖)+‖P n‖*(‖S-R‖*‖L n-C' n‖) := by gcongr <;> exact opNorm_comp_le _ _
        _ ≤ δ*C := by
          calc _ ≤ ‖L n‖*(δ*‖P n‖)+‖P n‖*(δ*‖L n-C' n‖) := by gcongr
            _ = δ*(‖L n‖*‖P n‖+‖P n‖*‖L n-C' n‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [C]; nlinarith [sq_nonneg ‖P n‖]) hδ.le
        _ = ε/2 := by dsimp [δ]; field_simp
    exact (norm_add_le _ _).trans (by linarith)

theorem AnticommutatorOn.exists_regularized_approx {D : Submodule ℂ (X × X)} {S B : X →L[ℂ] X}
    (hS : AnticommutatorOn D S B) (hSc : IsCompactOperator S) (hBc : IsCompactOperator B)
    (P C' L : ℕ → X →L[ℂ] X) {M : ℝ} (hM : ∀ n, ‖P n‖ ≤ M)
    (hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (hD : ∀ y, Tendsto (fun n => compactDualMap (P n) y) atTop (𝓝 y))
    (hC : Tendsto C' atTop (𝓝 0))
    (hL : ∀ n x, (P n x,L n x) ∈ D)
    (hR : ∀ n, ∀ x ∈ D, P n x.2 = (L n-C' n) x.1)
    (D' : (X →L[ℂ] X) → Prop)
    (hRank : ∀ ε, 0 < ε → ∃ R : X →L[ℂ] X, D' R ∧ ‖S-R‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (R E : X →L[ℂ] X), D' R ∧ ‖S-(P n).comp (R.comp (P n))‖ ≤ ε ∧ ‖E‖ ≤ ε ∧
      AnticommutatorOn D (S-(P n).comp (R.comp (P n))) E := by
  obtain ⟨n,R,hR',hSn,hEn⟩ := hS.exists_regularized_approx_explicit hSc hBc P C' L hM hP hD hC hL hR D' hRank ε hε
  refine ⟨n,R,_,hR',hSn,hEn,?_⟩
  apply hS.sub
  intro x hx
  have he : ((L n).comp (R.comp (P n))+(P n).comp (R.comp (L n-C' n))) x.1 - (P n).comp (R.comp (P n)) x.2 = L n (R (P n x.1)) := by
    simp only [comp_apply,add_apply,hR n x hx,add_sub_cancel_right]
  rw [he]
  exact hL n _

theorem AnticommutatorOn.exists_regularized_rank_approx {D : Submodule ℂ (X × X)} {S B : X →L[ℂ] X}
    (hS : AnticommutatorOn D S B) (hSc : IsCompactOperator S) (hBc : IsCompactOperator B)
    (P C' L : ℕ → X →L[ℂ] X) {M : ℝ} (hM : ∀ n, ‖P n‖ ≤ M)
    (hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (hD : ∀ y, Tendsto (fun n => compactDualMap (P n) y) atTop (𝓝 y))
    (hC : Tendsto C' atTop (𝓝 0))
    (hL : ∀ n x, (P n x,L n x) ∈ D)
    (hR : ∀ n, ∀ x ∈ D, P n x.2 = (L n-C' n) x.1)
    (hRank : ∀ n ε, 0 < ε → ∃ R : X →L[ℂ] X, IsRankSum R ∧ ‖P n-R‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (R E : X →L[ℂ] X), IsRankSum R ∧ ‖S-(P n).comp (R.comp (P n))‖ ≤ ε ∧ ‖E‖ ≤ ε ∧
      AnticommutatorOn D (S-(P n).comp (R.comp (P n))) E := by
  exact hS.exists_regularized_approx hSc hBc P C' L hM hP hD hC hL hR IsRankSum
    (compact_rankSum_approx S hSc P (.of_forall hM) hP hRank) ε hε

end Bost.Lafforgue
