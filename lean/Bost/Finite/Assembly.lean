module

public import Bost.Finite.Flatten
public import Bost.Finite.Bridge

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped Topology Matrix.Norms.Operator

namespace Bost.Finite

open Bost.LocallyCompact Bost.LocallyCompact.HaarCrossedProduct Bost.Statement

local notation "I" => Set.Icc (0:ℝ) 1

section Reindex

variable {R : Type*} [NormedRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

theorem norm_reindex_le (e : ι ≃ κ) (w : Matrix ι ι R) : ‖Matrix.reindex e e w‖ ≤ ‖w‖ := by
  refine rect_norm_le (norm_nonneg _) fun i => ?_
  have h := rect_row_sum_le_norm w (e.symm i)
  refine le_of_eq_of_le ?_ h
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun j => ‖w (e.symm i) j‖)

omit [DecidableEq ι] [DecidableEq κ] in
theorem reindex_mul (e : ι ≃ κ) (v w : Matrix ι ι R) :
    Matrix.reindex e e (v*w) = Matrix.reindex e e v*Matrix.reindex e e w := by
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv v w _ e.symm _).symm

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem reindex_sub (e : ι ≃ κ) (v w : Matrix ι ι R) :
    Matrix.reindex e e (v-w) = Matrix.reindex e e v-Matrix.reindex e e w := by
  ext i j; rfl

end Reindex

section Haar

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]
  {α : IsometricAction ℂ G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ]
  [SFinite μ] [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]

omit [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem propagates_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {z : ι → ProbabilityPosition X} {r : ℝ} {v : Matrix ι ι (TransferAlgebra α μ)}
    (h : Propagates z r v) : Propagates (fun i => z (e.symm i)) r (Matrix.reindex e e v) :=
  fun i j => h (e.symm i) (e.symm j)

theorem matrixNorm_nonneg {ι : Type*} [Fintype ι] (v : Matrix ι ι (TransferAlgebra α μ)) :
    0 ≤ matrixNorm v :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {κ : Type} [Fintype κ]
  [DecidableEq κ]

local notation "D" n => Matrix (ι n) (ι n) (TransferAlgebra α μ)

theorem finiteHaarRadius_nonneg (m : ℕ) (s : ℝ) (n : ℕ) : 0 ≤ finiteHaarRadius m s n := by
  unfold finiteHaarRadius
  positivity

theorem transfer_reindexed
    (score : ∀ n, ι n → ℝ) (z : ∀ n, ι n → ProbabilityPosition X)
    (e f : ∀ n, D n) (R S : ∀ n, C(I,D n)) (J : ∀ n, Matrix (ι n) κ (TransferAlgebra α μ))
    (Cr B' : ∀ n, Matrix κ (ι n) (TransferAlgebra α μ)) (p : Matrix κ κ (TransferAlgebra α μ))
    (hp : p*p = p) (m : ℕ) (hz : ∀ n i, (Function.support (z n i)).ncard ≤ m)
    (he : ∀ n, Propagates (z n) 0 (e n)) (hf : ∀ n, Propagates (z n) 0 (f n))
    {γ c s : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hs : 0 < s)
    (hsample : ∀ᶠ n : ℕ in atTop, SampleBounds (e n) (f n) (R n) (S n) (J n) (Cr n) (B' n) p
      (Real.exp (γ*n)) (Real.exp (-c*(n:ℝ)^2)))
    (hnear : ∀ᶠ n : ℕ in atTop,
      ‖R n ⟨1,by norm_num⟩-terminalCut (score n) (z n) ((n:ℝ)^(-s)) (R n ⟨1,by norm_num⟩)‖ ≤
          Real.exp (-(9*γ)*n) ∧
        ‖S n ⟨1,by norm_num⟩-terminalCut (score n) (z n) ((n:ℝ)^(-s)) (S n ⟨1,by norm_num⟩)‖ ≤
          Real.exp (-(9*γ)*n)) :
    ∃ a : ∀ n, Matrix (Fin (Fintype.card (ι n))) (Fin (Fintype.card (ι n))) (TransferAlgebra α μ),
      let zz := fun n (i : Fin (Fintype.card (ι n))) =>
        toFinsupp (z n ((Fintype.equivFin (ι n)).symm i))
      (∀ n i, IsProbability (zz n i)) ∧ (∀ n i, (zz n i).support.card ≤ m) ∧
      Tendsto (fun n => propagation (zz n) (a n)) atTop (𝓝 0) ∧
      (∃ C : ℝ, ∀ᶠ n in atTop, matrixNorm (a n) ≤ Real.exp (C*n)) ∧
      (∀ c : ℝ, 0 < c → Tendsto (fun n => defect (a n)*Real.exp (c*n)) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, ∃ H : C(I, Matrix (Fin (Fintype.card (ι n))) (Fin (Fintype.card (ι n)))
          (TransferAlgebra α μ)), (∀ t, H t*H t = H t) ∧
        H ⟨0,by norm_num⟩ = idempotentCorrection (a n) ∧
        H ⟨1,by norm_num⟩ = Matrix.reindex (Fintype.equivFin (ι n)) (Fintype.equivFin (ι n))
          (J n*correctInitial p (J n) (Cr n) (B' n)+f n) ∧
        (J n*correctInitial p (J n) (Cr n) (B' n)+f n)*
          (J n*correctInitial p (J n) (Cr n) (B' n)+f n) =
          J n*correctInitial p (J n) (Cr n) (B' n)+f n ∧
        (J n*p)*correctInitial p (J n) (Cr n) (B' n) = J n*correctInitial p (J n) (Cr n) (B' n) ∧
        correctInitial p (J n) (Cr n) (B' n)*(J n*p) = p := by
  classical
  let v : ∀ n, D n := fun n => finiteCorrection (relativeIndex (e n) (f n)
    (terminalCut (score n) (z n) ((n:ℝ)^(-s)) (R n ⟨1,by norm_num⟩))
    (terminalCut (score n) (z n) ((n:ℝ)^(-s)) (S n ⟨1,by norm_num⟩))) (haarCorrectionDegree n)
  let eq := fun n => Fintype.equivFin (ι n)
  have hT := fun (K : ℝ) (hK : 0 < K) => eventually_transfer score z e f R S J Cr B' p hp m hz he hf
    hγ hc hs hsample hnear hK
  obtain ⟨hrad, hev1⟩ := hT 1 one_pos
  have hdef : ∀ n, defect (Matrix.reindex (eq n) (eq n) (v n)) ≤ ‖v n-v n*v n‖ := by
    intro n
    refine (defect_le _).trans ?_
    rw [← reindex_mul, ← reindex_sub]
    exact norm_reindex_le _ _
  refine ⟨fun n => Matrix.reindex (eq n) (eq n) (v n), fun n i => isProbability_toFinsupp _,
    fun n i => (card_support_toFinsupp _).trans_le (hz _ _), ?_, ⟨3*γ+1, ?_⟩, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrad
      (Eventually.of_forall fun n => propagation_nonneg _ _) ?_
    filter_upwards [hev1] with n hn
    exact propagation_le (finiteHaarRadius_nonneg m s n) (propagates_reindex (eq n) hn.1)
  · filter_upwards [hev1] with n hn
    exact (matrixNorm_le _).trans ((norm_reindex_le _ _).trans hn.2.1)
  · intro c' hc'
    obtain ⟨_, hevK⟩ := hT (c'+1) (by linarith)
    have hlim : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => mul_nonneg (matrixNorm_nonneg _) (Real.exp_pos _).le) ?_
    filter_upwards [hevK] with n hn
    calc defect (Matrix.reindex (eq n) (eq n) (v n))*Real.exp (c'*n)
        ≤ Real.exp (-(c'+1)*n)*Real.exp (c'*n) :=
          mul_le_mul_of_nonneg_right ((hdef n).trans hn.2.2.1) (Real.exp_pos _).le
      _ = Real.exp (-(n:ℝ)) := by rw [← Real.exp_add]; ring_nf
  · have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp (-1*(n:ℝ)) < 1/4 := by
      have h0 : Tendsto (fun n : ℕ => Real.exp (-1*(n:ℝ))) atTop (𝓝 0) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).congr
          fun n => by simp
      exact h0.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hev1, hsmall] with n hn hn'
    obtain ⟨_, _, hd, ⟨H, hH, h0, h1⟩, hidem, hJp, hbJ⟩ := hn
    have h4 : 4*‖v n-v n*v n‖ < 1 := by linarith
    have h4' : 4*‖Matrix.reindex (eq n) (eq n) (v n)-Matrix.reindex (eq n) (eq n) (v n)*
        Matrix.reindex (eq n) (eq n) (v n)‖ < 1 := by
      rw [← reindex_mul, ← reindex_sub]
      exact lt_of_le_of_lt (by gcongr; exact norm_reindex_le _ _) h4
    refine ⟨⟨fun t => Matrix.reindex (eq n) (eq n) (H t),
      (continuous_id.matrix_reindex (eq n) (eq n)).comp H.continuous⟩, fun t => ?_, ?_, ?_,
      hidem, hJp, hbJ⟩
    · change Matrix.reindex _ _ (H t)*Matrix.reindex _ _ (H t) = Matrix.reindex _ _ (H t)
      rw [← reindex_mul, hH t]
    · change Matrix.reindex _ _ (H _) = _
      rw [h0, idempotentCorrection_eq h4', idemFix_reindex _ h4]
    · change Matrix.reindex _ _ (H _) = _
      rw [h1]

end Haar

end Bost.Finite
