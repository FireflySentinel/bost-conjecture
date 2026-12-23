module

public import Bost.Graded.Homotopy

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Matrix.Norms.Operator unitInterval

namespace Bost

variable {G R : Type} [Group G] [NormedRing R] {L : WordLen G} {a b M : ℝ}

private def weightedDifference (L : WordLen G) (a : ℝ) (p q : G → R) : ℝ≥0∞ :=
  ∑' g, ‖p g - q g‖ₑ * ENNReal.ofReal (L.weight a g)

private theorem weight_factor (L : WordLen G) (a b : ℝ) (g : G) :
    L.weight b g = Real.exp ((b - a) * L.len g) * L.weight a g := by
  rw [WordLen.weight, WordLen.weight, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem WordLen.weight_mono (L : WordLen G) (hab : b ≤ a) (g : G) : L.weight b g ≤ L.weight a g := by
  rw [weight_factor L a b g]
  exact mul_le_of_le_one_left (L.weight_pos a g).le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (by positivity)))

private theorem weightedDifference_le {p q : G → R}
    (hp : ∑' g, ‖p g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M)
    (hq : ∑' g, ‖q g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    weightedDifference L a p q ≤ ENNReal.ofReal M + ENNReal.ofReal M := by
  unfold weightedDifference
  refine (ENNReal.tsum_le_tsum fun g => mul_le_mul_left (enorm_sub_le : ‖p g - q g‖ₑ ≤ ‖p g‖ₑ + ‖q g‖ₑ) _).trans ?_
  simp only [add_mul, ENNReal.tsum_add]
  exact add_le_add hp hq

private theorem tendsto_weightedDifference {X : Type*} [TopologicalSpace X] {p : X → G → R}
    (hba : b < a) (hp : ∀ g, Continuous fun x => p x g)
    (hm : ∀ x, ∑' g, ‖p x g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) (x₀ : X) :
    Tendsto (fun x => weightedDifference L b (p x) (p x₀)) (𝓝 x₀) (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  have he' : 0 < e / 2 := ENNReal.div_pos_iff.mpr ⟨he.ne', by norm_num⟩
  let C := ENNReal.ofReal M + ENNReal.ofReal M
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  let r (n : ℕ) := ENNReal.ofReal (Real.exp ((b - a) * n))
  have hr : Tendsto r atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
      (sub_neg.mpr hba))
    simpa [r, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hr' : Tendsto (fun n => r n * C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hr (Or.inr hC)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hr' (e / 2) he').exists
  let F := (L.finite_ball n).toFinset
  let d (x : X) (g : G) := ‖p x g - p x₀ g‖ₑ * ENNReal.ofReal (L.weight b g)
  have hF : Tendsto (fun x => ∑ g ∈ F, d x g) (𝓝 x₀) (𝓝 0) := by
    have hd (g : G) : Tendsto (fun x => d x g) (𝓝 x₀) (𝓝 0) := by
      have hc : Continuous (fun x => ‖p x g - p x₀ g‖ₑ) :=
        ((hp g).sub continuous_const).enorm
      have hz : Tendsto (fun x => ‖p x g - p x₀ g‖ₑ) (𝓝 x₀) (𝓝 0) := by
        simpa using hc.continuousAt.tendsto (x := x₀)
      simpa only [d, zero_mul] using
        ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (L.weight b g)) hz (Or.inr ENNReal.ofReal_ne_top)
    simpa using tendsto_finsetSum F (fun g _ => hd g)
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hF (e / 2) he'] with x hx
  change (∑' g, d x g) ≤ e
  rw [← ENNReal.sum_add_tsum_compl F (d x)]
  have ht : (∑' g : {g // g ∉ F}, d x g) ≤ r n * C := by
    calc _ ≤ ∑' g : {g // g ∉ F}, r n *
        (‖p x g - p x₀ g‖ₑ * ENNReal.ofReal (L.weight a g)) := by
          refine ENNReal.tsum_le_tsum fun g => ?_
          have hg : n ≤ L.len (g : G) := by
            exact (not_le.mp (by simpa [F] using g.property)).le
          dsimp only [d]
          rw [weight_factor L a b, ENNReal.ofReal_mul (Real.exp_pos _).le]
          have hle : ENNReal.ofReal (Real.exp ((b - a) * L.len (g : G))) ≤ r n :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left (by exact_mod_cast hg) (sub_nonpos.mpr hba.le)))
          calc _ ≤ ‖p x (g : G) - p x₀ (g : G)‖ₑ *
              (r n * ENNReal.ofReal (L.weight a (g : G))) := by gcongr
            _ = _ := by ac_rfl
      _ = r n * ∑' g : {g // g ∉ F}, ‖p x g - p x₀ g‖ₑ *
          ENNReal.ofReal (L.weight a g) := by rw [ENNReal.tsum_mul_left]
      _ ≤ r n * C := by
        refine mul_le_mul_right (le_trans ?_ (weightedDifference_le (hm x) (hm x₀))) _
        unfold weightedDifference
        rw [← ENNReal.sum_add_tsum_compl F]
        exact le_add_left le_rfl
  exact (add_le_add hx (ht.trans hn)).trans_eq (ENNReal.add_halves _)

variable [NormedAlgebra ℝ R] [CompleteSpace R]

private def differenceMajorant (r : ℝ≥0∞) (p q : G → R) (g : G) : ℝ≥0∞ :=
  ‖p g‖ₑ + ‖q g‖ₑ + r⁻¹ * ‖p g - q g‖ₑ

omit [NormedAlgebra ℝ R] in
private theorem wordVal_enorm_sub (h1 : ‖(1 : R)‖ ≤ 1) (p q : G → R)
    {r : ℝ≥0∞} (hr₀ : r ≠ 0) (hr : r ≠ ⊤) (l : List G) :
    ‖wordVal p l - wordVal q l‖ₑ ≤ r * (l.map (differenceMajorant r p q)).prod := by
  classical
  rw [wordVal_eq, wordVal_eq, ← Ell1.single_sub, ← ofReal_norm, Ell1.norm_single, ofReal_norm]
  induction l with
  | nil => simp
  | cons g l ih =>
    let v := (l.map (differenceMajorant r p q)).prod
    have hb : ‖(l.map p).prod‖ₑ ≤ v := by
      refine (enorm_list_prod_le p l).trans ?_
      rw [max_one_enorm_eq h1, one_mul]
      exact WordKer.list_prod_mono (fun g => by
        unfold differenceMajorant
        exact (le_add_right le_rfl).trans (le_add_right le_rfl)) l
    simp only [List.map_cons, List.prod_cons]
    rw [show p g * (l.map p).prod - q g * (l.map q).prod =
        (p g - q g) * (l.map p).prod + q g * ((l.map p).prod - (l.map q).prod) by noncomm_ring]
    calc _ ≤ ‖p g - q g‖ₑ * v + ‖q g‖ₑ * (r * v) :=
          (enorm_add_le _ _).trans (add_le_add
            ((enorm_mul_le' _ _).trans (mul_le_mul_right hb _))
            ((enorm_mul_le' _ _).trans (mul_le_mul_right ih _)))
      _ = (r * r⁻¹ * ‖p g - q g‖ₑ + r * ‖q g‖ₑ) * v := by
        rw [ENNReal.mul_inv_cancel hr₀ hr, one_mul]
        ring
      _ = r * ((‖q g‖ₑ + r⁻¹ * ‖p g - q g‖ₑ) * v) := by ring
      _ ≤ _ := by
        have h : ‖q g‖ₑ + r⁻¹ * ‖p g - q g‖ₑ ≤ differenceMajorant r p q g := by
          unfold differenceMajorant
          gcongr
          exact le_add_left le_rfl
        gcongr

namespace TransferData

variable {N K : ℕ} {ε : ℝ}

private theorem enorm_eval_sub_input (T : TransferData L b (2 * M + 1) N K ε)
    (hM : 0 ≤ M) (h1 : ‖(1 : R)‖ ≤ 1) {p q : G → R}
    (hp : ∑' g, ‖p g‖ₑ * ENNReal.ofReal (L.weight b g) ≤ ENNReal.ofReal M)
    (hq : ∑' g, ‖q g‖ₑ * ENNReal.ofReal (L.weight b g) ≤ ENNReal.ofReal M)
    (s : I) (i j : T.S) :
    ‖(T.κ s).eval p i j - (T.κ s).eval q i j‖ₑ ≤
      weightedDifference L b p q * ENNReal.ofReal T.Λ₁ := by
  let r := weightedDifference L b p q
  by_cases hr₀ : r = 0
  · have he : p = q := by
      funext g
      apply sub_eq_zero.mp
      have ht := ENNReal.tsum_eq_zero.mp hr₀ g
      rcases mul_eq_zero.mp ht with hz | hz
      · simpa using hz
      · exact False.elim (ENNReal.ofReal_ne_zero_iff.mpr (L.weight_pos b g) hz)
    simp [he]
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) (weightedDifference_le hp hq)
  let u := differenceMajorant r p q
  have hA : ∑' g, u g * ENNReal.ofReal (L.weight b g) ≤ ENNReal.ofReal (2 * M + 1) := by
    simp only [u, differenceMajorant, add_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    change _ + _ + r⁻¹ * r ≤ _
    rw [ENNReal.inv_mul_cancel hr₀ hr]
    have hle := add_le_add (add_le_add hp hq) (le_rfl : (1 : ℝ≥0∞) ≤ 1)
    refine hle.trans_eq ?_
    rw [two_mul, ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_add hM hM, ENNReal.ofReal_one]
  have hu₁ (g : G) : ‖p g‖ₑ ≤ u g :=
    (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hu₂ (g : G) : ‖q g‖ₑ ≤ u g :=
    (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hsum₁ := WordKer.summable_eval (WordKer.row_finite (T.finite s hA) hu₁ i) j
  have hsum₂ := WordKer.summable_eval (WordKer.row_finite (T.finite s hA) hu₂ i) j
  rw [WordKer.eval_apply, WordKer.eval_apply, ← hsum₁.tsum_sub hsum₂]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  calc
    _ ≤ (∑' l : List G, r * (‖T.κ s l i j‖ₑ * (l.map u).prod)) := by
      refine ENNReal.tsum_le_tsum fun l => ?_
      rw [← smul_sub]
      refine enorm_smul_le.trans ?_
      exact (mul_le_mul_right (wordVal_enorm_sub h1 p q hr₀ hr l) _).trans_eq (by ac_rfl)
    _ ≤ r * ENNReal.ofReal T.Λ₁ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (((T.κ s).entrySum_le_rowSum u i j).trans (T.bound s i u hA)) _

theorem continuous_eval_of_uniform_moment (T : TransferData L b (2 * M + 1) N K ε)
    {X : Type*} [TopologicalSpace X] {p : X → G → R} {s : X → I}
    (hM : 0 ≤ M) (h1 : ‖(1 : R)‖ ≤ 1) (hba : b < a) (hs : Continuous s)
    (hp : ∀ g, Continuous fun x => p x g)
    (hm : ∀ x, ∑' g, ‖p x g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    Continuous fun x => (T.κ (s x)).eval (p x) := by
  have hb x : ∑' g, ‖p x g‖ₑ * ENNReal.ofReal (L.weight b g) ≤ ENNReal.ofReal M :=
    (ENNReal.tsum_le_tsum fun g =>
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (L.weight_mono hba.le g)) _).trans (hm x)
  have hM' : ENNReal.ofReal M ≤ ENNReal.ofReal (2 * M + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun x₀ => ?_
  let F (x : X) := (T.κ (s x)).eval (p x) i j
  let V (x : X) := (T.κ (s x)).eval (p x₀) i j
  have hv : Continuous V := by
    have h := T.continuous_eval h1 hs (p := fun (_ : X) => p x₀) (fun _ => continuous_const)
      ((hb x₀).trans hM') (fun _ _ => le_rfl)
    exact h.matrix_elem i j
  have hdiff := tendsto_weightedDifference hba hp hm x₀
  have hprod : Tendsto (fun x => weightedDifference L b (p x) (p x₀) * ENNReal.ofReal T.Λ₁)
      (𝓝 x₀) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hdiff (Or.inr ENNReal.ofReal_ne_top)
  have ht : Tendsto (fun x => F x - V x) (𝓝 x₀) (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    exact tendsto_const_nhds.squeeze hprod (fun _ => zero_le) fun x =>
      T.enorm_eval_sub_input hM h1 (hb x) (hb x₀) (s x) i j
  change Tendsto F (𝓝 x₀) (𝓝 (F x₀))
  simpa only [zero_add, V, F] using (ht.add (hv.tendsto x₀)).congr (fun x => sub_add_cancel _ _)

variable {A ι : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [Fintype ι] [DecidableEq ι]

theorem continuous_crossedEval_of_uniform_moment (T : TransferData L b (2 * M + 1) N K ε)
    (α : IsometricAction ℝ G A) {X : Type*} [TopologicalSpace X]
    {p : X → Matrix ι ι (CrossedProduct α)} {s : X → I}
    (hM : 0 ≤ M) (h1 : ‖(1 : A)‖ ≤ 1) (hba : b < a) (hs : Continuous s) (hp : Continuous p)
    (hm : ∀ x, ∑' g, ‖(p x).map (fun y => y g)‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M) :
    Continuous fun x => T.crossedEval α (s x) (p x) := by
  let D := CrossedProduct.closedGrading α
  let e := CrossedProduct.diagonalEquiv α
  let q (x : X) := (p x).map e
  have hq : Continuous q := hp.matrix_map (CrossedProduct.isometry_diagonalEquiv α).continuous
  have hg : Continuous fun x => D.grouped (q x) := D.continuous_grouped.comp hq
  have hg' (g : G) : Continuous fun x => D.grouped (q x) g := (Ell1.continuous_eval g).comp hg
  have hn : ‖(1 : CrossedProduct α)‖ ≤ 1 := by
    simpa only [CrossedProduct.one_def, CrossedProduct.norm_single] using h1
  have hnm : ‖(1 : Matrix ι ι (CrossedProduct α))‖ ≤ 1 := by
    refine Ell1.matrix_norm_le zero_le_one fun i => ?_
    rw [Finset.sum_eq_single i]
    · simpa using hn
    · intro j _ hj; simp [hj.symm]
    · simp
  have hmoment x : ∑' g, ‖D.grouped (q x) g‖ₑ * ENNReal.ofReal (L.weight a g) ≤ ENNReal.ofReal M := by
    simpa only [D, q, e, ← ofReal_norm, CrossedProduct.norm_grouped_diagonal] using hm x
  have hword : Continuous fun x => (T.κ (s x)).eval (D.grouped (q x)) :=
    T.continuous_eval_of_uniform_moment hM hnm hba hs hg' hmoment
  have hgraded : Continuous fun x => T.gradedEval D (s x) (q x) := by
    refine continuous_matrix fun i j => Continuous.subtype_mk ?_ _
    exact ((Ell1.continuous_matrixEquiv_symm.comp (hword.matrix_elem i.1 j.1)).matrix_elem i.2 j.2)
  exact hgraded.matrix_map (CrossedProduct.isometry_diagonalEquiv_symm α).continuous

end TransferData
end Bost
