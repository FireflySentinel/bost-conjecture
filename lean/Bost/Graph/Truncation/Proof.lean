module

public import Bost.Graph.Reduction
public import Bost.Graph.Truncation.Length
public import Bost.Graph.Truncation.Unitization
public import Bost.LocallyCompact.HaarWeightLimit
public import Bost.Finite.Classes
public import Bost.IdemFix

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp Filter Topology
open scoped Matrix.Norms.Operator

namespace Bost.Graph

open Bost.Analytic Bost.LocallyCompact Bost.LocallyCompact.WeightedHaarCrossedProduct

section Matrices

variable {R : Type*} [NormedAddCommGroup R] {ι : Type*} [Fintype ι]

theorem norm_le_of_rows {M : Matrix ι ι R} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ∑ j, ‖M i j‖ ≤ C) :
    ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  have hs : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ C.toNNReal :=
    Finset.sup_le fun i _ => (Real.le_toNNReal_iff_coe_le hC).2 (by simpa [NNReal.coe_sum] using h i)
  exact (NNReal.coe_le_coe.2 hs).trans_eq (Real.coe_toNNReal C hC)

theorem rows_le_norm (M : Matrix ι ι R) (i : ι) : ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  have h' := NNReal.coe_le_coe.mpr h
  simpa [NNReal.coe_sum] using h'

end Matrices

theorem segment_defect_le {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {p q : R}
    (hp : p * p = p) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖(p + c • (q - p)) - (p + c • (q - p)) * (p + c • (q - p))‖ ≤
      ‖q - p‖ * (1 + 2 * ‖p‖ + ‖q - p‖) := by
  set d := q - p
  have h2 : (p + c • d) - (p + c • d) * (p + c • d) = c • (d - p * d - d * p) - (c * c) • (d * d) := by
    simp only [mul_add, add_mul, hp, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, smul_add]
    abel
  rw [h2]
  have hcc : ‖c * c‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hc hc (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc _ ≤ ‖c • (d - p * d - d * p)‖ + ‖(c * c) • (d * d)‖ := norm_sub_le _ _
    _ ≤ 1 * (‖d‖ + ‖p‖ * ‖d‖ + ‖d‖ * ‖p‖) + 1 * (‖d‖ * ‖d‖) := by
        refine add_le_add ((norm_smul_le _ _).trans ?_) ((norm_smul_le _ _).trans ?_)
        · refine mul_le_mul hc ?_ (norm_nonneg _) zero_le_one
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (norm_mul_le _ _))
          exact add_le_add le_rfl (norm_mul_le _ _)
        · exact mul_le_mul hcc (norm_mul_le _ _) (norm_nonneg _) zero_le_one
    _ = _ := by ring

theorem exists_small (c : ℝ) (hc : 0 ≤ c) : ∃ δ : ℝ, 0 < δ ∧ 4 * (δ * (1 + c + δ)) < 1 := by
  refine ⟨1 / (8 * (2 + c)), by positivity, ?_⟩
  have h2 : (2 + c) ≠ 0 := by positivity
  have hle : 1 / (8 * (2 + c)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have he : 1 / (8 * (2 + c)) * (2 + c) = 1 / 8 := by field_simp
  calc 4 * (1 / (8 * (2 + c)) * (1 + c + 1 / (8 * (2 + c)))) ≤
        4 * (1 / (8 * (2 + c)) * (2 + c)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ < 1 := by rw [he]; norm_num

theorem exists_idem_path {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {p q : R} (hp : p * p = p) {δ : ℝ} (hqp : ‖q - p‖ ≤ δ)
    (hδ : 4 * (δ * (1 + 2 * ‖p‖ + δ)) < 1) :
    ∃ H : C(unitInterval, R), (∀ t, H t * H t = H t) ∧ H 0 = p ∧ H 1 = idemFix q ∧
      4 * ‖q - q * q‖ < 1 := by
  let seg : unitInterval → R := fun s => p + ((s : ℝ) : ℂ) • (q - p)
  have hseg : ∀ s, 4 * ‖seg s - seg s * seg s‖ < 1 := fun s => by
    have hc : ‖((s : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg s.2.1]
      exact s.2.2
    calc 4 * ‖seg s - seg s * seg s‖ ≤ 4 * (‖q - p‖ * (1 + 2 * ‖p‖ + ‖q - p‖)) := by
          gcongr
          exact segment_defect_le hp hc
      _ ≤ 4 * (δ * (1 + 2 * ‖p‖ + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hqp (by linarith) (by positivity)
            ((norm_nonneg _).trans hqp)) (by norm_num)
      _ < 1 := hδ
  have hsegc : Continuous seg :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).smul
      continuous_const)
  have hs0 : seg 0 = p := by
    simp only [seg, Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, add_zero]
  have hs1 : seg 1 = q := by
    simp only [seg, Set.Icc.coe_one, Complex.ofReal_one, one_smul, add_sub_cancel]
  refine ⟨⟨fun s => idemFix (seg s), continuous_idemFix_comp hsegc hseg⟩,
    fun t => idemFix_mul_self (hseg t), ?_, ?_, ?_⟩
  · change idemFix (seg 0) = p
    rw [hs0, idemFix_of_idem hp]
  · change idemFix (seg 1) = idemFix q
    rw [hs1]
  · rw [← hs1]
    exact hseg 1

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.StronglyContinuous]
  [IsMulLeftInvariant μ] [SFinite μ]

theorem unweightedAlgHom_eq {L : ContinuousLength G} (a : WeightedHaarCrossedProduct α μ L) :
    unweightedAlgHom a = toUnweighted a := rfl

theorem unitMap_weightInclusion {L M : ContinuousLength G} (hle : ∀ g, L g ≤ M g)
    (e : BanachUnitization ℂ (WeightedHaarCrossedProduct α μ M)) :
    unitMap unweightedAlgHom (unitMap (weightInclusion hle) e) = unitMap unweightedAlgHom e := by
  apply ofLp_injective 1
  apply Unitization.ext
  · rfl
  · exact weightInclusion_unweighted hle _

theorem integrable_moment (L : ContinuousLength G) (n : ℕ)
    (x : WeightedHaarCrossedProduct α μ (dividedLength L n)) :
    Integrable (fun g => Real.exp (1 / ((n : ℝ) + 1) * L g) *
      ‖(unweightedAlgHom x : HaarCrossedProduct α μ) g‖) μ := by
  refine x.integrable.norm.congr ?_
  filter_upwards [toUnweighted_coe x] with g hg
  rw [unweightedAlgHom_eq, hg]
  change ‖x g‖ = Real.exp (1 / ((n : ℝ) + 1) * L g) *
    ‖(Real.exp (1 / ((n : ℝ) + 1) * L g))⁻¹ • x g‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.exp_pos _)), ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

theorem tendsto_norm_unitMap (L : ContinuousLength G)
    (e : BanachUnitization ℂ (WeightedHaarCrossedProduct α μ L)) :
    Tendsto (fun n => ‖unitMap (weightInclusion (dividedLength_le L n)) e‖) atTop
      (𝓝 ‖unitMap unweightedAlgHom e‖) := by
  simp only [norm_unitMap, unweightedAlgHom_eq]
  exact tendsto_const_nhds.add (tendsto_norm_dividedLength L _)

theorem map_defect {E F : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
    [SMulCommClass ℂ E E] [NonUnitalNormedRing F] [NormedSpace ℂ F] [IsScalarTower ℂ F F]
    [SMulCommClass ℂ F F] (f : E →ₙₐ[ℂ] F) {m : ℕ} (x : Matrix (Fin m) (Fin m) (BanachUnitization ℂ E)) :
    Matrix.map (x - x * x) (unitMap f) =
      Matrix.map x (unitMap f) - Matrix.map x (unitMap f) * Matrix.map x (unitMap f) := by
  rw [Matrix.map_sub _ (unitMap_sub f), Matrix.map_mul]

theorem exists_scale (L : ContinuousLength G) {m : ℕ}
    (qW : Matrix (Fin m) (Fin m) (BanachUnitization ℂ (WeightedHaarCrossedProduct α μ L)))
    (h : 4 * ‖Matrix.map qW (unitMap unweightedAlgHom) -
      Matrix.map qW (unitMap unweightedAlgHom) * Matrix.map qW (unitMap unweightedAlgHom)‖ < 1) :
    ∃ n : ℕ, 4 * ‖Matrix.map qW (unitMap (weightInclusion (dividedLength_le L n))) -
      Matrix.map qW (unitMap (weightInclusion (dividedLength_le L n))) *
        Matrix.map qW (unitMap (weightInclusion (dividedLength_le L n)))‖ < 1 := by
  rw [← map_defect] at h
  obtain ⟨c, hc1, hc2⟩ := exists_between (show
    ‖Matrix.map (qW - qW * qW) (unitMap unweightedAlgHom)‖ < 1 / 4 by linarith)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc1.le
  have hev : ∀ᶠ n in atTop, ∀ i, ∑ j, ‖unitMap (weightInclusion (dividedLength_le L n))
      ((qW - qW * qW) i j)‖ < c := by
    rw [eventually_all]
    intro i
    refine (tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_norm_unitMap L ((qW - qW * qW) i j)).eventually (gt_mem_nhds ?_)
    calc ∑ j, ‖unitMap unweightedAlgHom ((qW - qW * qW) i j)‖ =
          ∑ j, ‖Matrix.map (qW - qW * qW) (unitMap unweightedAlgHom) i j‖ :=
          Finset.sum_congr rfl fun j _ => by rw [Matrix.map_apply]
      _ ≤ ‖Matrix.map (qW - qW * qW) (unitMap unweightedAlgHom)‖ := rows_le_norm _ i
      _ < c := hc1
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, ?_⟩
  rw [← map_defect]
  have hrow : ∀ i, ∑ j, ‖Matrix.map (qW - qW * qW)
      (unitMap (weightInclusion (dividedLength_le L n))) i j‖ ≤ c := fun i => by
    simp only [Matrix.map_apply]
    exact (hn i).le
  have := norm_le_of_rows hc0 hrow
  linarith

theorem idemFix_unitMap (L : ContinuousLength G) {m : ℕ}
    (qW : Matrix (Fin m) (Fin m) (BanachUnitization ℂ (WeightedHaarCrossedProduct α μ L))) (n : ℕ)
    (hz : 4 * ‖Matrix.map qW (unitMap (weightInclusion (dividedLength_le L n))) -
      Matrix.map qW (unitMap (weightInclusion (dividedLength_le L n))) *
        Matrix.map qW (unitMap (weightInclusion (dividedLength_le L n)))‖ < 1) :
    idemFix (Matrix.map qW (unitMap unweightedAlgHom)) =
      Matrix.map (idemFix (Matrix.map qW (unitMap (weightInclusion (dividedLength_le L n)))))
        (unitMap unweightedAlgHom) := by
  have hc : Continuous (unitMap (unweightedAlgHom (α := α) (μ := μ) (L := dividedLength L n))) :=
    continuous_unitMap _ fun x => by
      rw [unweightedAlgHom_eq]
      exact norm_toUnweighted_le x
  rw [← idemFix_map (unitMap unweightedAlgHom) hc hz]
  congr 1
  ext i j
  simp only [Matrix.map_apply]
  exact (unitMap_weightInclusion _ _).symm

theorem exists_moment (L : ContinuousLength G) {m : ℕ}
    (qW : Matrix (Fin m) (Fin m) (BanachUnitization ℂ (WeightedHaarCrossedProduct α μ L)))
    (h : 4 * ‖Matrix.map qW (unitMap unweightedAlgHom) -
      Matrix.map qW (unitMap unweightedAlgHom) * Matrix.map qW (unitMap unweightedAlgHom)‖ < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ i j, Integrable (fun g => Real.exp (a * L g) *
      ‖(ofLp (idemFix (Matrix.map qW (unitMap unweightedAlgHom)) i j)).snd g‖) μ := by
  obtain ⟨n, hn⟩ := exists_scale L qW h
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun i j => ?_⟩
  rw [idemFix_unitMap L qW n hn, Matrix.map_apply, unitMap_snd]
  exact integrable_moment L n _

variable [LocallyCompactSpace G] [T2Space G]

theorem exists_near (L : ContinuousLength G) (x : BanachUnitization ℂ (HaarCrossedProduct α μ))
    {ε : ℝ} (hε : 0 < ε) : ∃ y : BanachUnitization ℂ (WeightedHaarCrossedProduct α μ L),
      ‖unitMap unweightedAlgHom y - x‖ < ε := by
  obtain ⟨w, hw⟩ := (denseRange_forgetWeight (α := α) (μ := μ) L).exists_dist_lt (ofLp x).snd hε
  refine ⟨toLp 1 ⟨(ofLp x).fst, w⟩, ?_⟩
  have he : unitMap unweightedAlgHom (toLp 1 ⟨(ofLp x).fst, w⟩ :
      BanachUnitization ℂ (WeightedHaarCrossedProduct α μ L)) - x =
      toLp 1 ⟨(0 : ℂ), forgetWeight w - (ofLp x).snd⟩ := by
    apply ofLp_injective 1
    apply Unitization.ext
    · change (ofLp x).fst - (ofLp x).fst = 0
      exact sub_self _
    · rfl
  rw [he, unitization_norm_def]
  change ‖(0 : ℂ)‖ + ‖forgetWeight w - (ofLp x).snd‖ < ε
  rw [norm_zero, zero_add, ← dist_eq_norm, dist_comm]
  exact hw

theorem exists_matrix_near (L : ContinuousLength G) {m : ℕ}
    (p : Matrix (Fin m) (Fin m) (BanachUnitization ℂ (HaarCrossedProduct α μ))) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ qW : Matrix (Fin m) (Fin m) (BanachUnitization ℂ (WeightedHaarCrossedProduct α μ L)),
      ‖Matrix.map qW (unitMap unweightedAlgHom) - p‖ < δ := by
  have hε : 0 < δ / ((m : ℝ) + 1) := by positivity
  obtain ⟨qW, hqW⟩ : ∃ qW : Matrix (Fin m) (Fin m)
      (BanachUnitization ℂ (WeightedHaarCrossedProduct α μ L)),
      ∀ i j, ‖unitMap unweightedAlgHom (qW i j) - p i j‖ < δ / ((m : ℝ) + 1) := by
    choose f hf using fun i j => exists_near (α := α) (μ := μ) L (p i j) hε
    exact ⟨f, hf⟩
  refine ⟨qW, ?_⟩
  have hrow : ∀ i, ∑ j, ‖(Matrix.map qW (unitMap unweightedAlgHom) - p) i j‖ ≤
      m * (δ / ((m : ℝ) + 1)) := by
    intro i
    calc ∑ j, ‖(Matrix.map qW (unitMap unweightedAlgHom) - p) i j‖ ≤
          ∑ _j : Fin m, δ / ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun j _ => by
            rw [Matrix.sub_apply, Matrix.map_apply]
            exact (hqW i j).le
      _ = m * (δ / ((m : ℝ) + 1)) := by simp
  refine (norm_le_of_rows (by positivity) hrow).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

end Haar

theorem exists_truncation {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {X : Type*} [MulAction G X]
    (Γ : SimpleGraph X) (hX : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    (hΓ : Γ.Connected) (hadj : ∀ (g : G) (x y : X), Γ.Adj (g • x) (g • y) ↔ Γ.Adj x y) (o : X)
    {A : Type*} [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.StronglyContinuous]
    {m : ℕ} (p : Matrix (Fin m) (Fin m) (Statement.TransferAlgebra α μ)) (hp : p * p = p) :
    ∃ (p' : Matrix (Fin m) (Fin m) (Statement.TransferAlgebra α μ)) (hp' : p' * p' = p'),
      (∃ a : ℝ, 0 < a ∧ ∀ i j,
        Integrable (fun g => Real.exp (a * Statement.graphLength Γ o g) *
          ‖(ofLp (p' i j)).snd g‖) μ) ∧
      Statement.idempotentClass ℂ p' hp' = Statement.idempotentClass ℂ p hp := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_small (2 * ‖p‖) (by positivity)
  obtain ⟨qW, hqp⟩ := exists_matrix_near (graphLengthFn Γ o hX hΓ hadj) p hδ0
  obtain ⟨H, hH, h0, h1, hq4⟩ := exists_idem_path hp hqp.le hδ
  obtain ⟨a, ha, hint⟩ := exists_moment (graphLengthFn Γ o hX hΓ hadj) qW hq4
  refine ⟨idemFix (Matrix.map qW (unitMap unweightedAlgHom)), idemFix_mul_self hq4,
    ⟨a, ha, hint⟩, ?_⟩
  exact (Finite.idemClass_congr (idemFix_mul_self hq4) (hH 1) h1.symm).trans
    ((Finite.idemClass_path (𝕜 := ℂ) H hH).symm.trans (Finite.idemClass_congr (hH 0) hp h0))

theorem truncation : Truncation := by
  intro G _ _ _ _ _ _ _ _ μ _ X _ _ Γ hX hΓ _ hadj o A _ _ α _ _ m p hp
  exact exists_truncation μ Γ hX hΓ hadj o α p hp

end Bost.Graph
