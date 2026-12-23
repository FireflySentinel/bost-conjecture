module

public import Bost.Analytic.DenseFamilyApproximation
public import Bost.Analytic.DenseSandwichIdempotents
public import Bost.Analytic.DenseSandwichMatrices

@[expose] public section

noncomputable section
open Set WithLp
open scoped Matrix.Norms.Operator

namespace Bost.Analytic


variable {𝕜 : Type} [RCLike 𝕜] {E R ι Z : Type*}
    [NonUnitalNormedRing E] [NonUnitalNormedRing R] [CompleteSpace E]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (f : E →ₙₐ[𝕜] R)

local notation "U" => Matrix ι ι (BanachUnitization 𝕜 E)
local notation "V" => Matrix ι ι (BanachUnitization 𝕜 R)
local notation "M" => matrixAlgebraMap (ι := ι) (unitizedComparison f)
local notation "pE" => matrixAlgebraMap (ι := ι) (ContinuousAlgHom.toAlgHom (scalarQuotient 𝕜 (I := E)))
local notation "pR" => matrixAlgebraMap (ι := ι) (ContinuousAlgHom.toAlgHom (scalarQuotient 𝕜 (I := R)))
local notation "sE" => matrixAlgebraMap (ι := ι) (ContinuousAlgHom.toAlgHom (scalarSection 𝕜 (I := E)))

omit [CompleteSpace E] in
theorem exists_unitizedMatrixApproximation (hf : Continuous f) (hd : DenseRange f)
    (p : Z → V) (hp : Continuous p) (b : Z → U) (hb : Continuous b)
    {F : Set Z} (hF : IsClosed F) (hbF : ∀ z ∈ F, M (b z) = p z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Z → U, Continuous q ∧ (∀ z, pE (q z) = pR (p z)) ∧
      (∀ z ∈ F, q z = b z) ∧ (∀ z, ‖M (q z) - p z‖ < ε) := by
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let L : E →ₗ[𝕜] R := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  have hδε : (Fintype.card ι : ℝ) * δ < ε := by
    have he : ((Fintype.card ι : ℝ) + 1) * δ = ε := by dsimp [δ]; field_simp
    linarith
  have hbcoord (z : Z) (hz : z ∈ F) (i j : ι) :
      (⟨(ofLp (b z i j)).fst, f (ofLp (b z i j)).snd⟩ : Unitization 𝕜 R) = ofLp (p z i j) :=
    (unitizedComparison_apply f (b z i j)).symm.trans
      (congrArg (fun w : V => ofLp (w i j)) (hbF z hz))
  have happrox (i j : ι) : ∃ g : Z → E, Continuous g ∧
      (∀ z ∈ F, g z = (ofLp (b z i j)).snd) ∧ (∀ z, ‖f (g z) - (ofLp (p z i j)).snd‖ < δ) := by
    refine exists_family_approximation_through_dense_along L hf hd
      (continuous_unitizedIdealCoordinate.comp (hp.matrix_elem i j)) hF
      (fun z => (ofLp (b z i j)).snd) (continuous_unitizedIdealCoordinate.comp (hb.matrix_elem i j)) hδ ?_
    intro z hz
    change ‖f (ofLp (b z i j)).snd - (ofLp (p z i j)).snd‖ < δ / 2
    rw [show f (ofLp (b z i j)).snd = (ofLp (p z i j)).snd from
      congrArg (fun x : Unitization 𝕜 R => x.snd) (hbcoord z hz i j), sub_self, norm_zero]
    exact half_pos hδ
  choose g hg hgF hgε using happrox
  let q (z : Z) : U := Matrix.of fun i j => (scalarSection 𝕜 (I := E)) (pR (p z) i j) +
    includeIdeal 𝕜 (g i j z)
  have hinc : Continuous (includeIdeal 𝕜 (I := E)) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun e => (includeIdeal_norm 𝕜 e).le.trans_eq (one_mul _).symm)
  have hq : Continuous q := continuous_matrix fun i j =>
    ((scalarSection 𝕜 (I := E)).continuous.comp
      ((scalarQuotient 𝕜 (I := R)).continuous.comp (hp.matrix_elem i j))).add (hinc.comp (hg i j))
  have hqcoord (z : Z) (i j : ι) : ofLp (q z i j) = ⟨(ofLp (p z i j)).fst, g i j z⟩ := by
    apply Unitization.ext
    · exact add_zero _
    · exact zero_add _
  refine ⟨q, hq, fun z => Matrix.ext (fun i j => congrArg (fun u : Unitization 𝕜 E => u.fst) (hqcoord z i j)),
    fun z hz => Matrix.ext (fun i j => ?_), fun z => ?_⟩
  · apply ofLp_injective 1
    rw [hqcoord, hgF i j z hz]
    exact Unitization.ext (congrArg (fun x : Unitization 𝕜 R => x.fst) (hbcoord z hz i j)).symm rfl
  · refine (LocallyCompact.norm_matrix_le_of_entry_le_operator (M (q z) - p z) δ hδ.le
      (fun i j => ?_)).trans_lt hδε
    change ‖unitizedComparison f (q z i j) - p z i j‖ ≤ δ
    rw [unitization_norm_def, ofLp_sub, unitizedComparison_apply, hqcoord]
    change ‖(ofLp (p z i j)).fst - (ofLp (p z i j)).fst‖ +
      ‖f (g i j z) - (ofLp (p z i j)).snd‖ ≤ δ
    rw [sub_self, norm_zero, zero_add]
    exact (hgε i j z).le

theorem exists_unitizedIdempotentLiftAlong_of_sandwich (hf : Continuous f) (hd : DenseRange f)
    {S : Set E} (hS : Dense S)
    (hSand : ∀ b ∈ S, ∀ c ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖b * (x * c)‖ ≤ C * ‖f x‖)
    (p : Z → V) (hp : Continuous p) (hpi : ∀ z, p z * p z = p z)
    (b : Z → U) (hb : Continuous b) {F : Set Z} (hF : IsClosed F)
    (hbF : ∀ z ∈ F, M (b z) = p z) (hbi : ∀ z ∈ F, b z * b z = b z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Z → U, Continuous q ∧ (∀ z, q z * q z = q z) ∧ (∀ z, pE (q z) = pR (p z)) ∧
      (∀ z ∈ F, q z = b z) ∧ (∀ z, ‖M (q z) - p z‖ < ε) := by
  let : CompleteSpace U := inferInstanceAs (CompleteSpace (ι → ι → BanachUnitization 𝕜 E))
  let T : Set (BanachUnitization 𝕜 E) := includeIdeal 𝕜 '' S
  let W : Set U := {u | ∀ i j, u i j ∈ T}
  have hW (u : U) (hu : pE u = 0) : u ∈ closure W := by
    apply mem_closure_of_matrix_entries
    intro i j
    have hs : (ofLp (u i j)).fst = 0 :=
      congrArg (fun m : Matrix ι ι 𝕜 => m i j) hu
    have he : includeIdeal 𝕜 (ofLp (u i j)).snd = u i j := by
      apply ofLp_injective 1
      exact Unitization.ext hs.symm rfl
    have hinc : Continuous (includeIdeal 𝕜 (I := E)) :=
      AddMonoidHomClass.continuous_of_bound _ 1 (fun e => (includeIdeal_norm 𝕜 e).le.trans_eq (one_mul _).symm)
    rw [← he]
    exact map_mem_closure hinc (hS (ofLp (u i j)).snd) (fun d hd' => ⟨d, hd', rfl⟩)
  have hwSand (d : U) (hdW : d ∈ W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖d * (x * d)‖ ≤ C * ‖M x‖ := by
    apply exists_norm_matrix_sandwich_le
    intro i j k l
    obtain ⟨b, hb, hbij⟩ := hdW i j
    obtain ⟨c, hc, hckl⟩ := hdW k l
    obtain ⟨C, _, hC⟩ := hSand b hb c hc
    refine ⟨max ‖b * c‖ C, (norm_nonneg _).trans (le_max_left _ _), fun x => ?_⟩
    rw [← hbij, ← hckl]
    exact norm_unitized_sandwich_le f b c hC x
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hp.norm).bddAbove
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hpC (z : Z) : ‖p z‖ ≤ C := (hC₀ ⟨z, rfl⟩).trans (le_max_left _ _)
  let δ := min ε 1 / (32 * (2 * C + 3) * (2 * C + 2))
  have hδ : 0 < δ := div_pos (lt_min hε zero_lt_one) (by positivity)
  have hδ₁ : δ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
    have he := min_le_right ε (1 : ℝ)
    nlinarith)
  have hδC : δ * (2 * C + 2) * (2 * C + 3) = min ε 1 / 32 := by
    dsimp only [δ]
    field_simp
  have hδsmall : δ * (2 * C + 2) ≤ 1 / 32 := by
    refine le_trans ?_ ((div_le_div_of_nonneg_right (min_le_right ε 1) (by norm_num)))
    rw [← hδC]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  obtain ⟨a, ha, hasc, haF, haclose⟩ := exists_unitizedMatrixApproximation f hf hd p hp b hb hF hbF hδ
  have hdef (z : Z) : ‖M (a z) - M (a z) * M (a z)‖ ≤ δ * (2 * C + 2) :=
    (Bost.norm_defect_le_of_idempotent (q := M (a z)) (hpi z)).trans
      (mul_le_mul (haclose z).le (by linarith [hpC z, haclose z, hδ₁]) (by positivity) hδ.le)
  have hscale (z : Z) : (4 : 𝕜) • (a z - a z * a z) ∈ closure W := by
    apply hW
    rw [map_smul, map_sub, map_mul, hasc, ← map_mul, hpi, sub_self, smul_zero]
  have hsmall (z : Z) : 4 * ‖M (a z) - M (a z) * M (a z)‖ ≤ 1 / 8 := by
    linarith [hdef z, hδsmall]
  have hpE (z : Z) : pE (a z) * pE (a z) = pE (a z) := by
    rw [hasc, ← map_mul, hpi]
  have hM : Continuous (M : U → V) :=
    continuous_matrixAlgebraMap _ (continuous_unitizedComparison f hf)
  obtain ⟨hc, hi, hMfix, hscalar⟩ :=
    continuous_idemFix_of_dense_sandwich (A := U) (D := V) (T := Matrix ι ι 𝕜) (Z := Z)
      M hM hwSand a ha hscale (by norm_num) (by norm_num) hsmall
  let q (z : Z) := Bost.idemFix (a z)
  refine ⟨q, hc, hi, fun z => (hscalar (pE).toRingHom (continuous_matrixAlgebraMap _
    (scalarQuotient 𝕜 (I := E)).continuous) hpE z).trans (hasc z), fun z hz => ?_, fun z => ?_⟩
  · rw [show q z = Bost.idemFix (a z) from rfl, haF z hz, Bost.idemFix_of_idem (hbi z hz)]
  · rw [hMfix]
    have hnorm (z : Z) : ‖M (a z)‖ ≤ C + 1 := calc
      _ = ‖(M (a z) - p z) + p z‖ := congrArg (fun x : V => ‖x‖) (sub_add_cancel _ _).symm
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((haclose z).le.trans hδ₁) (hpC z))
      _ = _ := add_comm _ _
    have hest := Bost.norm_idemFix_sub_le' (a := M (a z)) (by linarith [hsmall z])
    have hcorr : ‖Bost.idemFix (M (a z)) - M (a z)‖ ≤ min ε 1 / 16 := by
      refine hest.trans ?_
      calc
        _ ≤ (2 * C + 3) * (2 * (δ * (2 * C + 2))) := mul_le_mul
          (by linarith [hnorm z]) (mul_le_mul_of_nonneg_left (hdef z) (by norm_num)) (by positivity) (by positivity)
        _ = _ := by linear_combination 2 * hδC
    have hdε : δ ≤ ε / 32 := by
      have hE : δ ≤ δ * (2 * C + 2) * (2 * C + 3) :=
        (le_mul_of_one_le_right hδ.le (by linarith)).trans
          (le_mul_of_one_le_right (by positivity) (by linarith))
      rw [hδC] at hE
      linarith [min_le_left ε 1]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (M (a z)) _).trans_lt
      (by linarith [hcorr, haclose z, hdε, min_le_left ε 1])

theorem exists_unitizedIdempotentLift_of_sandwich (hf : Continuous f) (hd : DenseRange f)
    {S : Set E} (hS : Dense S)
    (hSand : ∀ b ∈ S, ∀ c ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖b * (x * c)‖ ≤ C * ‖f x‖)
    (p : Z → V) (hp : Continuous p) (hpi : ∀ z, p z * p z = p z)
    {F : Set Z} (hF : IsClosed F) (hzero : ∀ z ∈ F, ∀ i j, (ofLp (p z i j)).snd = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Z → U, Continuous q ∧ (∀ z, q z * q z = q z) ∧ (∀ z, pE (q z) = pR (p z)) ∧
      (∀ z ∈ F, q z = sE (pR (p z))) ∧ (∀ z, ‖M (q z) - p z‖ < ε) := by
  let b (z : Z) := sE (pR (p z))
  have hb : Continuous b := (continuous_matrixAlgebraMap _ (scalarSection 𝕜 (I := E)).continuous).comp
    ((continuous_matrixAlgebraMap _ (scalarQuotient 𝕜 (I := R)).continuous).comp hp)
  have hbF (z : Z) (hz : z ∈ F) : M (b z) = p z := by
    apply Matrix.ext
    intro i j
    apply ofLp_injective 1
    change ofLp (unitizedComparison f (scalarSection 𝕜 (I := E) ((ofLp (p z i j)).fst))) = _
    rw [unitizedComparison_apply]
    exact Unitization.ext rfl ((map_zero f).trans (hzero z hz i j).symm)
  have hbi (z : Z) (_hz : z ∈ F) : b z * b z = b z := by
    dsimp only [b]
    rw [← map_mul, ← map_mul, hpi]
  exact exists_unitizedIdempotentLiftAlong_of_sandwich f hf hd hS hSand p hp hpi b hb hF hbF hbi hε

end Bost.Analytic
