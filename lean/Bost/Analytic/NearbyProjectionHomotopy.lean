module

public import Bost.IdemFix
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic

variable {𝕜 A Z : Type*} [rcl : RCLike 𝕜] [NormedRing A] [nal : NormedAlgebra 𝕜 A] [CompleteSpace A]
    [TopologicalSpace Z]

include rcl nal in
theorem exists_nearbyIdempotentCorrectionHomotopy {p q : Z → A} (hp : Continuous p) (hq : Continuous q)
    (hp₀ : ∀ z, p z * p z = p z)
    (hsmall : ∀ z, 4 * (‖q z - p z‖ * (1 + 2 * ‖p z‖ + ‖q z - p z‖)) < 1) :
    ∃ K : I × Z → A, Continuous K ∧ (∀ z, K z * K z = K z) ∧
      (∀ z, K (0, z) = p z) ∧ (∀ z, K (1, z) = Bost.idemFix (q z)) ∧
      (∀ z t, p z = q z → K (t, z) = p z) := by
  let a (z : I × Z) : A := p z.2 + (algebraMap ℝ 𝕜 (z.1 : ℝ)) • (q z.2 - p z.2)
  have hcoef : Continuous (fun z : I × Z => algebraMap ℝ 𝕜 (z.1 : ℝ)) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have ha : Continuous a := (hp.comp continuous_snd).add
    (hcoef.smul ((hq.comp continuous_snd).sub (hp.comp continuous_snd)))
  have hd (z : I × Z) : ‖a z - p z.2‖ ≤ ‖q z.2 - p z.2‖ := by
    dsimp only [a]
    rw [add_sub_cancel_left, norm_smul]
    change ‖((z.1 : ℝ) : 𝕜)‖ * ‖q z.2 - p z.2‖ ≤ _
    rw [RCLike.norm_ofReal, abs_of_nonneg z.1.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) z.1.property.2
  have hs (z : I × Z) : 4 * ‖a z - a z * a z‖ < 1 := by
    refine lt_of_le_of_lt ?_ (hsmall z.2)
    gcongr
    exact (Bost.norm_defect_le_of_idempotent (hp₀ z.2)).trans (by gcongr <;> exact hd z)
  refine ⟨fun z => Bost.idemFix (a z), Bost.continuous_idemFix_comp ha hs,
    fun z => Bost.idemFix_mul_self (hs z), ?_, ?_, ?_⟩
  · intro z
    have h : a (0, z) = p z := by simp [a]
    exact (congrArg Bost.idemFix h).trans (Bost.idemFix_of_idem (hp₀ z))
  · intro z
    have h : a (1, z) = q z := by simp [a]
    exact congrArg Bost.idemFix h
  · intro z t h
    have he : a (t, z) = p z := by simp [a, h]
    exact (congrArg Bost.idemFix he).trans (Bost.idemFix_of_idem (hp₀ z))

include rcl nal in
theorem exists_nearbyIdempotentHomotopy {p q : Z → A} (hp : Continuous p) (hq : Continuous q)
    (hp₀ : ∀ z, p z * p z = p z) (hq₀ : ∀ z, q z * q z = q z)
    (hsmall : ∀ z, 4 * (‖q z - p z‖ * (1 + 2 * ‖p z‖ + ‖q z - p z‖)) < 1) :
    ∃ K : I × Z → A, Continuous K ∧ (∀ z, K z * K z = K z) ∧
      (∀ z, K (0, z) = p z) ∧ (∀ z, K (1, z) = q z) ∧
      (∀ z t, p z = q z → K (t, z) = p z) := by
  obtain ⟨K, hK, hKi, hK₀, hK₁, hKE⟩ := exists_nearbyIdempotentCorrectionHomotopy (𝕜 := 𝕜) hp hq hp₀ hsmall
  exact ⟨K, hK, hKi, hK₀, fun z => (hK₁ z).trans (Bost.idemFix_of_idem (hq₀ z)), hKE⟩

end Bost.Analytic

namespace Bost.Analytic

section InverseClosed

open scoped Ring

variable {𝕜 A D Z : Type*} [RCLike 𝕜] [NormedRing A] [NormedSpace 𝕜 A] [CompleteSpace A]
    [NormedRing D] [NormedSpace 𝕜 D] [CompleteSpace D] [TopologicalSpace Z]

theorem exists_idempotentHomotopy_of_near_image (φ : A →+* D)
    (hφs : ∀ (x : 𝕜) (a : A), φ (x • a) = x • φ a) (hunit : ∀ a, IsUnit (φ a) → IsUnit a)
    {p q : Z → A} (hp : Continuous p) (hq : Continuous q)
    (hp₀ : ∀ z, p z * p z = p z) (hq₀ : ∀ z, q z * q z = q z)
    (hsmall : ∀ z, ‖φ (p z) - φ (q z)‖ * (2 * ‖φ (p z)‖ + ‖(1 : D)‖) < 1) :
    ∃ K : I × Z → A, Continuous K ∧ (∀ z, K z * K z = K z) ∧
      (∀ z, K (0, z) = p z) ∧ (∀ z, K (1, z) = q z) ∧
      (∀ z t, p z = q z → K (t, z) = p z) := by
  let c (z : Z) := (p z - q z) * (p z + p z - 1)
  let a (z : I × Z) : A := 1 - (algebraMap ℝ 𝕜 (z.1 : ℝ)) • c z.2
  have hcoef : Continuous (fun z : I × Z => algebraMap ℝ 𝕜 (z.1 : ℝ)) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous c := (hp.sub hq).mul ((hp.add hp).sub continuous_const)
  have ha : Continuous a := continuous_const.sub (hcoef.smul (hc.comp continuous_snd))
  have haU (z : I × Z) : IsUnit (a z) := by
    apply hunit
    dsimp only [a]
    rw [map_sub, map_one, hφs]
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul]
    change ‖((z.1 : ℝ) : 𝕜)‖ * ‖φ (c z.2)‖ < 1
    rw [RCLike.norm_ofReal, abs_of_nonneg z.1.property.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans_lt ?_
    refine lt_of_le_of_lt ?_ (hsmall z.2)
    dsimp only [c]
    rw [map_mul, map_sub, map_sub, map_add, map_one]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc
      _ ≤ ‖φ (p z.2) + φ (p z.2)‖ + ‖(1 : D)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖φ (p z.2)‖ + ‖(1 : D)‖ := by
        rw [two_mul]
        exact add_le_add (norm_add_le (φ (p z.2)) (φ (p z.2))) le_rfl
  have hainv : Continuous fun z => (a z)⁻¹ʳ := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨u, hu⟩ := haU z
    have hinv : ContinuousAt Ring.inverse (a z) :=
      hu ▸ NormedRing.inverse_continuousAt u
    exact hinv.comp ha.continuousAt
  let K (z : I × Z) := a z * p z.2 * (a z)⁻¹ʳ
  refine ⟨K, (ha.mul (hp.comp continuous_snd)).mul hainv, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only [K]
    calc
      _ = a z * (p z.2 * ((a z)⁻¹ʳ * a z) * p z.2) * (a z)⁻¹ʳ := by noncomm_ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ (haU z), mul_one, hp₀]
  · intro z
    simp [K, a, Ring.inverse_one]
  · intro z
    have h : a (1, z) = q z * p z + (1 - q z) * (1 - p z) := by
      change 1 - (algebraMap ℝ 𝕜 (1 : ℝ)) • c z = _
      rw [map_one, one_smul]
      calc
        _ = q z * p z + (1 - q z) * (1 - p z) - ((p z * p z + p z * p z) - (p z + p z)) := by
          dsimp only [c]
          noncomm_ring
        _ = _ := by rw [hp₀, sub_self, sub_zero]
    have he : a (1, z) * p z = q z * a (1, z) := by
      have hp' : (1 - p z) * p z = 0 := by rw [sub_mul, one_mul, hp₀, sub_self]
      have hq' : q z * (1 - q z) = 0 := by rw [mul_sub, mul_one, hq₀, sub_self]
      rw [h, add_mul, mul_add, mul_assoc (q z) (p z) (p z), hp₀ z,
        ← mul_assoc (q z) (q z) (p z), hq₀ z,
        mul_assoc (1 - q z) (1 - p z) (p z), hp', mul_zero,
        ← mul_assoc (q z) (1 - q z) (1 - p z), hq', zero_mul]
    exact (congrArg (fun v : A => v * (a (1, z))⁻¹ʳ) he).trans
      (Ring.mul_inverse_cancel_right (a (1, z)) (q z) (haU (1, z)))
  · intro z t h
    have h₀ : c z = 0 := by rw [show c z = (p z - q z) * (p z + p z - 1) from rfl, h, sub_self, zero_mul]
    simp [K, a, h₀, Ring.inverse_one]

variable [CompactSpace Z]

theorem exists_idempotentHomotopies_of_approximation (φ : A →+* D)
    (hφs : ∀ (x : 𝕜) (a : A), φ (x • a) = x • φ a) (hunit : ∀ a, IsUnit (φ a) → IsUnit a)
    {p q : Z → A} (hp : Continuous p) (hq : Continuous q)
    (hp₀ : ∀ z, p z * p z = p z) (hq₀ : ∀ z, q z * q z = q z)
    {P : I × Z → D} (hP : Continuous P) (hP₀ : ∀ z, P (0, z) = φ (p z)) (hP₁ : ∀ z, P (1, z) = φ (q z))
    {S : Set Z} (hpS : ∀ z ∈ S, p z = q z)
    (hlift : ∀ ε : ℝ, 0 < ε → ∃ Q : I × Z → A, Continuous Q ∧ (∀ z, Q z * Q z = Q z) ∧
      (∀ z ∈ S, ∀ t, Q (t, z) = p z) ∧ (∀ z, ‖φ (Q z) - P z‖ < ε)) :
    ∃ (Q K₀ K₁ : I × Z → A), Continuous Q ∧ Continuous K₀ ∧ Continuous K₁ ∧
      (∀ z, Q z * Q z = Q z) ∧ (∀ z, K₀ z * K₀ z = K₀ z) ∧ (∀ z, K₁ z * K₁ z = K₁ z) ∧
      (∀ z, K₀ (0, z) = p z) ∧ (∀ z, K₀ (1, z) = Q (0, z)) ∧
      (∀ z, K₁ (0, z) = q z) ∧ (∀ z, K₁ (1, z) = Q (1, z)) ∧
      (∀ z ∈ S, ∀ t, Q (t, z) = p z ∧ K₀ (t, z) = p z ∧ K₁ (t, z) = q z) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hP.norm).bddAbove
  let L := 2 * max C 0 + ‖(1 : D)‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hbound (z : I × Z) : 2 * ‖P z‖ + ‖(1 : D)‖ ≤ L := by
    have hCz : ‖P z‖ ≤ C := hC ⟨z, Set.mem_univ _, rfl⟩
    dsimp only [L]
    linarith [le_max_left C 0]
  have hε : 0 < (2 * L)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨Q, hQ, hQi, hQS, hclose⟩ := hlift _ hε
  have hcent (w : I × Z) : ‖P w - φ (Q w)‖ * (2 * ‖P w‖ + ‖(1 : D)‖) < 1 := calc
    _ ≤ ‖P w - φ (Q w)‖ * L := mul_le_mul_of_nonneg_left (hbound w) (norm_nonneg _)
    _ < (2 * L)⁻¹ * L := mul_lt_mul_of_pos_right ((norm_sub_rev _ _).trans_lt (hclose w)) hL
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num
  have hQ₀ : Continuous (fun z : Z => Q (0, z)) := hQ.comp (continuous_const.prodMk continuous_id)
  have hQ₁ : Continuous (fun z : Z => Q (1, z)) := hQ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K₀, hK₀, hK₀i, hK₀₀, hK₀₁, hK₀S⟩ :=
    exists_idempotentHomotopy_of_near_image φ hφs hunit hp hQ₀ hp₀ (fun z => hQi (0, z)) (fun z => by
      rw [← hP₀ z]
      exact hcent (0, z))
  obtain ⟨K₁, hK₁, hK₁i, hK₁₀, hK₁₁, hK₁S⟩ :=
    exists_idempotentHomotopy_of_near_image φ hφs hunit hq hQ₁ hq₀ (fun z => hQi (1, z)) (fun z => by
      rw [← hP₁ z]
      exact hcent (1, z))
  exact ⟨Q, K₀, K₁, hQ, hK₀, hK₁, hQi, hK₀i, hK₁i, hK₀₀, hK₀₁, hK₁₀, hK₁₁,
    fun z hz t => ⟨hQS z hz t, hK₀S z t (hQS z hz 0).symm,
      hK₁S z t ((hpS z hz).symm.trans (hQS z hz 1).symm)⟩⟩

end InverseClosed

end Bost.Analytic
