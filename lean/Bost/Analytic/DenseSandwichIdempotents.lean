module

public import Bost.Analytic.DenseSandwichPowers
public import Bost.IdemFix

@[expose] public section

noncomputable section
open Set

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] {A D T Z : Type*}
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [NormedRing D] [NormedAlgebra 𝕜 D] [NormOneClass D]
    [NormedRing T] [TopologicalSpace Z] [CompactSpace Z]

theorem continuous_idemFix_of_dense_sandwich (φ : A →ₐ[𝕜] D) (hφ : Continuous φ)
    {S : Set A} (hs : ∀ d ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖d * (a * d)‖ ≤ C * ‖φ a‖)
    (a : Z → A) (ha : Continuous a)
    (hclosure : ∀ z, (4 : 𝕜) • (a z - a z * a z) ∈ closure S)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hr : ∀ z, 4 * ‖φ (a z) - φ (a z) * φ (a z)‖ ≤ r) :
    Continuous (fun z => Bost.idemFix (a z)) ∧
      (∀ z, Bost.idemFix (a z) * Bost.idemFix (a z) = Bost.idemFix (a z)) ∧
      (∀ z, φ (Bost.idemFix (a z)) = Bost.idemFix (φ (a z))) ∧
      (∀ (p : A →+* T), Continuous p → (∀ z, p (a z) * p (a z) = p (a z)) →
        ∀ z, p (Bost.idemFix (a z)) = p (a z)) := by
  let x (z : Z) := (4 : 𝕜) • (a z - a z * a z)
  have hx : Continuous x := (ha.sub (ha.mul ha)).const_smul _
  have hxR (z : Z) : ‖φ (x z)‖ ≤ r := by
    dsimp only [x]
    simpa only [map_smul, map_sub, map_mul, norm_smul, RCLike.norm_ofNat] using hr z
  obtain ⟨C, s, _, hs₀, hs₁, hpower⟩ :=
    exists_uniform_pow_le_of_dense_sandwich φ.toRingHom hs x hx hclosure hr₀ hr₁ hxR
  have hg : Summable (fun n : ℕ => C * s ^ n) :=
    (summable_geometric_of_lt_one hs₀ hs₁).mul_left C
  have hterm (z : Z) : Summable (fun n : ℕ => ‖x z ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hpower z) hg
  have htc (z : Z) : Summable (fun n : ℕ => ‖Bost.tc n • (a z - a z * a z) ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (Bost.norm_tc_term_le_scaled_pow (𝕜 := 𝕜) (a z - a z * a z)) (hterm z)
  refine ⟨Bost.continuous_idemFix_of_norm_scaled_pow_tail_le (𝕜 := 𝕜) ha 0 hg
    (fun n z => (add_zero n).symm ▸ hpower z n),
    fun z => Bost.idemFix_mul_self_of_summable_scaled_pow (𝕜 := 𝕜) (hterm z),
    fun z => Bost.map_idemFix_of_summable φ.toRingHom.toNonUnitalRingHom hφ (htc z), ?_⟩
  intro p hp hpi z
  exact (Bost.map_idemFix_of_summable p.toNonUnitalRingHom hp (htc z)).trans (Bost.idemFix_of_idem (hpi z))

end Bost.Analytic
