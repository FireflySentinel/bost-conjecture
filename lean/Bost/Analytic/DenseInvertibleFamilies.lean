module

public import Bost.Analytic.DenseFamilyApproximation
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section
open Set
open scoped unitInterval

namespace Bost.Analytic

variable {𝕜 A B Z : Type*} [RCLike 𝕜] [NormedRing A] [NormedSpace 𝕜 A]
    [NormedRing B] [NormedSpace 𝕜 B] [CompleteSpace B]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

theorem exists_denseInvertibleFamilyLift (φ : A →ₗ[𝕜] B) (hφcont : Continuous φ) (hd : DenseRange φ)
    (hu : ∀ a, IsUnit (φ a) → IsUnit a)
    (p : Z → B) (hp : Continuous p) (hunits : ∀ z, IsUnit (p z))
    {E : Set Z} (hE : IsClosed E) (a₀ : Z → A) (ha₀ : Continuous a₀)
    (ha₀E : ∀ z ∈ E, φ (a₀ z) = p z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Z → A) (K : I × Z → B), Continuous a ∧ (∀ z, IsUnit (a z)) ∧
      (∀ z ∈ E, a z = a₀ z) ∧ (∀ z, ‖φ (a z) - p z‖ < ε) ∧
      Continuous K ∧ (∀ z, IsUnit (K z)) ∧ (∀ z, K (0, z) = p z) ∧
      (∀ z, K (1, z) = φ (a z)) ∧ (∀ z ∈ E, ∀ t, K (t, z) = p z) := by
  let L := φ
  let U : Set B := {x | IsUnit x}
  have hP : range p ⊆ U := by rintro _ ⟨z, rfl⟩; exact hunits z
  obtain ⟨δ, hδ, hU⟩ := (isCompact_range hp).exists_thickening_subset_open
    (Units.isOpen (R := B)) hP
  let e := min δ ε
  have he : 0 < e := lt_min hδ hε
  have hed : e ≤ δ := min_le_left _ _
  have heε : e ≤ ε := min_le_right _ _
  have hφ : Continuous (fun z => φ (a₀ z)) := hφcont.comp ha₀
  have hb (z : Z) (hz : z ∈ E) : p z - φ (a₀ z) = 0 := by rw [ha₀E z hz, sub_self]
  obtain ⟨b, hbcont, hbE, hbε⟩ := exists_family_approximation_through_dense L hd (hp.sub hφ) hE hb he
  let a (z : Z) := a₀ z + b z
  have ha : Continuous a := ha₀.add hbcont
  have ha0 (z : Z) (hz : z ∈ E) : a z = a₀ z := by simp [a, hbE z hz]
  have haε (z : Z) : ‖φ (a z) - p z‖ < e := by
    have h : φ (a z) - p z = L (b z) - (p z - φ (a₀ z)) := by
      dsimp only [a]
      rw [map_add]
      change φ (a₀ z) + φ (b z) - p z = φ (b z) - (p z - φ (a₀ z))
      abel
    exact (congrArg (fun x : B => ‖x‖) h).trans_lt (hbε z)
  have hnear (z : Z) (y : B) (hy : ‖y - p z‖ < δ) : IsUnit y := by
    apply hU
    exact Metric.mem_thickening_iff.mpr ⟨p z, ⟨z, rfl⟩, (dist_eq_norm y (p z)).trans_lt hy⟩
  let K (z : I × Z) := p z.2 + (algebraMap ℝ 𝕜 (z.1 : ℝ)) • (φ (a z.2) - p z.2)
  have hcoef : Continuous (fun z : I × Z => algebraMap ℝ 𝕜 (z.1 : ℝ)) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hK : Continuous K := (hp.comp continuous_snd).add
    (hcoef.smul (((hφcont.comp ha).comp continuous_snd).sub (hp.comp continuous_snd)))
  refine ⟨a, K, ha, fun z => hu _ (hnear z _ ((haε z).trans_le hed)), ha0,
    fun z => (haε z).trans_le heε, hK, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, z⟩
    apply hnear z
    calc
      _ = (t : ℝ) * ‖φ (a z) - p z‖ := by
        dsimp only [K]
        rw [add_sub_cancel_left, norm_smul]
        change ‖((t : ℝ) : 𝕜)‖ * _ = _
        rw [RCLike.norm_ofReal, abs_of_nonneg t.property.1]
      _ ≤ ‖φ (a z) - p z‖ := mul_le_of_le_one_left (norm_nonneg _) t.property.2
      _ < δ := (haε z).trans_le hed
  · intro z
    simp [K]
  · intro z
    simp [K]
  · intro z hz t
    simp [K, ha0 z hz, ha₀E z hz]

theorem exists_denseInvertibleHomotopyLift (φ : A →ₗ[𝕜] B) (hφcont : Continuous φ) (hd : DenseRange φ)
    (hu : ∀ a, IsUnit (φ a) → IsUnit a)
    (p₀ p₁ : Z → A) (hp₀ : Continuous p₀) (hp₁ : Continuous p₁)
    (K : I × Z → B) (hK : Continuous K) (hKu : ∀ z, IsUnit (K z))
    (hK₀ : ∀ z, K (0, z) = φ (p₀ z)) (hK₁ : ∀ z, K (1, z) = φ (p₁ z))
    {S : Set Z} (hS : IsClosed S) (hpS : ∀ z ∈ S, p₀ z = p₁ z)
    (hKS : ∀ z ∈ S, ∀ t, K (t, z) = φ (p₀ z)) :
    ∃ P : I × Z → A, Continuous P ∧ (∀ z, IsUnit (P z)) ∧
      (∀ z, P (0, z) = p₀ z) ∧ (∀ z, P (1, z) = p₁ z) ∧ (∀ z ∈ S, ∀ t, P (t, z) = p₀ z) := by
  let E : Set (I × Z) := Prod.fst ⁻¹' ({0} ∪ {1}) ∪ Prod.snd ⁻¹' S
  have hE : IsClosed E := ((isClosed_singleton.union isClosed_singleton).preimage continuous_fst).union
    (hS.preimage continuous_snd)
  let a₀ (z : I × Z) := p₀ z.2 + (algebraMap ℝ 𝕜 (z.1 : ℝ)) • (p₁ z.2 - p₀ z.2)
  have hcoef : Continuous (fun z : I × Z => algebraMap ℝ 𝕜 (z.1 : ℝ)) :=
    (algebraMap_isometry ℝ 𝕜).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have ha₀ : Continuous a₀ := (hp₀.comp continuous_snd).add
    (hcoef.smul ((hp₁.comp continuous_snd).sub (hp₀.comp continuous_snd)))
  have ha₀0 (z : Z) : a₀ (0, z) = p₀ z := by simp [a₀]
  have ha₀1 (z : Z) : a₀ (1, z) = p₁ z := by simp [a₀]
  have ha₀S (z : Z) (hz : z ∈ S) (t : I) : a₀ (t, z) = p₀ z := by simp [a₀, hpS z hz]
  have he (z : I × Z) (hz : z ∈ E) : φ (a₀ z) = K z := by
    rcases z with ⟨t, z⟩
    rcases hz with (ht | ht) | hz
    · change t = 0 at ht
      subst t
      exact (congrArg φ (ha₀0 z)).trans (hK₀ z).symm
    · change t = 1 at ht
      subst t
      exact (congrArg φ (ha₀1 z)).trans (hK₁ z).symm
    · exact (congrArg φ (ha₀S z hz t)).trans (hKS z hz t).symm
  obtain ⟨P, _, hP, hPu, hPE, _⟩ := exists_denseInvertibleFamilyLift φ hφcont hd hu K hK hKu hE a₀ ha₀ he zero_lt_one
  exact ⟨P, hP, hPu, fun z => (hPE (0, z) (Or.inl (Or.inl rfl))).trans (ha₀0 z),
    fun z => (hPE (1, z) (Or.inl (Or.inr rfl))).trans (ha₀1 z),
    fun z hz t => (hPE (t, z) (Or.inr hz)).trans (ha₀S z hz t)⟩

end Bost.Analytic
