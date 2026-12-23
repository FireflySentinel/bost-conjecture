module

public import Bost.Amenable.Asymptotic.Morphism
public import Bost.Amenable.Asymptotic.SuspensionMorphism
public import Bost.Amenable.Asymptotic.Equivalence
public import Bost.Amenable.Asymptotic.UniformAsymptotics

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

local notation "T" => Set.Ici (1 : ℝ)

theorem eventually_norm_le_of_isCompact {Z E : Type*} [TopologicalSpace Z]
    [SeminormedAddCommGroup E] (F : T → Z → E) (heq : Equicontinuous F) (g : Z → ℝ)
    (hg : Continuous g) (h : ∀ z, ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, ‖F s z‖ ≤ g z + ε) (C : Set Z)
    (hC : IsCompact C) : ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, ∀ z ∈ C, ‖F s z‖ ≤ g z + ε := by
  intro ε hε
  have hU (z : Z) : ∀ᶠ z' in 𝓝 z, (∀ s, dist (F s z) (F s z') < ε / 3) ∧
      dist (g z') (g z) < ε / 3 :=
    (Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (heq z) (ε / 3) (by positivity)).and
      (Metric.tendsto_nhds.mp (hg.tendsto z) (ε / 3) (by positivity))
  obtain ⟨S, -, hS⟩ := hC.elim_nhds_subcover _ fun z _ => hU z
  have hc : ∀ᶠ s in atTop, ∀ z ∈ S, ‖F s z‖ ≤ g z + ε / 3 :=
    S.eventually_all.mpr fun z _ => h z _ (by positivity)
  filter_upwards [hc] with s hs z hz
  obtain ⟨z₀, hz₀, hmem⟩ := mem_iUnion₂.mp (hS hz)
  obtain ⟨h1, h2⟩ := hmem
  have h3 : ‖F s z‖ ≤ ‖F s z₀‖ + ε / 3 := by
    have h4 := norm_le_insert (F s z₀) (F s z)
    rw [← dist_eq_norm] at h4
    exact h4.trans (add_le_add le_rfl (h1 s).le)
  rw [Real.dist_eq, abs_lt] at h2
  linarith [hs z₀ hz₀, h2.1]

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

theorem AsymptoticMorphism.eventually_norm_sub_le (φ : AsymptoticMorphism α β)
    [α.StronglyContinuous] [β.StronglyContinuous] (a b : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ‖φ.map t a - φ.map t b‖ ≤ ‖a - b‖ + ε := by
  have h := (φ.asymptotic_add (a - b) b).norm
  rw [norm_zero] at h
  filter_upwards [h.eventually_le_const (show 0 < ε / 2 by positivity),
    φ.eventually_norm_lt (a - b) (half_pos hε)] with t h1 h2
  rw [sub_add_cancel] at h1
  have e : φ.map t a - φ.map t b =
      (φ.map t a - φ.map t (a - b) - φ.map t b) + φ.map t (a - b) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [h2.le]

theorem tendsto_suspensionMorphism_section (φ : AsymptoticMorphism α β)
    (σ : AsymptoticMorphism (suspensionAction α 1) (suspensionAction β 1))
    (hσ : ∀ (f : Susp 1 A), ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, ‖σ.map t f x - φ.map t (f x)‖ < ε)
    (f : C₀(openCube 1, ℂ)) (a : A) :
    Tendsto (fun t => σ.map t (scalarCoefficientSection f a) -
      scalarCoefficientSection f (φ.map t a)) atTop (𝓝 0) := by
  let H (t : T) (c : ℂ) : B := φ.map t (c • a) - c • φ.map t a
  obtain ⟨M, hM⟩ := φ.bounded a
  have hH : Equicontinuous H := by
    have h1 : Equicontinuous fun (t : T) (c : ℂ) => φ.map t (c • a) := by
      refine fun c => ?_
      refine Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mpr fun ε hε => ?_
      have h := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp
        (φ.equicontinuous (c • a)) ε hε
      exact (continuous_id.smul continuous_const).continuousAt.eventually h
    have h2 : Equicontinuous fun (t : T) (c : ℂ) => c • φ.map t a := by
      refine (LipschitzWith.uniformEquicontinuous _ (Real.toNNReal M) fun t => ?_).equicontinuous
      refine LipschitzWith.of_dist_le_mul fun c c' => ?_
      rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM t).trans (Real.le_coe_toNNReal M)) (norm_nonneg _)
    refine fun c => Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    filter_upwards [Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (h1 c) (ε / 2)
      (half_pos hε), Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (h2 c) (ε / 2)
      (half_pos hε)] with c' hc1 hc2 t
    refine lt_of_le_of_lt (dist_sub_sub_le _ _ _ _) ?_
    linarith [hc1 t, hc2 t]
  have hC := isCompact_insert_zero_range f
  have hunif := eventually_norm_le_of_isCompact H hH (fun _ => 0) continuous_const (fun c ε hε => by
    have h := (φ.asymptotic_smul c a).norm
    rw [norm_zero] at h
    exact (h.eventually_le_const hε).mono fun t ht => ht.trans_eq (zero_add _).symm) _ hC
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hσ (scalarCoefficientSection f a) (ε / 3) (by positivity),
    hunif (ε / 3) (by positivity)] with t h1 h2
  rw [dist_zero_right]
  have h3 : ‖σ.map t (scalarCoefficientSection f a) -
      scalarCoefficientSection f (φ.map t a)‖ ≤ 2 * ε / 3 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    change ‖σ.map t (scalarCoefficientSection f a) x - f x • φ.map t a‖ ≤ _
    have h4 := h1 x
    change ‖σ.map t (scalarCoefficientSection f a) x - φ.map t (f x • a)‖ < ε / 3 at h4
    have h5 := h2 (f x) (Or.inr ⟨x, rfl⟩)
    rw [zero_add] at h5
    refine (norm_sub_le_norm_sub_add_norm_sub _ (φ.map t (f x • a)) _).trans ?_
    change _ + ‖H t (f x)‖ ≤ _
    linarith
  linarith

end Bost.Asymptotic
