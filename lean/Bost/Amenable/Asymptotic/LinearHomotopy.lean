module

public import Bost.Amenable.Asymptotic.Morphism

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

def segment (x y : B) : C(I, B) :=
  ⟨fun r => x + (r : ℝ) • (y - x),
    continuous_const.add (continuous_subtype_val.smul continuous_const)⟩

theorem segment_apply (x y : B) (r : I) : segment x y r = x + (r : ℝ) • (y - x) := rfl

theorem norm_segment_le (x y : B) : ‖segment x y‖ ≤ max ‖x‖ ‖y‖ := by
  refine (ContinuousMap.norm_le _ (le_max_of_le_left (norm_nonneg _))).mpr fun r => ?_
  have h : segment x y r ∈ Metric.closedBall (0 : B) (max ‖x‖ ‖y‖) := by
    have h' : segment x y r = (1 - (r : ℝ)) • x + (r : ℝ) • y := by
      rw [segment_apply, sub_smul, one_smul, smul_sub]
      abel
    rw [h']
    exact convex_closedBall (0 : B) _ (mem_closedBall_zero_iff.mpr (le_max_left _ _))
      (mem_closedBall_zero_iff.mpr (le_max_right _ _)) (by linarith [r.property.2]) r.property.1
      (by ring)
  exact mem_closedBall_zero_iff.mp h

theorem segment_sub (x y z w : B) : segment x y - segment z w = segment (x - z) (y - w) := by
  refine ContinuousMap.ext fun r => ?_
  change (x + (r : ℝ) • (y - x)) - (z + (r : ℝ) • (w - z)) =
    (x - z) + (r : ℝ) • ((y - w) - (x - z))
  simp only [smul_sub]
  abel

theorem tendsto_segment {ι : Type*} {l : Filter ι} {x y : ι → B}
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i => segment (x i) (y i)) l (𝓝 0) := by
  refine squeeze_zero_norm (fun i => norm_segment_le _ _) ?_
  have h := hx.norm.max hy.norm
  rwa [norm_zero, max_self] at h

theorem AsymptoticEquivalent.nonempty_homotopy {φ ψ : AsymptoticMorphism α β}
    (h : AsymptoticEquivalent φ ψ) : Nonempty (Homotopy φ ψ) := by
  let p (t : Set.Ici (1 : ℝ)) (a : A) : C(I, B) := segment (φ.map t a) (ψ.map t a)
  refine ⟨{
    path := {
      map := p
      bounded := fun a => ?_
      continuous_time := fun a => ?_
      equicontinuous_orbit := ?_
      asymptotic_mul := fun a b => ?_
      asymptotic_add := fun a b => ?_
      asymptotic_smul := fun c a => ?_
      asymptotic_star := fun a => ?_
      asymptotic_equivariant := fun g a => ?_ }
    start := fun t a => ?_
    finish := fun t a => ?_ }⟩
  · obtain ⟨M, hM⟩ := φ.bounded a
    obtain ⟨N, hN⟩ := ψ.bounded a
    exact ⟨max M N, fun t => (norm_segment_le _ _).trans (max_le_max (hM t) (hN t))⟩
  · refine continuous_iff_continuousAt.mpr fun t₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp ((φ.continuous_time a).tendsto t₀)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp ((ψ.continuous_time a).tendsto t₀)
    have h3 := h1.max h2
    rw [max_self] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h3
    change ‖segment _ _ - segment _ _‖ ≤ _
    rw [segment_sub]
    exact norm_segment_le _ _
  · refine fun z₀ => Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    have h1 := Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous_orbit z₀) (ε / 2) (half_pos hε)
    have h2 := Metric.equicontinuousAt_iff_right.mp (ψ.equicontinuous_orbit z₀) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with z h1 h2 t
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine (ContinuousMap.dist_le (half_pos hε).le).mpr fun r => ?_
    have he (w : G × A) : (sectionAction (J := I) β w.1 (p t w.2)) r =
        segment (β w.1 (φ.map t w.2)) (β w.1 (ψ.map t w.2)) r := by
      change β w.1 (φ.map t w.2 + (r : ℝ) • (ψ.map t w.2 - φ.map t w.2)) = _
      rw [map_add, ← Complex.coe_smul (r : ℝ), β.smul_toMonoidHom, Complex.coe_smul, map_sub]
      rfl
    rw [he, he, dist_eq_norm, ← ContinuousMap.sub_apply, segment_sub]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans ((norm_segment_le _ _).trans (max_le ?_ ?_))
    · rw [← dist_eq_norm]
      exact (h1 t).le
    · rw [← dist_eq_norm]
      exact (h2 t).le
  · have hd : Tendsto (fun t => φ.map t a - ψ.map t a) atTop (𝓝 0) := h a
    have he : Tendsto (fun t => φ.map t b - ψ.map t b) atTop (𝓝 0) := h b
    have h1 := tendsto_segment (φ.asymptotic_mul a b) (ψ.asymptotic_mul a b)
    have h2 : Tendsto (fun t => ‖φ.map t a - ψ.map t a‖ * ‖φ.map t b - ψ.map t b‖) atTop (𝓝 0) := by
      have h := hd.norm.mul he.norm
      rwa [norm_zero, mul_zero] at h
    have h3 : Tendsto (fun t => segment (φ.map t a * φ.map t b) (ψ.map t a * ψ.map t b) -
        p t a * p t b) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun t => ?_) h2
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun r => ?_
      have hid : (segment (φ.map t a * φ.map t b) (ψ.map t a * ψ.map t b) - p t a * p t b) r =
          ((r : ℝ) * (1 - (r : ℝ))) • ((ψ.map t a - φ.map t a) * (ψ.map t b - φ.map t b)) := by
        change (φ.map t a * φ.map t b + (r : ℝ) • (ψ.map t a * ψ.map t b - φ.map t a * φ.map t b)) -
          (φ.map t a + (r : ℝ) • (ψ.map t a - φ.map t a)) *
            (φ.map t b + (r : ℝ) • (ψ.map t b - φ.map t b)) = _
        simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
          smul_add, smul_smul, mul_one]
        module
      have hr : ‖(r : ℝ) * (1 - (r : ℝ))‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (mul_nonneg r.property.1 (by linarith [r.property.2]))]
        exact (mul_le_mul r.property.2 (show 1 - (r : ℝ) ≤ 1 by linarith [r.property.1])
          (by linarith [r.property.2]) zero_le_one).trans_eq (mul_one _)
      rw [hid, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hr).trans ?_
      refine (norm_mul_le _ _).trans_eq ?_
      rw [norm_sub_rev, norm_sub_rev (ψ.map t b)]
    have h4 := h1.add h3
    rw [add_zero] at h4
    refine h4.congr fun t => ?_
    change segment (φ.map t (a * b) - φ.map t a * φ.map t b)
      (ψ.map t (a * b) - ψ.map t a * ψ.map t b) +
        (segment (φ.map t a * φ.map t b) (ψ.map t a * ψ.map t b) - p t a * p t b) =
      segment (φ.map t (a * b)) (ψ.map t (a * b)) - p t a * p t b
    rw [← segment_sub]
    abel
  · refine (tendsto_segment (φ.asymptotic_add a b) (ψ.asymptotic_add a b)).congr fun t => ?_
    change segment _ _ = segment _ _ - segment _ _ - segment _ _
    rw [segment_sub, segment_sub]
  · refine (tendsto_segment (φ.asymptotic_smul c a) (ψ.asymptotic_smul c a)).congr fun t => ?_
    rw [← segment_sub]
    refine congrArg _ (ContinuousMap.ext fun r => ?_)
    change c • φ.map t a + (r : ℝ) • (c • ψ.map t a - c • φ.map t a) =
      c • (φ.map t a + (r : ℝ) • (ψ.map t a - φ.map t a))
    rw [smul_add, smul_comm c (r : ℝ), smul_sub c]
  · refine (tendsto_segment (φ.asymptotic_star a) (ψ.asymptotic_star a)).congr fun t => ?_
    rw [← segment_sub]
    refine congrArg _ (ContinuousMap.ext fun r => ?_)
    change star (φ.map t a) + (r : ℝ) • (star (ψ.map t a) - star (φ.map t a)) =
      star (φ.map t a + (r : ℝ) • (ψ.map t a - φ.map t a))
    rw [star_add, star_smul, star_trivial (r : ℝ), star_sub]
  · refine (tendsto_segment (φ.asymptotic_equivariant g a)
      (ψ.asymptotic_equivariant g a)).congr fun t => ?_
    rw [← segment_sub]
    refine congrArg _ (ContinuousMap.ext fun r => ?_)
    change β g (φ.map t a) + (r : ℝ) • (β g (ψ.map t a) - β g (φ.map t a)) =
      β g (φ.map t a + (r : ℝ) • (ψ.map t a - φ.map t a))
    rw [map_add, ← Complex.coe_smul (r : ℝ) (ψ.map t a - φ.map t a), β.smul_toMonoidHom,
      Complex.coe_smul, map_sub]
  · change φ.map t a + ((0 : I) : ℝ) • (ψ.map t a - φ.map t a) = _
    rw [Icc.coe_zero, zero_smul, add_zero]
  · change φ.map t a + ((1 : I) : ℝ) • (ψ.map t a - φ.map t a) = _
    rw [Icc.coe_one, one_smul, add_sub_cancel]

end Bost.Asymptotic
