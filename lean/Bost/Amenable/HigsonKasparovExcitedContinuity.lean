module

public import Bost.Amenable.HigsonKasparovExcitedScale

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap InnerProductSpace Metric
open scoped ZeroAtInfty BoundedContinuousFunction InnerProductSpace unitInterval

namespace Bost.Amenable.HigsonKasparov

open FockSpace ContinuousField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)

omit [TopologicalSpace.SeparableSpace H] in
theorem continuous_perturbField (g : C₀(ℝ, ℂ)) :
    Continuous fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      ((normalWeight h (affineOriginStage H)).perturb p.1.val p.2.val).oddTransform.fieldHom g := by
  let E := normalWeight h (affineOriginStage H)
  refine continuous_iff_continuousAt.mpr fun q => ?_
  let δ (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) : ℝ :=
    |p.1.val / q.1.val - 1| * (1 + |p.2.val - q.2.val| / q.2.val) +
      |p.2.val - q.2.val| / q.2.val
  have hr : Continuous fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => p.1.val :=
    continuous_subtype_val.comp continuous_fst
  have hα : Continuous fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => p.2.val :=
    continuous_subtype_val.comp continuous_snd
  have hδc : Continuous δ :=
    (((hr.div_const _).sub continuous_const).abs.mul
      (continuous_const.add ((hα.sub continuous_const).abs.div_const _))).add
      ((hα.sub continuous_const).abs.div_const _)
  have hδ : Tendsto δ (𝓝 q) (𝓝 0) := by
    have h₁ := hδc.tendsto q
    have h₂ : δ q = 0 := by
      simp only [δ, div_self q.1.property.ne', sub_self, abs_zero, zero_mul, zero_div, add_zero]
    rwa [h₂] at h₁
  have hδ₀ (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) : 0 ≤ δ p := by
    have hq : 0 < q.2.val := q.2.property
    positivity
  have hcomp (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) : OddTransform.Comparable
      (E.perturb q.1.val q.2.val).oddTransform (E.perturb p.1.val p.2.val).oddTransform (δ p) := by
    refine Diagonalization.comparable_of_weights (E.perturb q.1.val q.2.val)
      (E.perturb p.1.val p.2.val) rfl (hδ₀ p) fun i => ?_
    have he : 0 ≤ E.weight i := normalWeight_nonneg h _ i
    have hr₀ : 0 < q.1.val := q.1.property
    have hα₀ : 0 < q.2.val := q.2.property
    have hα₁ : 0 < p.2.val := p.2.property
    have hb : 0 < 1 + q.2.val * E.weight i := by positivity
    set u := (1 + p.2.val * E.weight i) / (1 + q.2.val * E.weight i) with hu
    have hu₁ : |u - 1| ≤ |p.2.val - q.2.val| / q.2.val := by
      have e : u - 1 = (p.2.val - q.2.val) * E.weight i / (1 + q.2.val * E.weight i) := by
        rw [hu, div_sub_one hb.ne']
        ring
      rw [e, abs_div, abs_mul, abs_of_nonneg he, abs_of_pos hb, div_le_div_iff₀ hb hα₀]
      nlinarith [abs_nonneg (p.2.val - q.2.val)]
    have hu₀ : 0 ≤ u := div_nonneg (by positivity) hb.le
    have hu₂ : u ≤ 1 + |p.2.val - q.2.val| / q.2.val := by
      linarith [(le_abs_self (u - 1)).trans hu₁]
    change |p.1.val * (1 + p.2.val * E.weight i) - q.1.val * (1 + q.2.val * E.weight i)| ≤
      δ p * |q.1.val * (1 + q.2.val * E.weight i)|
    have e : p.1.val * (1 + p.2.val * E.weight i) - q.1.val * (1 + q.2.val * E.weight i) =
        ((p.1.val / q.1.val - 1) * u + (u - 1)) * (q.1.val * (1 + q.2.val * E.weight i)) := by
      rw [hu]
      field_simp
      ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ hu₁)) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg hu₀]
    exact mul_le_mul_of_nonneg_left hu₂ (abs_nonneg _)
  have ht := OddTransform.tendsto_fieldHom_sub (l := 𝓝 q)
    (fun _ => (E.perturb q.1.val q.2.val).oddTransform)
    (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => (E.perturb p.1.val p.2.val).oddTransform) δ hδ
    (Eventually.of_forall hδ₀) (Eventually.of_forall hcomp) g
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (ht.congr fun p => norm_sub_rev _ _)

omit [TopologicalSpace.SeparableSpace H] in
theorem continuous_excitedPoint (g : C₀(ℝ, ℂ)) :
    Continuous fun p : I × OpenTime × ℝ => excitedPoint h p.1 p.2.1 g p.2.2 := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hl : Continuous fun p : I × OpenTime × ℝ => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun p : I × OpenTime × ℝ => (p.2.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  by_cases hq : 0 < (q.1 : ℝ)
  swap
  · have h0 : excitedPoint h q.1 q.2.1 g q.2.2 = 0 := excitedPoint_of_not_pos h hq _ _ _
    have hq0 : (q.1 : ℝ) = 0 := le_antisymm (not_lt.mp hq) q.1.property.1
    change Tendsto _ (𝓝 q) (𝓝 (excitedPoint h q.1 q.2.1 g q.2.2))
    rw [h0]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R, _, hR'⟩ := exists_norm_excitedPoint_le h g (half_pos hε)
    have hev : ∀ᶠ p in 𝓝 q, R * (p.1 : ℝ) < Real.sqrt p.2.1 := by
      refine (continuous_const.mul hl).continuousAt.eventually_lt
        (Real.continuous_sqrt.comp hs).continuousAt ?_
      change R * (q.1 : ℝ) < Real.sqrt q.2.1
      rw [hq0, mul_zero]
      exact Real.sqrt_pos.mpr q.2.1.property.1
    filter_upwards [hev] with p hp
    rw [dist_zero_right]
    exact (hR' _ _ _ (Or.inl hp.le)).trans_lt (half_lt_self hε)
  have ho : IsOpen {p : I × OpenTime × ℝ | 0 < (p.1 : ℝ)} := isOpen_lt continuous_const hl
  refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hq)
  rw [continuousOn_iff_continuous_domRestrict]
  let X := {p : I × OpenTime × ℝ | 0 < (p.1 : ℝ)}
  let m (p : X) : Ioi (0 : ℝ) × Ioi (0 : ℝ) :=
    (⟨Real.sqrt p.val.2.1 / p.val.1,
        div_pos (Real.sqrt_pos.mpr p.val.2.1.property.1) p.property⟩,
      ⟨p.val.2.1, p.val.2.1.property.1⟩)
  have hm : Continuous m :=
    (((Real.continuous_sqrt.comp (hs.comp continuous_subtype_val)).div
      (hl.comp continuous_subtype_val) fun p => p.property.ne').subtype_mk _).prodMk
      ((hs.comp continuous_subtype_val).subtype_mk _)
  have hf := (continuous_perturbField h g).comp hm
  have hb : Isometry (fun w : C₀(ℝ, Fock (OriginNormal H) →L[ℂ] Fock (OriginNormal H)) =>
      w.toBCF) :=
    Isometry.of_dist_eq fun _ _ => rfl
  have he := (hb.continuous.comp hf).eval
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val) :
      Continuous fun p : X => p.val.2.2)
  refine (he.mul (continuous_const
    (y := 1 - rankOne ℂ FockSpace.vacuum FockSpace.vacuum))).congr fun p => ?_
  exact (excitedPoint_of_pos h p.property _ _ _).symm

end Bost.Amenable.HigsonKasparov
