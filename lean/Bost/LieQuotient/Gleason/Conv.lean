module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.LieQuotient.Gleason

theorem abs_integral_le_of_support {G : Type*} [MeasurableSpace G] (μ : Measure G) (f : G → ℝ)
    {S : Set G} (_hS : MeasurableSet S) (hμS : μ S < ⊤) {c : ℝ} (hc : ∀ y ∈ S, |f y| ≤ c)
    (h0 : ∀ y ∉ S, f y = 0) : |∫ y, f y ∂μ| ≤ c * μ.real S := by
  have := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := f) hμS
    fun y hy => (Real.norm_eq_abs (f y)).trans_le (hc y hy)
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero h0, Real.norm_eq_abs] at this

variable {G : Type*} [Group G]

def dlt (g : G) (f : G → ℝ) : G → ℝ := fun x => f x - f (g⁻¹ * x)

noncomputable def conv [MeasurableSpace G] (μ : Measure G) (ψ η : G → ℝ) : G → ℝ :=
  fun x => ∫ y, ψ y * η (y⁻¹ * x) ∂μ

def IsBump [TopologicalSpace G] [MeasurableSpace G] (ψ : G → ℝ) : Prop :=
  Measurable ψ ∧ (∃ M, ∀ x, |ψ x| ≤ M) ∧ ∃ K, IsCompact K ∧ ∀ x ∉ K, ψ x = 0

def IsBdd [MeasurableSpace G] (η : G → ℝ) : Prop :=
  Measurable η ∧ ∃ M, ∀ x, |η x| ≤ M

theorem abs_dlt_le {f : G → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (g x : G) :
    |dlt g f x| ≤ 2 * M := by
  have h1 := hM x
  have h2 := hM (g⁻¹ * x)
  calc |f x - f (g⁻¹ * x)| ≤ |f x| + |f (g⁻¹ * x)| := abs_sub _ _
    _ ≤ 2 * M := by linarith

omit [Group G] in
theorem IsBump.isBdd [TopologicalSpace G] [MeasurableSpace G] {ψ : G → ℝ} (hψ : IsBump ψ) :
    IsBdd ψ :=
  ⟨hψ.1, hψ.2.1⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem IsBump.dlt {ψ : G → ℝ} (hψ : IsBump ψ) (g : G) : IsBump (dlt g ψ) := by
  obtain ⟨hm, ⟨M, hM⟩, K, hK, hK0⟩ := hψ
  refine ⟨hm.sub (hm.comp (measurable_const_mul g⁻¹)), ⟨2 * M, abs_dlt_le hM g⟩,
    K ∪ (g * ·) '' K, hK.union (hK.image (continuous_const_mul g)), fun x hx => ?_⟩
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hx
  have h2 : ψ (g⁻¹ * x) = 0 := hK0 _ fun h => hx.2 _ h (by group)
  simp [Gleason.dlt, hK0 x hx.1, h2]

variable (μ : Measure G) [μ.IsHaarMeasure]

theorem integrable_conv {ψ η : G → ℝ} (hψ : IsBump ψ) (hη : IsBdd η) (x : G) :
    Integrable (fun y => ψ y * η (y⁻¹ * x)) μ := by
  obtain ⟨hm, ⟨M, hM⟩, K, hK, hK0⟩ := hψ
  obtain ⟨hηm, M', hM'⟩ := hη
  have hi : Integrable ψ μ :=
    (Measure.integrableOn_of_bounded hK.measure_lt_top.ne hm.aestronglyMeasurable (M := M)
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hM y))
      ).integrable_of_forall_notMem_eq_zero hK0
  exact hi.mul_bdd (hηm.comp (measurable_inv.mul_const x)).aestronglyMeasurable (c := M')
    (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hM' _))

theorem dlt_conv {ψ η : G → ℝ} (hψ : IsBump ψ) (hη : IsBdd η) (g : G) :
    dlt g (conv μ ψ η) = conv μ (dlt g ψ) η := by
  funext x
  have h1 := integrable_conv μ hψ hη x
  have h2 := integrable_conv μ (hψ.dlt g) hη x
  have h3 : Integrable (fun y => ψ (g⁻¹ * y) * η (y⁻¹ * x)) μ := by
    refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Gleason.dlt]
    ring
  have h4 : ∫ y, ψ y * η (y⁻¹ * (g⁻¹ * x)) ∂μ = ∫ y, ψ (g⁻¹ * y) * η (y⁻¹ * x) ∂μ := by
    rw [← integral_mul_left_eq_self (fun y => ψ y * η (y⁻¹ * (g⁻¹ * x))) g⁻¹]
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  simp only [Gleason.dlt, conv]
  rw [h4, ← integral_sub h1 h3]
  congr 1
  funext y
  ring

theorem dlt_conv_eq_integral {ψ η : G → ℝ} (hψ : IsBump ψ) (hη : IsBdd η) (g x : G) :
    dlt g (conv μ ψ η) x = ∫ y, ψ y * dlt (y⁻¹ * g * y) η (y⁻¹ * x) ∂μ := by
  have h1 := integrable_conv μ hψ hη x
  have h2 := integrable_conv μ hψ hη (g⁻¹ * x)
  simp only [Gleason.dlt, conv]
  rw [← integral_sub h1 h2]
  congr 1
  funext y
  rw [show (y⁻¹ * g * y)⁻¹ * (y⁻¹ * x) = y⁻¹ * (g⁻¹ * x) by group]
  ring

end Bost.LieQuotient.Gleason
