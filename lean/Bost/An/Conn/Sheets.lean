module

public import Bost.An.Pf
public import Bost.An.Conn.Decay

@[expose] public section

open MeasureTheory
noncomputable section
namespace Bost.An.Cn.Sheet

section
variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype T]
  {μ : Measure X} {e : T → X → Y}

theorem integral (he : ∀ o, MeasurableEmbedding (e o)) {g : Y → ℝ}
    (hg : Integrable g (Measure.sum (fun o => μ.map (e o)))) :
    ∫ z, g z ∂Measure.sum (fun o => μ.map (e o)) = ∫ x, ∑ o, g (e o x) ∂μ := by
  rw [Measure.sum_fintype] at hg ⊢
  have hh := integrable_finsetSum_measure.mp hg
  rw [integral_finsetSum_measure hh,integral_finsetSum _ (fun o ho => show Integrable (fun x => g (e o x)) μ from
    (he o).integrable_map_iff.mp (hh o ho))]
  exact Finset.sum_congr rfl fun o _ => (he o).integral_map g

theorem norm (he : ∀ o, MeasurableEmbedding (e o)) {g : Y → ℝ}
    (hg : ∀ o, Measurable fun x => g (e o x)) {B : X → ℝ} (hB : Integrable B μ)
    (hb : ∀ x, ∑ o, g (e o x)^2 ≤ B x) :
    MemLp g 2 (Measure.sum (fun o => μ.map (e o))) ∧
    ∫ z, g z ^ 2 ∂Measure.sum (fun o => μ.map (e o)) ≤ ∫ x, B x ∂μ := by
  have hm : AEStronglyMeasurable g (Measure.sum (fun o => μ.map (e o))) :=
    aestronglyMeasurable_sum_measure_iff.mpr fun o =>
      (he o).aestronglyMeasurable_map_iff.mpr (hg o).aestronglyMeasurable
  have hi (o : T) : Integrable (fun x => g (e o x)^2) μ := by
    apply hB.mono' ((hg o).pow_const 2).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun t => g (e t x)^2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ o)).trans (hb x)
  have hs : Integrable (fun z => g z^2) (Measure.sum (fun o => μ.map (e o))) := by
    rw [Measure.sum_fintype]
    exact integrable_finsetSum_measure.mpr fun o _ => (he o).integrable_map_iff.mpr (hi o)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hs,?_⟩
  rw [integral he hs]
  exact integral_mono (integrable_finsetSum _ fun o _ => hi o) hB hb

end

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]

def vol (T : Type*) [MeasurableSpace T] [Fintype T] : Measure (T × ℝ) :=
  Measure.sum fun o : T => (volume : Measure ℝ).map (Prod.mk o)

instance : SFinite (vol T) := by unfold vol; infer_instance

def emb (o : T × T) : ℝ × ℝ → (T × ℝ) × (T × ℝ) := Prod.map (Prod.mk o.1) (Prod.mk o.2)

omit [Fintype T] in
theorem em (o : T × T) : MeasurableEmbedding (emb o) :=
  (measurableEmbedding_prodMk_left o.1).prodMap (measurableEmbedding_prodMk_left o.2)

theorem vol_prod : (vol T).prod (vol T) =
    Measure.sum fun o : T × T => (volume : Measure (ℝ × ℝ)).map (emb o) := by
  unfold vol
  rw [Measure.prod_sum]
  congr 1
  ext1 o
  exact Measure.map_prod_map _ _ (measurableEmbedding_prodMk_left o.1).measurable
    (measurableEmbedding_prodMk_left o.2).measurable

end Bost.An.Cn.Sheet
