module

public import Bost.Lafforgue.Poincare.EquivariantKernelLift
public import Bost.Lafforgue.Poincare.EquivariantKernelSchur

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def avgHomSet (T : Set ℝ) (x : V) (ω : TForm V) : TForm V := fun k y =>
  ∫ ut : V × ℝ, C.tauW x ut.1 • C.schG ω k ut.1 ut.2 y ∂(C.vol.prod (volume.restrict T))

theorem sch_sm_avgHomSet {α : Type} [MeasurableSpace α] (T : Set ℝ) (ω : α → TForm V)
    (hω : ∀ k, StronglyMeasurable fun p : α × V => ω p.1 k p.2) (k : ℕ) :
    StronglyMeasurable fun q : α × V × V => C.avgHomSet T q.2.1 (ω q.1) k q.2.2 := by
  have hm1 : Measurable fun r : (α × V × V) × (V × ℝ) => (r.1.1,r.2.1,r.2.2,r.1.2.2) := by fun_prop
  have hm2 : Measurable fun r : (α × V × V) × (V × ℝ) => (r.1.2.1,r.2.1) := by fun_prop
  exact ((C.sch_continuous_tauW.stronglyMeasurable.comp_measurable hm2).smul
    ((C.sch_sm_schG ω hω k).comp_measurable hm1)).integral_prod_right'

theorem avgHomSet_frame_bound {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1)
    (x : V) (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (k : ℕ) (y : V) :
    ‖(C.avgHomSet T x ω k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ ≤ C.schPSet T x (C.schNrm ω) y := by
  let Φ := ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k) (F := ℂ)
    ((C.frame y).symm : V →L[ℝ] V)
  let F := fun ut : V × ℝ => C.tauW x ut.1 • C.schG ω k ut.1 ut.2 y
  have hm := (Φ.continuous.comp_stronglyMeasurable (C.sch_sm_avgHom_prod hω x y k)).enorm
  calc _ ≤ ∫⁻ ut : V × ℝ, ‖Φ (F ut)‖ₑ ∂(C.vol.prod (volume.restrict T)) := sch_enorm_clm_integral_le _ Φ _
    _ = ∫⁻ u, ∫⁻ t in T, ‖Φ (F (u,t))‖ₑ ∂volume ∂C.vol := lintegral_prod _ hm.aemeasurable
    _ ≤ _ := by
      unfold schPSet
      refine lintegral_mono fun u => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hT fun t ht => ?_
      change ‖Φ (C.tauW x u • C.schG ω k u t y)‖ₑ ≤ _
      rw [map_smul,enorm_smul,Real.enorm_eq_ofReal (C.tauW_nonneg x u)]
      exact mul_le_mul_right (C.sch_enorm_schG_frame ω k u (Ioc_subset_Icc_self (hTs ht)) y) _

theorem avgHomSet_nrm_bound {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioc (0:ℝ) 1)
    (x : V) (ω : TForm V) (hω : ∀ k, StronglyMeasurable (ω k)) (y : V) :
    C.schNrm (C.avgHomSet T x ω) y ≤ (Module.finrank ℝ V + 1 : ℝ≥0∞) * C.schPSet T x (C.schNrm ω) y := by
  change (∑ k ∈ Finset.range (Module.finrank ℝ V+1), ‖((C.avgHomSet T x ω) k y).compContinuousLinearMap ((C.frame y).symm : V →L[ℝ] V)‖ₑ) ≤ _
  calc _ ≤ ∑ _k ∈ Finset.range (Module.finrank ℝ V+1), C.schPSet T x (C.schNrm ω) y :=
      Finset.sum_le_sum (fun k _ => C.avgHomSet_frame_bound hT hTs x ω hω k y)
    _ = (Module.finrank ℝ V + 1 : ℝ≥0∞) * C.schPSet T x (C.schNrm ω) y := by simp

theorem avgHomSet_integrable {T : Set ℝ} (hTs : T ⊆ Ioc (0:ℝ) 1) {ω : TForm V}
    (hω : ∀ k, StronglyMeasurable (ω k)) (x y : V) (k : ℕ) (h : C.schP x (C.schNrm ω) y < ∞) :
    Integrable (fun ut : V × ℝ => C.tauW x ut.1 • C.schG ω k ut.1 ut.2 y) (C.vol.prod (volume.restrict T)) :=
  (C.sch_integrable_avgHom_prod hω x y k h).mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hTs le_rfl))

theorem avgHom_split {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {ω : TForm V}
    (hω : ∀ k, StronglyMeasurable (ω k)) (x y : V) (k : ℕ) (h : C.schP x (C.schNrm ω) y < ∞) :
    C.avgHom x ω k y = C.avgHomSet (Ioc 0 b) x ω k y + C.avgHomSet (Ioc b 1) x ω k y := by
  rw [C.sch_avgHom_eq_prod hω x y k h]
  have h1 : Ioc (0:ℝ) b ⊆ Ioc 0 1 := fun t ht => ⟨ht.1,ht.2.trans hb'⟩
  have h2 : Ioc b 1 ⊆ Ioc 0 1 := fun t ht => ⟨hb.trans_lt ht.1,ht.2⟩
  have hu : Ioc (0:ℝ) b ∪ Ioc b 1 = Ioc 0 1 := Ioc_union_Ioc_eq_Ioc hb hb'
  have hd : Disjoint (Ioc (0:ℝ) b) (Ioc b 1) := Set.disjoint_left.2 fun t ht ht' => ht'.1.not_ge ht.2
  rw [← hu,Measure.restrict_union hd measurableSet_Ioc,Measure.prod_add,integral_add_measure
    (C.avgHomSet_integrable h1 hω x y k h) (C.avgHomSet_integrable h2 hω x y k h)]
  rfl

theorem avgHomSet_eq_iterated {T : Set ℝ} (hTs : T ⊆ Ioc (0:ℝ) 1) {ω : TForm V}
    (hω : ∀ k, StronglyMeasurable (ω k)) (x y : V) (k : ℕ) (h : C.schP x (C.schNrm ω) y < ∞) :
    C.avgHomSet T x ω k y = ∫ t in T, ∫ u, C.tauW x u • C.schG ω k u t y ∂C.vol ∂volume :=
  integral_prod_symm _ (C.avgHomSet_integrable hTs hω x y k h)

theorem schPSet_measurable_param {α : Type} [MeasurableSpace α] (T : Set ℝ) {H : α × V → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable fun q : α × V × V => C.schPSet T q.2.1 (fun z => H (q.1, z)) q.2.2 := by
  unfold schPSet
  have hτ : Measurable fun r : (α × V × V) × V => ENNReal.ofReal (C.tauW r.1.2.1 r.2) :=
    C.sch_measurable_tauW_comp (by fun_prop) (by fun_prop)
  set f : (α × V × V) × V → ℝ → ℝ≥0∞ := fun r t =>
    ENNReal.ofReal (C.dist r.2 r.1.2.2) * H (r.1.1, C.geod r.2 t r.1.2.2) with hf
  have hin : Measurable (Function.uncurry f) := by
    refine (C.sch_measurable_dist_comp (by fun_prop) (by fun_prop)).mul ?_
    exact hH.comp ((by fun_prop : Measurable fun r : ((α × V × V) × V) × ℝ => r.1.1.1).prodMk
      (C.sch_measurable_geod_comp (by fun_prop) (by fun_prop) (by fun_prop)))
  have h1 : Measurable fun r : (α × V × V) × V => ∫⁻ t in T, f r t := hin.lintegral_prod_right
  exact (hτ.mul h1).lintegral_prod_right

end Chart

end Bost.Lafforgue
