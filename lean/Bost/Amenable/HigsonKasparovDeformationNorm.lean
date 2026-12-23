module

public import Bost.Amenable.HigsonKasparovDeformationSection
public import Bost.Amenable.HigsonKasparovCenterDensity
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open Filter Topology Set Metric ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem span_norm_tendsto {x : Section E} (hx : x ∈ elementarySpan) :
    Tendsto (fun a : Time => ‖x.2 a‖) zeroFilter (𝓝 ‖x.1‖) := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let f (i : c.support) : C₀(E,ℂ) := c i • i.val.1
  let g (i : c.support) : C₀(E,ℂ) := i.val.2
  have he : x = ∑ i : c.support, elementarySection (f i) (g i) := by
    rw [← hc,Finsupp.sum,← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    exact elementarySection_smul _ _ _
  have hfirst : x.1 = c0FiniteSymbol f g := by
    rw [he,Prod.fst_sum]
    rfl
  have hsecond (a : Time) : x.2 a = quantizeFinite f g a := by
    rw [he,Prod.snd_sum,BoundedContinuousFunction.sum_apply]
    rfl
  simp_rw [hfirst,hsecond]
  exact (quantizeFinite_tendsto_norm f g).comp time_tendsto_zero_punctured

theorem core_norm_tendsto {x : Section E} (hx : x ∈ coreAlgebra) :
    Tendsto (fun a : Time => ‖x.2 a‖) zeroFilter (𝓝 ‖x.1‖) := by
  change x ∈ coreModule at hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  change v.1=0 ∧ Tendsto (fun a : Time => v.2 a) zeroFilter (𝓝 0) at hv
  have hs : (u+v).1=u.1 := by change u.1+v.1=u.1; rw [hv.1,add_zero]
  rw [hs]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (span_norm_tendsto hu) (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hv.2 (ε/2) (half_pos hε)] with a ha hb
  rw [dist_zero_right] at hb
  change dist ‖u.2 a+v.2 a‖ ‖u.1‖ < ε
  have hd : dist ‖u.2 a+v.2 a‖ ‖u.2 a‖ ≤ ‖v.2 a‖ := by
    rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [add_sub_cancel_left])
  exact (dist_triangle _ ‖u.2 a‖ _).trans_lt (by linarith)

theorem norm_first_sub_le (x y : Section E) : dist ‖x.1‖ ‖y.1‖ ≤ dist x y := by
  rw [Prod.dist_eq]
  calc
    _ ≤ ‖x.1-y.1‖ := dist_norm_norm_le _ _
    _ = dist x.1 y.1 := (dist_eq_norm _ _).symm
    _ ≤ _ := le_max_left _ _

theorem norm_second_sub_le (x y : Section E) (a : Time) :
    dist ‖x.2 a‖ ‖y.2 a‖ ≤ dist x y := by
  rw [Prod.dist_eq]
  calc
    _ ≤ ‖x.2 a-y.2 a‖ := dist_norm_norm_le _ _
    _ = dist (x.2 a) (y.2 a) := (dist_eq_norm _ _).symm
    _ ≤ dist x.2 y.2 := BoundedContinuousFunction.dist_coe_le_dist a
    _ ≤ _ := le_max_right _ _

theorem deformation_norm_tendsto {x : Section E} (hx : x ∈ deformationAlgebra) :
    Tendsto (fun a : Time => ‖x.2 a‖) zeroFilter (𝓝 ‖x.1‖) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  have ht := core_norm_tendsto (show y ∈ coreAlgebra from hy.1)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with a ha
  calc
    _ ≤ dist ‖x.2 a‖ ‖y.2 a‖ + dist ‖y.2 a‖ ‖x.1‖ := dist_triangle _ _ _
    _ ≤ dist ‖x.2 a‖ ‖y.2 a‖ +
        (dist ‖y.2 a‖ ‖y.1‖ + dist ‖y.1‖ ‖x.1‖) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by
      have h₁ := norm_second_sub_le x y a
      have h₂ := norm_first_sub_le y x
      rw [dist_comm y x] at h₂
      linarith

theorem vanishing_in_deformation (x : Section E) (hx : x ∈ vanishingSections)
    (hcompact : ∀ a : Time, IsCompactOperator (x.2 a)) : x ∈ deformationAlgebra :=
  subset_closure ⟨vanishing_le_core hx,hcompact⟩

theorem zero_fiber_iff {x : Section E} (hzero : x.1=0) :
    x ∈ deformationAlgebra ↔
      (∀ a : Time, IsCompactOperator (x.2 a)) ∧
      Tendsto (fun a : Time => x.2 a) zeroFilter (𝓝 0) := by
  constructor
  · intro hx
    refine ⟨deformation_compact hx,?_⟩
    have ht := deformation_norm_tendsto hx
    rw [hzero,norm_zero] at ht
    exact squeeze_zero_norm (fun _ => le_rfl) ht
  · rintro ⟨hc,ht⟩
    exact vanishing_in_deformation x ⟨hzero,ht⟩ hc

abbrev DeformationAlgebra (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  (deformationAlgebra : NonUnitalStarSubalgebra ℂ (Section E))

local instance ambientSectionRing : NonUnitalRing (Section E) :=
  inferInstanceAs (NonUnitalRing (C₀(E × E,ℂ) × (Time →ᵇ Operators E)))

local instance ambientSectionCStar : NonUnitalCStarAlgebra (Section E) :=
  inferInstanceAs (NonUnitalCStarAlgebra (C₀(E × E,ℂ) × (Time →ᵇ Operators E)))

instance deformationCStar : NonUnitalCStarAlgebra (DeformationAlgebra E) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (deformationAlgebra (E:=E))
    (h_closed := NonUnitalStarSubalgebra.isClosed_topologicalClosure (deformationCore (E:=E)))

def evaluationZero : DeformationAlgebra E →⋆ₙₐ[ℂ] C₀(E × E,ℂ) where
  toFun x := x.val.1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def evaluationTime (a : Time) : DeformationAlgebra E →⋆ₙₐ[ℂ] Operators E where
  toFun x := x.val.2 a
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem norm_evaluation_tendsto (x : DeformationAlgebra E) :
    Tendsto (fun a : Time => ‖evaluationTime a x‖) zeroFilter (𝓝 ‖evaluationZero x‖) := by
  change Tendsto (fun a : Time => ‖x.val.2 a‖) zeroFilter (𝓝 ‖x.val.1‖)
  exact deformation_norm_tendsto x.property

end Bost.Amenable.HigsonKasparov.Deformation
