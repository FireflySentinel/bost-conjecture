module

public import Bost.Criterion.Gamma.Support
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty MultiplierAlgebra Pointwise

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {D : Obj.{u} ℂ G} {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

namespace CentralAction

variable (β : CentralAction D Y) [ContinuousSMul G Y]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [TopologicalSpace Y]
  [ContinuousSMul G Y] in
theorem mem_saturation {s : Set Y} {y : Y} (hy : y ∈ s) : y ∈ (univ : Set G) • s :=
  ⟨1, mem_univ _, y, hy, one_smul _ _⟩

def saturation (s : Set Y) : SubMulAction G Y where
  carrier := (univ : Set G) • s
  smul_mem' g y := by
    rintro ⟨h, _, z, hz, rfl⟩
    exact ⟨g * h, mem_univ _, z, hz, mul_smul _ _ _⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem saturation_open {s : Set Y} (hs : IsOpen s) : IsOpen (saturation (G := G) s : Set Y) := by
  change IsOpen ((univ : Set G) • s)
  rw [← iUnion_smul_set]
  exact isOpen_biUnion fun g _ => hs.smul g

def compactSupportOpen (C : Compacts Y) : SubMulAction G Y := saturation (interior (C : Set Y))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [ContinuousSMul G Y] in
theorem compactSupportOpen_mono {C C' : Compacts Y} (h : C ≤ C') :
    compactSupportOpen (G := G) C ≤ compactSupportOpen C' :=
  fun _ hy => smul_subset_smul_left (interior_mono h) hy

variable [T2Space Y] [LocallyCompactSpace Y]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem dense_iUnion_supportIncl :
    Dense (⋃ C : Compacts Y, range (β.supportIncl (compactSupportOpen (G := G) C)).toHom) := by
  have hr (U : SubMulAction G Y) : range (β.supportIncl U).toHom =
      ((β.localSupport U).topologicalClosure : Set D.alg.carrier) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  simp only [hr]
  have hm {C C' : Compacts Y} (h : C ≤ C') :
      (β.supportStage (compactSupportOpen (G := G) C)).algebra ≤
        (β.supportStage (compactSupportOpen C')).algebra :=
    β.supportStage_mono (compactSupportOpen_mono h)
  let T : Submodule ℂ D.alg.carrier :=
    { carrier := ⋃ C : Compacts Y, ((β.supportStage (compactSupportOpen (G := G) C)).algebra : Set D.alg.carrier)
      zero_mem' := mem_iUnion.mpr ⟨⊥, zero_mem _⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨C, hC⟩ := mem_iUnion.mp hx
        obtain ⟨C', hC'⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨C ⊔ C', add_mem (hm le_sup_left hC) (hm le_sup_right hC')⟩
      smul_mem' := by
        intro c x hx
        obtain ⟨C, hC⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨C, SMulMemClass.smul_mem c hC⟩ }
  have hg : {x | ∃ f d, (β.hom f).fst d = x} ⊆ (T.topologicalClosure : Set D.alg.carrier) := by
    rintro _ ⟨f, d, rfl⟩
    have hc : Continuous fun f : C₀(Y,ℂ) => (β.hom f).fst d :=
      AddMonoidHomClass.continuous_of_bound
        (AddMonoidHom.mk' (fun f => (β.hom f).fst d) fun a b => by rw [map_add]; rfl) ‖d‖ fun f => by
          change ‖(β.hom f).fst d‖ ≤ ‖d‖ * ‖f‖
          refine ((β.hom f).fst.le_opNorm d).trans ?_
          rw [DoubleCentralizer.norm_fst, mul_comm]
          exact mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le β.hom f) (norm_nonneg _)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := f)) ε hε
    have hK : IsCompact {y | δ / 2 ≤ ‖f y‖} := by
      have h := (zero_at_infty f).norm
      rw [norm_zero] at h
      obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp (h.eventually_lt_const (half_pos hδ))
      refine hK.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) fun y hy => ?_
      by_contra hn
      exact absurd (hsub hn) (not_lt.mpr hy)
    obtain ⟨g, hg1, _, hgc, hg01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
      (disjoint_empty _)
    obtain ⟨C, hC, hsub⟩ := exists_compact_superset hgc.isCompact
    let gf : C₀(Y,ℂ) := ⟨⟨fun y => (g y : ℂ) * f y,
      (Complex.continuous_ofReal.comp g.continuous).mul f.continuous⟩,
      HasCompactSupport.is_zero_at_infty
        ((hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right)⟩
    have hgf : ∀ y ∉ compactSupportOpen (G := G) (⟨C, hC⟩ : Compacts Y), gf y = 0 := by
      intro y hy
      have h0 : g y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (mem_saturation (hsub h))
      change (g y : ℂ) * f y = 0
      rw [h0, Complex.ofReal_zero, zero_mul]
    refine ⟨(β.hom gf).fst d, mem_iUnion.mpr ⟨⟨C, hC⟩,
      subset_closure (Submodule.subset_span ⟨gf, hgf, d, rfl⟩)⟩, ?_⟩
    rw [dist_comm]
    apply hfδ
    refine lt_of_le_of_lt ?_ (half_lt_self hδ)
    rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr
    intro y
    change ‖(g y : ℂ) * f y - f y‖ ≤ δ / 2
    by_cases hy : δ / 2 ≤ ‖f y‖
    · have h1 : g y = 1 := hg1 hy
      rw [h1, Complex.ofReal_one, one_mul, sub_self, norm_zero]
      exact (half_pos hδ).le
    · have he : (g y : ℂ) * f y - f y = ((g y - 1 : ℝ) : ℂ) * f y := by
        push_cast
        ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha : |g y - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hg01 y).1, (hg01 y).2]
      exact (mul_le_mul ha (lt_of_not_ge hy).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hs : (Submodule.span ℂ {x | ∃ f d, (β.hom f).fst d = x} : Set D.alg.carrier) ⊆
      (T.topologicalClosure : Set D.alg.carrier) := Submodule.span_le.mpr hg
  have hd : (T : Set D.alg.carrier) ⊆
      ⋃ C : Compacts Y, ((β.localSupport (compactSupportOpen (G := G) C)).topologicalClosure :
        Set D.alg.carrier) := subset_rfl
  intro x
  exact closure_mono hd (closure_minimal hs isClosed_closure (β.nondegenerate x))

end CentralAction

end Bost.Criterion.Gamma
