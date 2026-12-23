module

public import Bost.Almost.InducedHilbert
public import Bost.Almost.InducedEvaluation
public import Bost.Analytic.HilbertModuleSeparable

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open Set Filter Topology
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
    {B : Type*} [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B} [β.PreservesStar]
    (E : EquivariantHilbertModule β)

abbrev inducedEquivariantModule : EquivariantHilbertModule (inducedAction K β) where
  hilbert := inducedHilbertModule K E
  act := inducedSectionAction K E
  act_one x := by
    apply Subtype.ext
    ext g
    change x.val ((1:G)⁻¹*g) = x.val g
    rw [inv_one,one_mul]
  act_mul g h x := by
    apply Subtype.ext
    ext k
    change x.val ((g*h)⁻¹*k) = x.val (h⁻¹*(g⁻¹*k))
    rw [mul_inv_rev,mul_assoc]
  act_right g x b := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
  act_inner g x y := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

@[simp] theorem inducedEquivariantModule_act_apply (g : G) (x : InducedSections K E) (y : G) :
    ((inducedEquivariantModule K E).act g x).val y = x.val (g⁻¹*y) := rfl

instance [LocallyCompactSpace G] : (inducedEquivariantModule K E).StronglyContinuous where
  continuous_orbit := inducedSectionAction_continuous K E

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [hK : IsClosed (K : Set G)]

instance inducedSections_separable [TopologicalSpace.SeparableSpace E.hilbert.V] : TopologicalSpace.SeparableSpace (InducedSections K E) := by
  classical
  let C := CompactExhaustion.choice G
  have hdense : ∀ n, ∃ D : Set (InducedSections K E), D.Countable ∧ ∀ f : InducedSections K E, ∀ ε > 0,
      ∃ d ∈ D, ∀ y ∈ C n, ‖f.val y-d.val y‖ < ε := by
    intro n
    have : CompactSpace (C n) := isCompact_iff_compactSpace.mp (C.isCompact n)
    let r : InducedSections K E → C(C n,E.hilbert.V) := fun f => (f.val : C(G,E.hilbert.V)).restrict (C n)
    obtain ⟨s,hs,hsd⟩ := TopologicalSpace.exists_countable_dense (Set.range r)
    refine ⟨(fun x : Set.range r => x.2.choose) '' s,hs.image _,fun f ε hε => ?_⟩
    obtain ⟨x,hx,hxf⟩ := Metric.mem_closure_iff.1 (hsd.closure_eq ▸ mem_univ (⟨r f,f,rfl⟩ : Set.range r)) ε hε
    refine ⟨x.2.choose,⟨x,hx,rfl⟩,fun y hy => ?_⟩
    have hrx : r x.2.choose = x := x.2.choose_spec
    calc ‖f.val y-x.2.choose.val y‖ = dist (r f ⟨y,hy⟩) (r x.2.choose ⟨y,hy⟩) := by rw [dist_eq_norm]; rfl
      _ ≤ dist (r f) (r x.2.choose) := ContinuousMap.dist_apply_le_dist _
      _ = dist (⟨r f,f,rfl⟩ : Set.range r) x := by rw [hrx]; rfl
      _ < ε := hxf
  choose D hDc hD using hdense
  have hcut : ∀ n, ∃ φ : C(G ⧸ K,ℝ), EqOn φ 1 (QuotientGroup.mk '' C n) ∧
      EqOn φ 0 (QuotientGroup.mk '' interior (C (n+1)))ᶜ ∧ ∀ x, φ x ∈ Icc (0:ℝ) 1 := by
    intro n
    obtain ⟨φ,h1,h0,-,hI⟩ := exists_continuous_one_zero_of_isCompact (X := G ⧸ K)
      ((C.isCompact n).image QuotientGroup.continuous_mk)
      (QuotientGroup.isOpenMap_coe (N := K) _ isOpen_interior).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (image_mono (C.subset_interior_succ n)))
    exact ⟨φ,h1,h0,hI⟩
  choose φ hφ1 hφ0 hφI using hcut
  refine ⟨⋃ n, (inducedScalarCutoff K E (φ n) (hφI n)) '' D (n+1),countable_iUnion fun n => (hDc (n+1)).image _,?_⟩
  refine fun f => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨Kq,hKq,hKqε⟩ := inducedSection_vanishes K E f (ε/2) (half_pos hε)
  obtain ⟨K',hK',hKK'⟩ := exists_isCompact_image_superset K hKq
  obtain ⟨n,hn⟩ := C.exists_superset_of_isCompact hK'
  obtain ⟨d,hd,hdf⟩ := hD (n+1) f (ε/2) (half_pos hε)
  refine ⟨_,mem_iUnion.2 ⟨n,d,hd,rfl⟩,?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm]
  change ‖f.val-(inducedScalarCutoff K E (φ n) (hφI n) d).val‖ ≤ ε/2
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun g => ?_
  change ‖f.val g-((φ n (QuotientGroup.mk g):ℝ):ℂ) • d.val g‖ ≤ ε/2
  set t := φ n (QuotientGroup.mk g) with ht
  have ht0 : 0 ≤ t := (hφI n _).1
  have ht1 : t ≤ 1 := (hφI n _).2
  have hA : (1-t)*‖f.val g‖ ≤ (1-t)*(ε/2) := by
    by_cases hg : (g:G ⧸ K) ∈ Kq
    · obtain ⟨y,hy,hyg⟩ := hKK' hg
      have h1 : t = 1 := by rw [ht,← hyg]; exact hφ1 n ⟨y,hn hy,rfl⟩
      rw [h1,sub_self,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (hKqε g hg).le (by linarith)
  have hB : t*‖f.val g-d.val g‖ ≤ t*(ε/2) := by
    by_cases hg : (g:G ⧸ K) ∈ (QuotientGroup.mk '' interior (C (n+1)))
    · obtain ⟨y,hy,hyg⟩ := hg
      obtain ⟨k,rfl⟩ : ∃ k : K, g = y*k := ⟨⟨y⁻¹*g,QuotientGroup.eq.1 hyg⟩,by simp⟩
      rw [inducedSection_apply_mul K E,inducedSection_apply_mul K E,← map_sub,LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (hdf y (interior_subset hy)).le ht0
    · have h0 : t = 0 := hφ0 n hg
      rw [h0,zero_mul,zero_mul]
  have e : f.val g-(t:ℂ) • d.val g = ((1-t:ℝ):ℂ) • f.val g+(t:ℂ) • (f.val g-d.val g) := by push_cast; module
  rw [e]
  calc
    ‖((1-t:ℝ):ℂ) • f.val g+(t:ℂ) • (f.val g-d.val g)‖ ≤ (1-t)*‖f.val g‖+t*‖f.val g-d.val g‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith),abs_of_nonneg ht0]
    _ ≤ ε/2 := by nlinarith

theorem inducedHilbert_countablyGenerated [TopologicalSpace.SeparableSpace B] (h : E.hilbert.CountablyGenerated) :
    (inducedHilbertModule K E).CountablyGenerated := by
  let : PartialOrder (Induced K β) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Induced K β) := CStarAlgebra.spectralOrderedRing _
  let : TopologicalSpace.SeparableSpace E.hilbert.V := E.hilbert.separableSpace_of_countablyGenerated h
  let : TopologicalSpace.SeparableSpace (inducedHilbertModule K E).V := inducedSections_separable K E
  exact (inducedHilbertModule K E).countablyGenerated_of_separableSpace

end Bost.Lafforgue.Dirac
