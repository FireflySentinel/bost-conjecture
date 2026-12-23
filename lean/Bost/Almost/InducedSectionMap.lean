module

public import Bost.Almost.InducedEvaluation
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
    {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {β : IsometricAction ℂ K B} {γ : IsometricAction ℂ K C}
    (E : EquivariantHilbertModule β) (F : EquivariantHilbertModule γ)
    (T : E.hilbert.V →L[ℂ] F.hilbert.V) (hT : ∀ k x, T (E.act k x) = F.act k (T x))

set_option backward.isDefEq.respectTransparency false

def inducedSectionMapFun (x : InducedSections K E) : InducedSections K F := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => T (x.val g)) (T.continuous.comp x.val.continuous)
    (‖T‖*‖x‖) fun g => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (inducedSection_norm_apply_le K E x g) (norm_nonneg T))
  refine ⟨f,⟨fun g k => ?_,((inducedSection_vanishes K E x).const_mul ‖T‖ (norm_nonneg _) (fun _ => norm_nonneg _)).mono (fun g => T.le_opNorm _)⟩⟩
  change T (x.val (g*k)) = F.act k⁻¹ (T (x.val g))
  rw [inducedSection_apply_mul K E,hT]

def inducedSectionMap : InducedSections K E →L[ℂ] InducedSections K F :=
  LinearMap.mkContinuous
    { toFun := inducedSectionMapFun K E F T hT
      map_add' x y := Subtype.ext (BoundedContinuousFunction.ext fun g => map_add T (x.val g) (y.val g))
      map_smul' a x := Subtype.ext (BoundedContinuousFunction.ext fun g => map_smul T a (x.val g)) }
    ‖T‖ (fun x => (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mpr
      (fun g => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (inducedSection_norm_apply_le K E x g) (norm_nonneg T))))

omit [IsTopologicalGroup G] in
@[simp] theorem inducedSectionMap_apply (x : InducedSections K E) (g : G) :
    (inducedSectionMap K E F T hT x).val g = T (x.val g) := rfl

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace K] [BorelSpace K] [E.StronglyContinuous]
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G))

include μ hK in
theorem inducedSectionMap_dense (hd : DenseRange T) : DenseRange (inducedSectionMap K E F T hT) := by
  classical
  let : IsClosed (K : Set G) := hK
  intro y
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨D,hD,hsmall⟩ := inducedSection_vanishes K F y (ε/2) (half_pos hε)
  let U := inducedSectionMap K E F T hT
  have hnear (z : G ⧸ K) : ∃ x : InducedSections K E, ∃ V : Set (G ⧸ K), IsOpen V ∧ z ∈ V ∧
      ∀ g : G, QuotientGroup.mk g ∈ V → ‖y.val g-(U x).val g‖ < ε/2 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (hd (y.val g)) (ε/2) (half_pos hε)
    obtain ⟨x,hx⟩ := inducedSectionEval_surjective_at K E μ hK g v
    let V : Set G := {g | ‖y.val g-(U x).val g‖ < ε/2}
    have hV : IsOpen V := isOpen_lt (y.val.continuous.sub (U x).val.continuous).norm continuous_const
    have hg : g ∈ V := by
      change ‖y.val g-T (x.val g)‖ < ε/2
      change x.val g = v at hx
      rw [hx,← dist_eq_norm]
      exact hv
    refine ⟨x,QuotientGroup.mk '' V,QuotientGroup.isOpenMap_coe (N := K) V hV,⟨g,hg,rfl⟩,?_⟩
    rintro b ⟨a,ha,hab⟩
    obtain ⟨k,rfl⟩ : ∃ k : K, b = a*k := ⟨⟨a⁻¹*b,QuotientGroup.eq.1 hab⟩,by simp⟩
    rw [inducedSection_apply_mul K F,inducedSection_apply_mul K F,← map_sub,LinearIsometryEquiv.norm_map]
    exact ha
  choose x V hV hz hclose using hnear
  obtain ⟨s,hs⟩ := hD.elim_finite_subcover V hV (fun z _ => mem_iUnion.2 ⟨z,hz z⟩)
  let W : Option s → Set (G ⧸ K) := fun i => i.elim Dᶜ (fun z => V z.val)
  let u : Option s → InducedSections K E := fun i => i.elim 0 (fun z => x z.val)
  have hW (i : Option s) : IsOpen (W i) := by cases i with | none => exact hD.isClosed.isOpen_compl | some i => exact hV i.val
  have hcov : (univ : Set (G ⧸ K)) ⊆ ⋃ i, W i := by
    intro z _
    by_cases hzD : z ∈ D
    · obtain ⟨w,hw,hwz⟩ := mem_iUnion₂.1 (hs hzD)
      exact mem_iUnion.2 ⟨some ⟨w,hw⟩,hwz⟩
    · exact mem_iUnion.2 ⟨none,hzD⟩
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ W hW (locallyFinite_of_finite W) hcov
  let w (i : Option s) := inducedScalarCutoff K E (φ i) (fun z => ⟨φ.nonneg i z,φ.le_one i z⟩) (u i)
  let X := ∑ i, w i
  refine ⟨U X,⟨X,rfl⟩,?_⟩
  rw [dist_eq_norm]
  refine ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr (fun g => ?_)).trans_lt (half_lt_self hε)
  have he (i : Option s) (g : G) (hg : QuotientGroup.mk g ∈ W i) : ‖y.val g-(U (u i)).val g‖ < ε/2 := by
    cases i with
    | none =>
      change ‖y.val g-(U 0).val g‖ < ε/2
      rw [map_zero]
      change ‖y.val g-0‖ < ε/2
      rw [sub_zero]
      exact hsmall g hg
    | some i => exact hclose i.val g hg
  have h1 : ∑ i : Option s, (φ i (QuotientGroup.mk g):ℂ) = 1 := by
    rw [← Complex.ofReal_sum,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ _),Complex.ofReal_one]
  have hUval : (U X).val g = ∑ i : Option s, (φ i (QuotientGroup.mk g):ℂ) • (U (u i)).val g := by
    change inducedSectionEval K F g (U X) = _
    calc
      _ = ∑ i : Option s, inducedSectionEval K F g (U (w i)) := by change inducedSectionEval K F g (U (∑ i, w i)) = _; rw [_root_.map_sum,_root_.map_sum]
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [inducedSectionEval_apply,inducedSectionMap_apply,inducedScalarCutoff_apply,map_smul,inducedSectionMap_apply]
  change ‖y.val g-(U X).val g‖ ≤ ε/2
  rw [hUval]
  have hh : y.val g-∑ i : Option s, (φ i (QuotientGroup.mk g):ℂ) • (U (u i)).val g =
      ∑ i : Option s, (φ i (QuotientGroup.mk g):ℂ) • (y.val g-(U (u i)).val g) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
  rw [hh]
  calc
    _ ≤ ∑ i : Option s, ‖(φ i (QuotientGroup.mk g):ℂ) • (y.val g-(U (u i)).val g)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Option s, φ i (QuotientGroup.mk g)*(ε/2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg i _)]
      by_cases h0 : φ i (QuotientGroup.mk g) = 0
      · rw [h0,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (he i g (hφ i (subset_tsupport (φ i) (Function.mem_support.2 h0)))).le (φ.nonneg i _)
    _ = ε/2 := by rw [← Finset.sum_mul,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ _),one_mul]

end Bost.Lafforgue.Dirac
