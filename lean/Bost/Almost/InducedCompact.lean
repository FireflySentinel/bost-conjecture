module

public import Bost.Almost.InducedOperators
public import Bost.Analytic.HilbertModuleCompactSeparable
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open Set Filter Topology ContinuousLinearMap MeasureTheory MeasureTheory.Measure
open Bost.Analytic

namespace Bost.Lafforgue.Dirac

set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) {B : Type*} [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ K B}
    [β.PreservesStar] (E : EquivariantHilbertModule β)

def InducedOperatorCovariance (T : G → E.hilbert.V →L[ℂ] E.hilbert.V) : Prop :=
  ∀ (g : G) (k : K) x, T (g*k) (E.act k⁻¹ x) = E.act k⁻¹ (T g x)

omit [TopologicalSpace G] [IsTopologicalGroup G] [β.PreservesStar] in
theorem inducedOperator_norm_invariant {T : G → E.hilbert.V →L[ℂ] E.hilbert.V}
    (h : InducedOperatorCovariance K E T) (g : G) (k : K) : ‖T (g*k)‖ = ‖T g‖ := by
  have hle (g : G) (k : K) : ‖T (g*k)‖ ≤ ‖T g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    obtain ⟨y,rfl⟩ := (E.act k⁻¹).surjective x
    rw [h,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact (T g).le_opNorm y
  apply le_antisymm (hle g k)
  have h' := hle (g*k) k⁻¹
  rw [Subgroup.coe_inv,mul_inv_cancel_right] at h'
  exact h'

structure InducedRankApproximation where
  field : C(G,E.hilbert.V →L[ℂ] E.hilbert.V)
  covariance : InducedOperatorCovariance K E field
  global : (inducedHilbertModule K E).compactOperators
  apply_eq (x : InducedSections K E) (g : G) : (global.val x).val g = field g (x.val g)

namespace InducedRankApproximation

variable {K E}

def zero : InducedRankApproximation K E where
  field := 0
  covariance := fun g k x => by simp
  global := 0
  apply_eq := fun x g => rfl

def add (T S : InducedRankApproximation K E) : InducedRankApproximation K E where
  field := T.field+S.field
  covariance := fun g k x => by
    change T.field (g*k) (E.act k⁻¹ x)+S.field (g*k) (E.act k⁻¹ x) = _
    rw [T.covariance,S.covariance]
    change E.act k⁻¹ (T.field g x)+E.act k⁻¹ (S.field g x) = E.act k⁻¹ (T.field g x+S.field g x)
    rw [map_add]
  global := T.global+S.global
  apply_eq := fun x g => by
    change (T.global.val x).val g+(S.global.val x).val g = T.field g (x.val g)+S.field g (x.val g)
    rw [T.apply_eq,S.apply_eq]

def smul (c : ℂ) (T : InducedRankApproximation K E) : InducedRankApproximation K E where
  field := c • T.field
  covariance := fun g k x => by
    change c • T.field (g*k) (E.act k⁻¹ x) = E.act k⁻¹ (c • T.field g x)
    rw [T.covariance,map_smul]
  global := @SMul.smul ℂ _ (Submodule.module (inducedHilbertModule K E).compactOperators).toSMul c T.global
  apply_eq := fun x g => by
    change c • (T.global.val x).val g = c • T.field g (x.val g)
    rw [T.apply_eq]

end InducedRankApproximation

def inducedRankApproximation (x y : InducedSections K E) : InducedRankApproximation K E := by
  let T := inducedRankOneField K E x y
  have h := (E.hilbert.continuous_adjointableRankOne_pair.comp (x.val.continuous.prodMk y.val.continuous))
  refine ⟨⟨T.operator,continuous_subtype_val.comp h⟩,T.covariance,
    ⟨(inducedHilbertModule K E).rankOne x y,(inducedHilbertModule K E).rankOne_mem_compact x y⟩,?_⟩
  intro z g
  rfl

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace K] [BorelSpace K] [E.StronglyContinuous]
    (μ : Measure K) [IsHaarMeasure μ] (hK : IsClosed (K : Set G))

include μ hK in
theorem inducedRankApproximation_lift (g : G) (S : E.hilbert.V →L[ℂ] E.hilbert.V)
    (hS : S ∈ Submodule.span ℂ (range fun p : E.hilbert.V × E.hilbert.V => E.hilbert.rankOne p.1 p.2)) :
    ∃ T : InducedRankApproximation K E, T.field g = S := by
  induction hS using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hz
    obtain ⟨u,hu⟩ := inducedSectionEval_surjective_at K E μ hK g x
    obtain ⟨v,hv⟩ := inducedSectionEval_surjective_at K E μ hK g y
    refine ⟨inducedRankApproximation K E u v,?_⟩
    change E.hilbert.rankOne (u.val g) (v.val g) = E.hilbert.rankOne x y
    exact congrArg₂ E.hilbert.rankOne hu hv
  | zero => exact ⟨InducedRankApproximation.zero,rfl⟩
  | add z w _ _ hz hw =>
    obtain ⟨T,hT⟩ := hz
    obtain ⟨S,hS⟩ := hw
    exact ⟨T.add S,by change T.field g+S.field g = _; rw [hT,hS]⟩
  | smul a z _ hz =>
    obtain ⟨T,hT⟩ := hz
    exact ⟨T.smul a,by change a • T.field g = _; rw [hT]⟩

include μ hK in
theorem inducedRankApproximation_local (T : InducedOperatorField K E)
    (hc : Continuous T.operator) (hT : ∀ g, T.operator g ∈ E.hilbert.compactOperators)
    (g : G) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : InducedRankApproximation K E, ∃ U : Set (G ⧸ K),
      IsOpen U ∧ QuotientGroup.mk g ∈ U ∧ ∀ x, QuotientGroup.mk x ∈ U → ‖T.operator x-S.field x‖ < ε := by
  obtain ⟨R,hR,hclose⟩ := Metric.mem_closure_iff.mp (hT g) ε hε
  obtain ⟨S,hS⟩ := inducedRankApproximation_lift K E μ hK g R hR
  let V : Set G := {x | ‖T.operator x-S.field x‖ < ε}
  have hV : IsOpen V := isOpen_lt (hc.sub S.field.continuous).norm continuous_const
  have hg : g ∈ V := by change ‖T.operator g-S.field g‖ < ε; rw [hS,← dist_eq_norm]; exact hclose
  refine ⟨S,QuotientGroup.mk '' V,QuotientGroup.isOpenMap_coe (N := K) _ hV,⟨g,hg,rfl⟩,?_⟩
  rintro x ⟨y,hy,hxy⟩
  obtain ⟨k,rfl⟩ : ∃ k : K, x = y*k := ⟨⟨y⁻¹*x,QuotientGroup.eq.1 hxy⟩,by simp⟩
  have hcov : InducedOperatorCovariance K E (fun x => T.operator x-S.field x) := by
    intro a j v
    rw [_root_.sub_apply,T.covariance,S.covariance,_root_.sub_apply,map_sub]
  exact (inducedOperator_norm_invariant K E hcov y k).trans_lt hy


def inducedScalarCutoffOperator (φ : C(G ⧸ K,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    InducedOperatorField K E where
  operator g := ((φ (QuotientGroup.mk g):ℝ):ℂ) • 1
  continuous_apply := by
    change Continuous fun z : G × E.hilbert.V => ((φ (QuotientGroup.mk z.1):ℝ):ℂ) • z.2
    exact (Complex.continuous_ofReal.comp (φ.continuous.comp (QuotientGroup.continuous_mk.comp continuous_fst))).smul continuous_snd
  normBound := 1
  normBound_nonneg := zero_le_one
  norm_le g := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((φ (QuotientGroup.mk g):ℝ):ℂ) • x‖ ≤ 1*‖x‖
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hφ _).1]
    exact mul_le_mul_of_nonneg_right (hφ _).2 (norm_nonneg _)
  covariance g k x := by
    change ((φ (QuotientGroup.mk (g*k)):ℝ):ℂ) • E.act k⁻¹ x = E.act k⁻¹ (((φ (QuotientGroup.mk g):ℝ):ℂ) • x)
    rw [QuotientGroup.mk_mul_of_mem g k.property,map_smul]

def inducedScalarCutoffAdjointable (φ : C(G ⧸ K,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    (inducedHilbertModule K E).adjointable :=
  (inducedScalarCutoffOperator K E φ hφ).toAdjointable (inducedScalarCutoffOperator K E φ hφ) (fun g x y => by
    change E.hilbert.inner (((φ (QuotientGroup.mk g):ℝ):ℂ) • x) y = E.hilbert.inner x (((φ (QuotientGroup.mk g):ℝ):ℂ) • y)
    rw [E.hilbert.inner_smul_left,E.hilbert.inner_smul,Complex.star_def,Complex.conj_ofReal])

def InducedRankApproximation.cutoff (T : InducedRankApproximation K E) (φ : C(G ⧸ K,ℝ)) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) :
    InducedRankApproximation K E where
  field := ⟨fun g => ((φ (QuotientGroup.mk g):ℝ):ℂ) • T.field g,
    (Complex.continuous_ofReal.comp (φ.continuous.comp QuotientGroup.continuous_mk)).smul T.field.continuous⟩
  covariance g k x := by
    change ((φ (QuotientGroup.mk (g*k)):ℝ):ℂ) • T.field (g*k) (E.act k⁻¹ x) = E.act k⁻¹ (((φ (QuotientGroup.mk g):ℝ):ℂ) • T.field g x)
    rw [QuotientGroup.mk_mul_of_mem g k.property,T.covariance,map_smul]
  global := ⟨(inducedScalarCutoffAdjointable K E φ hφ).val * T.global.val,
    (inducedHilbertModule K E).adjointable_mul_mem_compact _ T.global.property⟩
  apply_eq x g := by
    change ((φ (QuotientGroup.mk g):ℝ):ℂ) • (T.global.val x).val g = ((φ (QuotientGroup.mk g):ℝ):ℂ) • T.field g (x.val g)
    rw [T.apply_eq]

include μ hK in
theorem inducedOperator_compact (T : InducedOperatorField K E)
    (hc : Continuous T.operator) (hT : ∀ g, T.operator g ∈ E.hilbert.compactOperators)
    (hV : VanishesModulo K fun g => ‖T.operator g‖) :
    T.toCLM ∈ (inducedHilbertModule K E).compactOperators := by
  classical
  let : IsClosed (K : Set G) := hK
  apply (inducedHilbertModule K E).isClosed_compactOperators.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨D,hD,hsmall⟩ := hV (ε/2) (half_pos hε)
  have hnear (z : G ⧸ K) : ∃ S : InducedRankApproximation K E, ∃ U : Set (G ⧸ K),
      IsOpen U ∧ z ∈ U ∧ ∀ x, QuotientGroup.mk x ∈ U → ‖T.operator x-S.field x‖ < ε/2 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    exact inducedRankApproximation_local K E μ hK T hc hT g (ε/2) (half_pos hε)
  choose S U hU hz hclose using hnear
  obtain ⟨t,ht⟩ := hD.elim_finite_subcover U hU (fun z _ => mem_iUnion.2 ⟨z,hz z⟩)
  let W : Option t → Set (G ⧸ K) := fun i => i.elim Dᶜ (fun z => U z.val)
  let R : Option t → InducedRankApproximation K E := fun i => i.elim InducedRankApproximation.zero (fun z => S z.val)
  have hW (i : Option t) : IsOpen (W i) := by cases i with | none => exact hD.isClosed.isOpen_compl | some i => exact hU i.val
  have hcover : (univ : Set (G ⧸ K)) ⊆ ⋃ i, W i := by
    intro z _
    by_cases hzD : z ∈ D
    · obtain ⟨w,hw,hwz⟩ := mem_iUnion₂.1 (ht hzD)
      exact mem_iUnion.2 ⟨some ⟨w,hw⟩,hwz⟩
    · exact mem_iUnion.2 ⟨none,hzD⟩
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ W hW (locallyFinite_of_finite W) hcover
  let weight (i : Option t) (z : G ⧸ K) := (φ i z : ℂ)
  have hφI (i : Option t) (z : G ⧸ K) : φ i z ∈ Icc (0:ℝ) 1 := ⟨φ.nonneg i z,φ.le_one i z⟩
  let S' (i : Option t) := (R i).cutoff K E (φ i) (hφI i)
  let T' : InducedSections K E →L[ℂ] InducedSections K E := ∑ i, (S' i).global.val
  have hT' : T' ∈ (inducedHilbertModule K E).compactOperators := Submodule.sum_mem _ fun i _ => (S' i).global.property
  have hs (i : Option t) (g : G) (hg : QuotientGroup.mk g ∈ W i) :
      ‖T.operator g-(R i).field g‖ < ε/2 := by
    cases i with
    | none =>
      change ‖T.operator g-0‖ < ε/2
      rw [sub_zero]
      exact hsmall g hg
    | some i => exact hclose i.val g hg
  refine ⟨T',hT',?_⟩
  change dist T.toCLM T' < ε
  refine (dist_eq_norm T.toCLM T').trans_lt ?_
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_) (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro g
  have h1 : ∑ i : Option t, weight i (QuotientGroup.mk g) = 1 := by
    change ∑ i : Option t, (φ i (QuotientGroup.mk g):ℂ) = 1
    rw [← Complex.ofReal_sum,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ _),Complex.ofReal_one]
  have hval : (T' x).val g = ∑ i : Option t, weight i (QuotientGroup.mk g) • ((R i).field g (x.val g)) := by
    change inducedSectionEval K E g ((∑ i, (S' i).global.val) x) = _
    have hs : (∑ i, (S' i).global.val) x = ∑ i, (S' i).global.val x := sum_apply _ _ _
    calc
      _ = inducedSectionEval K E g (∑ i, (S' i).global.val x) := congrArg (inducedSectionEval K E g) hs
      _ = ∑ i, inducedSectionEval K E g ((S' i).global.val x) := map_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun i _ => (S' i).apply_eq x g
  change ‖T.operator g (x.val g)-(T' x).val g‖ ≤ ε/2*‖x‖
  rw [hval]
  have e : T.operator g (x.val g)-∑ i : Option t, weight i (QuotientGroup.mk g) • ((R i).field g (x.val g)) =
      ∑ i : Option t, weight i (QuotientGroup.mk g) • ((T.operator g-(R i).field g) (x.val g)) := by
    simp only [_root_.sub_apply,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
  rw [e]
  calc
    ‖∑ i : Option t, weight i (QuotientGroup.mk g) • ((T.operator g-(R i).field g) (x.val g))‖ ≤
      ∑ i : Option t, ‖weight i (QuotientGroup.mk g) • ((T.operator g-(R i).field g) (x.val g))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Option t, φ i (QuotientGroup.mk g) * (ε/2*‖x‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      change ‖(φ i (QuotientGroup.mk g):ℂ)‖ * _ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg i _)]
      by_cases hz0 : φ i (QuotientGroup.mk g) = 0
      · simp [hz0]
      · have hg : QuotientGroup.mk g ∈ W i := hφ i (subset_tsupport (φ i) (Function.mem_support.2 hz0))
        exact mul_le_mul_of_nonneg_left (((T.operator g-(R i).field g).le_opNorm _).trans
          (mul_le_mul (hs i g hg).le (inducedSection_norm_apply_le K E x g) (norm_nonneg _) (by positivity))) (φ.nonneg i _)
    _ = ε/2*‖x‖ := by rw [← Finset.sum_mul,← finsum_eq_sum_of_fintype,φ.sum_eq_one (mem_univ _),one_mul]

end Bost.Lafforgue.Dirac
