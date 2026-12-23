module

public import Bost.Almost.GraphClosed
public import Bost.Almost.GraphFiniteRank
public import Bost.Almost.GraphCycle
public import Bost.Almost.GraphGroup

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem Ehat_test_first_mem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (c : ℂ) (u : C.wLp s p) (ω : TForm V) (hω : ω.IsTest) (hu : (u : C.Amb) = C.ambOf (C.frmT ω)) :
    ∃ w : C.Ehat s p, w.val.1 = (c,u) := by
  let d : C.wLp s p := ⟨_, C.pt_test_mem ω.d (GraphCutoff.isTest_d hω) s p⟩
  have h : (u,d) ∈ C.Edom s p := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω,hω,hu,rfl⟩)
  refine ⟨⟨((c,u),(0,d+c • C.oneW hz)),?_⟩,rfl⟩
  apply (C.mem_Ehat_iff hz _).2
  refine ⟨rfl,?_⟩
  change (u,d+c • C.oneW hz-c • C.oneW hz) ∈ C.Edom s p
  rw [add_sub_cancel_right]
  exact h

theorem Ehat_first_dense {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    DenseRange (fun w : C.Ehat s p => w.val.1) := by
  have h := (show Dense (Set.univ : Set ℂ) from dense_univ).prod (C.dense_test (s := s) hz.2.1)
  apply h.mono
  rintro ⟨c,u⟩ ⟨_,ω,hω,hu⟩
  exact C.Ehat_test_first_mem hz c u ω hω hu

theorem EhatA_zero_first_dense {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    DenseRange (fun w : C.EhatA s 0 p => w.val.1) := by
  apply (C.Ehat_first_dense hz).mono
  rintro x ⟨w,rfl⟩
  exact ⟨⟨w.val,(C.mem_EhatA_zero_iff w.val).2 w.property⟩,rfl⟩

theorem hatBilinear_surjective {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.region s p) : Function.Surjective (C.hatBilinear (t := s) (p := p) (q := q)) := by
  intro ℓ
  obtain ⟨y,hy⟩ := C.exists_hatDualRep (s := s) (p := p) (q := q) hz.1 hz.2.1 ((2 : ℂ) • ℓ)
  refine ⟨y,ContinuousLinearMap.ext fun x => ?_⟩
  rw [C.hatBilinear_apply,← hy,smul_apply,smul_eq_mul]
  ring

theorem hatBilinear_injective {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.region s p) : Function.Injective (C.hatBilinear (t := s) (p := p) (q := q)) := by
  intro y z hyz
  apply C.hatPair_unique hz.1 hz.2.1
  intro x
  have h := congrFun (congrArg (fun f : (ℂ × C.wLp s p) →L[ℂ] ℂ => (f : (ℂ × C.wLp s p) → ℂ)) hyz) x
  rw [C.hatBilinear_apply,C.hatBilinear_apply] at h
  exact mul_left_cancel₀ (by norm_num : (1/2 : ℂ) ≠ 0) h

theorem augmentedPair_right_separates {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.regionA s 0 p) (x : C.EhatA s 0 p)
    (hx : ∀ y : C.EhatLA s 0 p q, C.augmentedPairing y x = 0) : x = 0 := by
  have hr : C.region s p := by simpa only [add_zero] using hz.2.2
  have h : x.val.1 = 0 := by
    apply graphDual_separates (C.hatBilinear (t := s) (p := p) (q := q)) (C.EhatA s 0 p)
      (hD := C.isClosed_augmentedRight hz) (C.EhatA_vertical_zero hz) (C.hatBilinear_surjective hr)
    intro y
    exact hx ⟨y.val,(C.augmentedLeft_eq_pairingDualGraph (t := s) (α := 0) (p := p) (q := q)).symm ▸ y.property⟩
  exact graph_first_injective (C.EhatA s 0 p) (C.EhatA_vertical_zero hz) h

theorem dualGraph_pair_separates_left {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (P : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X)) (hP : Function.Injective P)
    (hDense : DenseRange (fun x : D => x.val.1)) (E : Submodule ℂ (Y × Y))
    (hE : E = pairingDualGraph P D) (y : E) (hy : ∀ x : D, P y.val.1 x.val.1 = 0) : y = 0 := by
  have h1 : y.val.1 = 0 := by
    apply hP
    apply ContinuousLinearMap.ext
    intro x
    rw [map_zero,zero_apply]
    exact hDense.induction_on x (isClosed_eq (P y.val.1).continuous continuous_const) hy
  have he : (0,y.val.2) ∈ pairingDualGraph P D := by
    rw [← hE,← h1,Prod.eta]
    exact y.property
  have h2 := graphDual_vertical_zero P D hP hDense y.val.2 he
  exact Subtype.ext (Prod.ext h1 h2)

theorem augmentedPair_left_separates {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.regionA s 0 p) (y : C.EhatLA s 0 p q)
    (hy : ∀ x : C.EhatA s 0 p, C.augmentedPairing y x = 0) : y = 0 :=
  dualGraph_pair_separates_left (C.hatBilinear (t := s) (p := p) (q := q)) (C.EhatA s 0 p)
    (C.hatBilinear_injective (p := p) (q := q) (show C.region s p from by simpa only [add_zero] using hz.2.2))
    (C.EhatA_zero_first_dense (show C.region s p from by simpa only [add_zero] using hz.2.2))
    (C.EhatLA s 0 p q) C.augmentedLeft_eq_pairingDualGraph y hy

end Bost.Lafforgue.Chart
