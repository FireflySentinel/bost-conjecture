module

public import Bost.Criterion.Haar.CompactGreenJulgReducedAction
public import Bost.Analytic.HilbertModuleRestriction

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [CStarRing B]
  (M : HilbertModule ℂ B) (V : Submodule ℂ M.V)
  (hV : IsClosed (V : Set M.V)) (hr : ∀ (b : B) (v : V), M.right b v.val ∈ V)

def closedModuleRight : B →ₗ[ℂ] V →ₗ[ℂ] V :=
  LinearMap.mk₂ ℂ (fun b v => ⟨M.right b v.val,hr b v⟩)
    (fun b c v => Subtype.ext ((M.right.flip v.val).map_add b c))
    (fun r b v => Subtype.ext ((M.right.flip v.val).map_smul r b))
    (fun b v w => Subtype.ext ((M.right b).map_add v.val w.val))
    (fun r b v => Subtype.ext ((M.right b).map_smul r v.val))

def closedModule : HilbertModule ℂ B where
  V := V
  complete := hV.completeSpace_coe
  right := (M.closedModuleRight V hr).mkContinuous₂ 1 (fun b v => by
    rw [one_mul]
    exact M.right_bound b v.val)
  right_mul b c v := Subtype.ext (M.right_mul b c v.val)
  right_bound b v := M.right_bound b v.val
  inner v w := M.inner v.val w.val
  inner_add v w z := M.inner_add v.val w.val z.val
  inner_smul r v w := M.inner_smul r v.val w.val
  inner_right v w b := M.inner_right v.val w.val b
  inner_star v w := M.inner_star v.val w.val
  inner_positive v := M.inner_positive v.val
  inner_norm v := M.inner_norm v.val
  inner_bound v w := M.inner_bound v.val w.val

end Bost.Analytic.HilbertModule

namespace Bost.Criterion.Haar

open Analytic LocallyCompact MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]
  (E : EquivariantHilbertModule β) [E.StronglyContinuous]

local notation "R" => UniversalReducedHaarCrossedProduct β μ
local instance greenFixedModuleCStar : NonUnitalCStarAlgebra ↥R := universalReducedHaarCStarAlgebra β μ
local instance greenFixedClosureModuleReal : NormedSpace ℝ E.hilbert.V :=
  NormedSpace.restrictScalars ℝ ℂ E.hilbert.V
local instance greenFixedClosureModuleTower : IsScalarTower ℝ ℂ E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "M" => E.haarCanonicalRectangularModule μ

def greenFixedSectionLinear : E.hilbert.V →ₗ[ℂ] (M).V := by
  let S : E.hilbert.V →ₗ[ℂ] C(G,E.hilbert.V) :=
    { toFun := greenFixedSection β E
      map_add' := fun x y => ContinuousMap.ext fun g => (E.act g).map_add x y
      map_smul' := fun r x => ContinuousMap.ext fun g => by
        change E.act g (r • x) = r • E.act g x
        exact (E.act g).map_smul r x }
  exact (E.haarCanonicalRectangularVector μ).toLinearMap.comp ((ContinuousMap.toLp 1 μ ℂ).toLinearMap.comp S)

theorem greenFixedSectionLinear_apply (x : E.hilbert.V) :
    greenFixedSectionLinear μ E x = greenDescendedFixedSection μ E x := rfl

def greenFixedSpan : Submodule ℂ (M).V := (LinearMap.range (greenFixedSectionLinear μ E)).topologicalClosure

theorem greenFixedSpan_closed : IsClosed (greenFixedSpan μ E : Set (M).V) :=
  Submodule.isClosed_topologicalClosure _

theorem greenFixedSection_mem (x : E.hilbert.V) : greenDescendedFixedSection μ E x ∈ greenFixedSpan μ E :=
  Submodule.le_topologicalClosure _ ⟨x,rfl⟩

def greenFixedCrossedCoefficient (b : C(G,B)) : ↥R :=
  universalRegularHaarComparison β μ (compactHaarClass β μ (greenCrossedVector β b))

omit [PartialOrder B] [StarOrderedRing B] in
theorem greenFixedCrossedCoefficient_dense : DenseRange (greenFixedCrossedCoefficient (β := β) μ) := by
  have hd : DenseRange (compactHaarClass β μ) := ContinuousMap.toLp_denseRange (p := 1) B μ ℂ (by norm_num)
  have h := (denseRange_universalRegularHaarComparison β μ).comp hd
    (AddMonoidHomClass.continuous_of_bound (universalRegularHaarComparison β μ) 1 (fun a =>
      (norm_universalRegularHaarComparison_le β μ a).trans_eq (one_mul _).symm))
  apply h.mono
  rintro _ ⟨b,rfl⟩
  exact ⟨(greenCrossedVectorEquiv β).symm b,congrArg (fun f => universalRegularHaarComparison β μ (compactHaarClass β μ f))
    ((greenCrossedVectorEquiv β).apply_symm_apply b)⟩

private theorem right_closedRange_mem {A V W C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (T : A →L[ℂ] V →L[ℂ] V) (q : C → A) (hq : DenseRange q) (L : W →ₗ[ℂ] V)
    (h : ∀ c w, ∃ w', T (q c) (L w) = L w') (b : A) (x : V)
    (hx : x ∈ (LinearMap.range L).topologicalClosure) : T b x ∈ (LinearMap.range L).topologicalClosure := by
  let S := (LinearMap.range L).topologicalClosure
  have hs : IsClosed (S : Set V) := Submodule.isClosed_topologicalClosure _
  have hclosed : IsClosed {b : A | T b x ∈ S} := hs.preimage (T.continuous.clm_apply continuous_const)
  refine closure_minimal ?_ hclosed (hq b)
  rintro _ ⟨c,rfl⟩
  change T (q c) x ∈ S
  apply closure_minimal _ (hs.preimage (T (q c)).continuous) hx
  rintro _ ⟨w,rfl⟩
  obtain ⟨w',hw'⟩ := h c w
  change T (q c) (L w) ∈ S
  rw [hw']
  exact Submodule.le_topologicalClosure _ ⟨w',rfl⟩

theorem greenFixedSpan_right (b : ↥R) (x : greenFixedSpan μ E) : (M).right b x.val ∈ greenFixedSpan μ E := by
  have h (a : C(G,B)) (v : E.hilbert.V) :
      ∃ w : E.hilbert.V, (M).right (greenFixedCrossedCoefficient (β := β) μ a) (greenFixedSectionLinear μ E v) =
        greenFixedSectionLinear μ E w := by
    refine ⟨greenTensorValue β E μ v a,?_⟩
    exact greenDescendedFixedSection_right μ E v a
  exact right_closedRange_mem (M).right (greenFixedCrossedCoefficient (β := β) μ)
    (greenFixedCrossedCoefficient_dense (β := β) μ) (greenFixedSectionLinear μ E) h b x.val x.property

def greenFixedModule : HilbertModule ℂ ↥R := (M).closedModule (greenFixedSpan μ E) (greenFixedSpan_closed μ E) (greenFixedSpan_right μ E)

def greenFixedVector (x : E.hilbert.V) : (greenFixedModule μ E).V :=
  ⟨greenDescendedFixedSection μ E x,greenFixedSection_mem μ E x⟩

private theorem denseRange_closedRange {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (L : W →ₗ[ℂ] V) :
    DenseRange (fun w : W => (⟨L w,Submodule.le_topologicalClosure _ ⟨w,rfl⟩⟩ : (LinearMap.range L).topologicalClosure)) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have h : Subtype.val '' range (fun w : W => (⟨L w,Submodule.le_topologicalClosure _ ⟨w,rfl⟩⟩ : (LinearMap.range L).topologicalClosure)) =
      LinearMap.range L := by
    ext z
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨⟨L v,Submodule.le_topologicalClosure _ ⟨v,rfl⟩⟩,⟨v,rfl⟩,rfl⟩
  rw [h]
  exact x.property

theorem greenFixedVector_dense : DenseRange (greenFixedVector μ E) :=
  denseRange_closedRange (greenFixedSectionLinear μ E)

theorem greenFixedVector_continuous : Continuous (greenFixedVector μ E) := by
  let S : E.hilbert.V →ₗ[ℂ] C(G,E.hilbert.V) :=
    { toFun := greenFixedSection β E
      map_add' := fun x y => ContinuousMap.ext fun g => (E.act g).map_add x y
      map_smul' := fun r x => ContinuousMap.ext fun g => by
        change E.act g (r • x) = r • E.act g x
        exact (E.act g).map_smul r x }
  have hS : Continuous S := (S.mkContinuous 1 (fun x => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro g
    exact (E.act g).norm_map x |>.le)).continuous
  exact ((E.haarCanonicalRectangularVector μ).continuous.comp
    ((ContinuousMap.toLp 1 μ ℂ).continuous.comp hS)).subtype_mk _

theorem greenFixedVector_inner (x y : E.hilbert.V) :
    (greenFixedModule μ E).inner (greenFixedVector μ E x) (greenFixedVector μ E y) =
      universalRegularHaarComparison β μ (compactHaarClass β μ (greenFixedCoefficient β E x y)) :=
  greenDescendedFixedSection_inner μ E x y

end Bost.Criterion.Haar
