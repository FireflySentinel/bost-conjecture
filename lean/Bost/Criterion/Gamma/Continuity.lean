module

public import Bost.Criterion.Haar.ReducedLift
public import Bost.Criterion.Haar.ReducedExactCore
public import Bost.LocallyCompact.HaarCompactDensity
public import Bost.Analytic.NonUnitalKDirectedLimit

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK
  Bost.Analytic.nonUnitalKComparisonMap HomotopyGroup.commGroup

open CategoryTheory MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

attribute [local instance] reducedCoeffOrder reducedCoeffStarOrder

variable {D : Obj.{u} ℂ G} {J : Type*} [SemilatticeSup J] [OrderBot J] {E : J → Obj.{u} ℂ G}
  (i : ∀ j, EquivHom (E j) D) (t : ∀ j k, j ≤ k → EquivHom (E j) (E k))

section Exhaustion

universe w

variable {J : Type*} [SemilatticeSup J] [OrderBot J] {A : BanachAlgebraObject.{w} ℂ}
  {B : J → BanachAlgebraObject.{w} ℂ} (X : NonUnitalKExhaustion ℂ J A.A (fun j => (B j).A))
  (f : ∀ j, B j ⟶ A) (hf : ∀ j a, (f j).hom a = X.embed j a) [BottData ℂ]
  [NeZero (BottData.d ℂ)]

include hf

private theorem kFunctor_exists_map_eq (n : ℤ) (z : (BanachAlgebraObject.kFunctor n).obj A) :
    ∃ j, ∃ y : (BanachAlgebraObject.kFunctor n).obj (B j),
      ((BanachAlgebraObject.kFunctor n).map (f j)).hom y = z := by
  obtain ⟨j, y, hy⟩ := X.exists_toAmbient_eq n z
  have he : (f j).hom = X.embed j := NonUnitalAlgHom.ext (hf j)
  exact ⟨j, y, (DFunLike.congr_fun (nonUnitalKComparisonMap_congr n he (f j).continuous
    (X.isEmbedding j).continuous) y).trans hy⟩

private theorem kFunctor_exists_transition_eq_zero (g : ∀ j k, j ≤ k → (B j ⟶ B k))
    (hg : ∀ j k (h : j ≤ k) a, X.embed k ((g j k h).hom a) = X.embed j a) (n : ℤ) (j : J)
    (y : (BanachAlgebraObject.kFunctor n).obj (B j))
    (hy : ((BanachAlgebraObject.kFunctor n).map (f j)).hom y = 0) :
    ∃ k, ∃ h : j ≤ k, ((BanachAlgebraObject.kFunctor n).map (g j k h)).hom y = 0 := by
  have he : (f j).hom = X.embed j := NonUnitalAlgHom.ext (hf j)
  obtain ⟨k, h, hz⟩ := X.exists_transitionK_eq_zero n j y
    ((DFunLike.congr_fun (nonUnitalKComparisonMap_congr n he.symm
      (X.isEmbedding j).continuous (f j).continuous) y).trans hy)
  have ht : X.transition h = (g j k h).hom := by
    apply NonUnitalAlgHom.ext
    intro a
    apply (X.isEmbedding k).injective
    exact (DFunLike.congr_fun (X.embed_comp_transition h) a).trans (hg j k h a).symm
  exact ⟨k, h, (DFunLike.congr_fun (nonUnitalKComparisonMap_congr n ht.symm (g j k h).continuous
    (X.continuous_transition h)) y).trans hz⟩

end Exhaustion

section Directed

variable {J : Type*} [SemilatticeSup J] [OrderBot J] {R : J → Type*} {S : Type*}
  [∀ j, NonUnitalNormedRing (R j)] [∀ j, NormedSpace ℂ (R j)] [NonUnitalNormedRing S]
  [NormedSpace ℂ S] (φ : ∀ j, R j →ₙₐ[ℂ] S)

private theorem dense_iUnion_range_of_directed
    (hm : ∀ {j k : J}, j ≤ k → range (φ j) ⊆ range (φ k)) {L : Type*} (F : L → S)
    (hF : DenseRange F)
    (hmem : ∀ T : Submodule ℂ S, IsClosed (T : Set S) → (∀ j, range (φ j) ⊆ T) → ∀ f, F f ∈ T) :
    Dense (⋃ j, range (φ j)) := by
  let T : Submodule ℂ S :=
    { carrier := ⋃ j, range (φ j)
      zero_mem' := mem_iUnion.mpr ⟨⊥, 0, map_zero _⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        obtain ⟨k, hk⟩ := mem_iUnion.mp hy
        obtain ⟨a, ha⟩ := hm (le_sup_left : j ≤ j ⊔ k) hj
        obtain ⟨b, hb⟩ := hm (le_sup_right : k ≤ j ⊔ k) hk
        exact mem_iUnion.mpr ⟨j ⊔ k, a + b, by rw [map_add, ha, hb]⟩
      smul_mem' := by
        intro c x hx
        obtain ⟨j, a, ha⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j, c • a, by rw [map_smul, ha]⟩ }
  have hc : range F ⊆ closure (T : Set S) := by
    rintro _ ⟨f, rfl⟩
    exact hmem T.topologicalClosure T.isClosed_topologicalClosure
      (fun j x hx => T.le_topologicalClosure (mem_iUnion.mpr ⟨j, hx⟩)) f
  intro x
  exact closure_minimal hc isClosed_closure (hF x)

end Directed

omit [OrderBot J] in
theorem reducedCrossed_transition (ht : ∀ j k (h : j ≤ k) a, (i k).toHom ((t j k h).toHom a) = (i j).toHom a)
    {j k : J} (h : j ≤ k) (x : reducedCarrier μ (E j)) :
    reducedCrossed μ (i k) (reducedCrossed μ (t j k h) x) = reducedCrossed μ (i j) x := by
  have he : (t j k h).comp (i k) = i j := EquivHom.ext (ht j k h)
  rw [← he, reducedCrossed_comp]
  rfl

theorem dense_iUnion_range_reducedCrossed
    (ht : ∀ j k (h : j ≤ k) a, (i k).toHom ((t j k h).toHom a) = (i j).toHom a)
    (hd : Dense (⋃ j, range (i j).toHom)) :
    Dense (⋃ j, range (reducedCrossed μ (i j))) := by
  have hm {j k : J} (h : j ≤ k) : range (reducedCrossed μ (i j)) ⊆ range (reducedCrossed μ (i k)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, reducedCrossed_transition μ i t ht h x⟩
  let : ∀ j, NonUnitalNormedRing (reducedCarrier μ (E j)) := fun j => reducedCarrierRing μ (E j)
  let : ∀ j, NormedSpace ℂ (reducedCarrier μ (E j)) := fun j => reducedCarrierModule μ (E j)
  let : NonUnitalNormedRing (reducedCarrier μ D) := reducedCarrierRing μ D
  let : NormedSpace ℂ (reducedCarrier μ D) := reducedCarrierModule μ D
  refine dense_iUnion_range_of_directed (fun j => reducedCrossed μ (i j)) hm
    (universalRegularHaarComparison D.alg.action μ)
    (denseRange_universalRegularHaarComparison D.alg.action μ) fun T hT hTr f => ?_
  let F : Lp D.alg.carrier 1 μ →L[ℂ] reducedCarrier μ D :=
    LinearMap.mkContinuous
      { toFun := fun f => universalRegularHaarComparison D.alg.action μ f
        map_add' := fun f g => map_add (universalRegularHaarComparison D.alg.action μ) f g
        map_smul' := fun c f => map_smul (universalRegularHaarComparison D.alg.action μ) c f }
      1 fun f => (norm_universalRegularHaarComparison_le D.alg.action μ f).trans (one_mul _).ge
  have hF (f : Lp D.alg.carrier 1 μ) : F f ∈ T := by
    refine map_L1_denseSpan_mem (⋃ j, range (i j).toHom) (hd.mono Submodule.subset_span)
      T hT F ?_ f
    intro x hx S hS hν
    obtain ⟨j, b, rfl⟩ := mem_iUnion.mp hx
    let f₀ : HaarCrossedProduct (E j).alg.action μ := indicatorConstLp 1 hS hν b
    have he : (HaarCrossedProduct.mapCoefficients (μ := μ) (α := (E j).alg.action) (β := D.alg.action)
        (i j).toHom.toNonUnitalAlgHom (continuous_nonUnitalCStarHom _) (i j).equivariant f₀ :
          Lp D.alg.carrier 1 μ) = indicatorConstLp 1 hS hν ((i j).toHom b) := by
      apply Lp.ext
      filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ) (α := (E j).alg.action)
          (β := D.alg.action) (i j).toHom.toNonUnitalAlgHom (continuous_nonUnitalCStarHom _)
          (i j).equivariant f₀,
        indicatorConstLp_coeFn (p := 1) (hs := hS) (hμs := hν) (c := b),
        indicatorConstLp_coeFn (p := 1) (hs := hS) (hμs := hν) (c := (i j).toHom b)] with g h₁ h₂ h₃
      refine h₁.trans (Eq.trans ?_ h₃.symm)
      change (i j).toHom (indicatorConstLp 1 hS hν b g) = _
      rw [h₂]
      by_cases hg : g ∈ S
      · rw [indicator_of_mem hg, indicator_of_mem hg]
      · rw [indicator_of_notMem hg, indicator_of_notMem hg, map_zero]
    refine hTr j ⟨universalRegularHaarComparison (E j).alg.action μ f₀, ?_⟩
    change universalReducedHaarMap μ (i j).toHom (i j).equivariant
      (universalRegularHaarComparison (E j).alg.action μ f₀) = _
    rw [universalReducedHaarMap_apply]
    exact congrArg (universalRegularHaarComparison D.alg.action μ) he
  exact hF f

def reducedExhaustion (hi : ∀ j, Function.Injective (i j).toHom)
    (ht : ∀ j k (h : j ≤ k) a, (i k).toHom ((t j k h).toHom a) = (i j).toHom a)
    (hd : Dense (⋃ j, range (i j).toHom)) :
    NonUnitalKExhaustion ℂ J (reducedCarrier μ D) (fun j => reducedCarrier μ (E j)) where
  embed j := reducedCrossed μ (i j)
  isEmbedding j := (AddMonoidHomClass.isometry_of_norm (reducedCrossed μ (i j))
    (norm_universalReducedHaarMap_of_injective μ (i j).toHom (i j).equivariant (hi j))).isEmbedding
  range_mono j k h x := by
    rintro ⟨y, rfl⟩
    exact ⟨_, reducedCrossed_transition μ i t ht h y⟩
  isClosed_range j := (AddMonoidHomClass.isometry_of_norm (reducedCrossed μ (i j))
    (norm_universalReducedHaarMap_of_injective μ (i j).toHom (i j).equivariant (hi j))).isClosedEmbedding.isClosed_range
  dense_iUnion := dense_iUnion_range_reducedCrossed μ i t ht hd

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  (hi : ∀ j, Function.Injective (i j).toHom)
  (ht : ∀ j k (h : j ≤ k) a, (i k).toHom ((t j k h).toHom a) = (i j).toHom a)
  (hd : Dense (⋃ j, range (i j).toHom))

include t hi ht hd

theorem exists_reducedLift_map_eq (n : ℤ) (z : (reducedLift.{u,v} μ n).obj D) :
    ∃ j, ∃ y : (reducedLift.{u,v} μ n).obj (E j), (reducedLift μ n).map (ofHom (i j)) y = z := by
  have h := kFunctor_exists_map_eq (A := reducedAlgebra μ D) (B := fun j => reducedAlgebra μ (E j))
    (reducedExhaustion μ i t hi ht hd) (fun j => reducedAlgebraMap μ (i j)) (fun _ _ => rfl) n z
  obtain ⟨j, y, hy⟩ := h
  refine ⟨j, y, ?_⟩
  exact (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (reducedLift_hom μ n (i j))) y).trans hy

theorem exists_reducedLift_transition_eq_zero (n : ℤ) (j : J) (y : (reducedLift.{u,v} μ n).obj (E j))
    (hy : (reducedLift μ n).map (ofHom (i j)) y = 0) :
    ∃ k, ∃ h : j ≤ k, (reducedLift μ n).map (ofHom (t j k h)) y = 0 := by
  have hy' := (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (reducedLift_hom μ n (i j))) y).symm.trans hy
  have h := kFunctor_exists_transition_eq_zero (A := reducedAlgebra μ D)
    (B := fun j => reducedAlgebra μ (E j)) (reducedExhaustion μ i t hi ht hd)
    (fun j => reducedAlgebraMap μ (i j)) (fun _ _ => rfl)
    (fun j k h => reducedAlgebraMap μ (t j k h))
    (fun j k h a => reducedCrossed_transition μ i t ht h a) n j y hy'
  obtain ⟨k, hk, hz⟩ := h
  refine ⟨k, hk, ?_⟩
  exact (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (reducedLift_hom μ n (t j k hk))) y).trans
    hz

end Bost.Criterion.Gamma
