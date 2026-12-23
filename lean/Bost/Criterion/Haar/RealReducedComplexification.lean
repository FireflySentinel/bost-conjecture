module

public import Bost.Criterion.Haar.RealReducedNorm
public import Bost.KTheory.Descent
public import Bost.LocallyCompact.UniversalReducedComparisonK
public import Bost.LocallyCompact.UniversalReducedComparisonIff
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
  Bost.Analytic.BanachAlgebraObject.kFunctor

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK

open MeasureTheory MeasureTheory.Measure Topology
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK.Existence KK.Complexify KTheory

universe u v


variable {G : Type v} {D B : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℝ D] [StarModule ℝ D]
  [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
  (α : IsometricAction ℝ G D) [α.StronglyContinuous] [α.PreservesStar]
  [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (R : RealForm D B) (hc : IsCompat (asData R) α β)

local notation "A" => realAlgebra D α

local instance realComplexAlgebraStronglyContinuous : (A).action.StronglyContinuous := inferInstanceAs α.StronglyContinuous
local instance realComplexAlgebraPreservesStar : (A).action.PreservesStar := inferInstanceAs α.PreservesStar
local notation "X" => HaarCrossedProduct α μ
local notation "Y" => HaarCrossedProduct β μ
local notation "Xᵣ" => Reduced μ A
local notation "Yᵣ" => (UniversalReducedHaarCrossedProduct β μ)
local notation "E" => HaarComplexification.equiv α β μ R
local notation "N" => universalRegularHaarComparison β μ
local notation "P" => toReduced μ A

local instance realReducedComplexificationCStar : NonUnitalCStarAlgebra (Yᵣ) := universalReducedHaarCStarAlgebra β μ

local instance realReducedComplexificationRing : NonUnitalNormedRing (Yᵣ) :=
  (realReducedComplexificationCStar (μ := μ) (β := β)).toNonUnitalNormedRing

local instance realReducedComplexificationModule : NormedSpace ℂ (Yᵣ) :=
  (realReducedComplexificationCStar (μ := μ) (β := β)).toNormedSpace

local instance realReducedComplexificationAdd : AddCommMonoid (Yᵣ) :=
  (realReducedComplexificationRing (μ := μ) (β := β)).toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid


local instance realReducedComplexificationNormedAdd : NormedAddCommGroup (Yᵣ) :=
  (realReducedComplexificationRing (μ := μ) (β := β)).toNormedAddCommGroup

local instance realReducedComplexificationAddGroup : AddCommGroup (Yᵣ) :=
  (realReducedComplexificationNormedAdd (μ := μ) (β := β)).toAddCommGroup

local instance realReducedComplexificationAddMonoid : AddMonoid (Yᵣ) :=
  (realReducedComplexificationAdd (μ := μ) (β := β)).toAddMonoid

local instance realReducedComplexificationMul : Mul (Yᵣ) :=
  (realReducedComplexificationRing (μ := μ) (β := β)).toNonUnitalRing.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.toMulZeroClass.toMul

def reducedCoordinateMap : Y →ₙₐ[ℂ] Cplx (Xᵣ) :=
  (Cplx.map (NonUnitalStarAlgHom.toNonUnitalAlgHom (P))).comp (HaarComplexification.hom μ hc)

omit [β.PreservesStar] in
theorem reducedCoordinateMap_re (b : Y) : (reducedCoordinateMap α μ R hc b).re = P (E b).re := rfl

omit [β.PreservesStar] in
theorem reducedCoordinateMap_im (b : Y) : (reducedCoordinateMap α μ R hc b).im = P (E b).im := rfl

include hc in
theorem norm_reducedCoordinateMap_le (b : Y) : ‖reducedCoordinateMap α μ R hc b‖ ≤ 4 * ‖N b‖ := by
  refine (Cplx.norm_le_l1 _).trans ?_
  rw [Cplx.l1,reducedCoordinateMap_re,reducedCoordinateMap_im]
  linarith [reduced_complex_re_norm_le α μ R hc b,reduced_complex_im_norm_le α μ R hc b]

include hc in
theorem norm_reduced_le_coordinateMap (b : Y) : ‖N b‖ ≤ ‖reducedCoordinateMap α μ R hc b‖ := by
  refine (reduced_complex_norm_le α μ R hc b).trans ?_
  rw [← reducedCoordinateMap_re α μ R hc b,← reducedCoordinateMap_im α μ R hc b]
  exact Cplx.l1_le_norm _

private theorem denseRange_cplxMap {L D : Type*} [NonUnitalNormedRing L] [NormedSpace ℝ L]
    [IsScalarTower ℝ L L] [SMulCommClass ℝ L L] [NonUnitalNormedRing D] [NormedSpace ℝ D]
    [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] (f : L →ₙₐ[ℝ] D) (hf : DenseRange f) :
    DenseRange (Cplx.map f) := by
  have hp : DenseRange (Prod.map f f) := hf.prodMap hf
  have he : DenseRange ((Cplx.toProdL («E» := D)).symm : D × D → Cplx D) := (Cplx.toProdL («E» := D)).symm.surjective.denseRange
  have h := he.comp hp (Cplx.toProdL («E» := D)).symm.continuous
  have hRange : Set.range (Cplx.map f) = Set.range ((Cplx.toProdL («E» := D)).symm ∘ Prod.map f f) := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨(w.re,w.im),rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨⟨w.1,w.2⟩,rfl⟩
  intro z
  rw [hRange]
  exact h z

include hc in
omit [β.PreservesStar] in
theorem denseRange_reducedCoordinateMap : DenseRange (reducedCoordinateMap α μ R hc) := by
  have he : Function.Surjective (HaarComplexification.hom μ hc) := (E).surjective
  exact (denseRange_cplxMap (NonUnitalStarAlgHom.toNonUnitalAlgHom (P)) (denseRange_toReduced μ A)).comp
    he.denseRange (Cplx.continuous_map _ (continuous_toReduced μ A))

def nonUnitalHomLinear {S T : Type*} [NonUnitalNormedRing S] [NormedSpace ℂ S]
    [NonUnitalNormedRing T] [NormedSpace ℂ T] (f : S →ₙₐ[ℂ] T) : S →ₗ[ℂ] T where
  toFun := f
  map_add' := f.map_add
  map_smul' := f.map_smul

def denseLinearEquiv {S U V : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (f : S →ₗ[ℂ] U) (g : S →ₗ[ℂ] V)
    (hf : DenseRange f) (hg : DenseRange g)
    (hfg : ∃ c, ∀ x, ‖g x‖ ≤ c * ‖f x‖)
    (hgf : ∃ c, ∀ x, ‖f x‖ ≤ c * ‖g x‖) : U ≃L[ℂ] V :=
  (LinearEquiv.refl ℂ S).extend f g hf hfg hg hgf

private theorem denseLinearEquiv_apply {S U V : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (f : S →ₗ[ℂ] U) (g : S →ₗ[ℂ] V)
    (hf : DenseRange f) (hg : DenseRange g)
    (hfg : ∃ c, ∀ x, ‖g x‖ ≤ c * ‖f x‖)
    (hgf : ∃ c, ∀ x, ‖f x‖ ≤ c * ‖g x‖) (x : S) :
    denseLinearEquiv f g hf hg hfg hgf (f x) = g x :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ _

def denseAlgHom {S U V : Type*}
    [NonUnitalNormedRing S] [NormedSpace ℂ S]
    [NonUnitalNormedRing U] [NormedSpace ℂ U] [IsScalarTower ℂ U U] [SMulCommClass ℂ U U] [CompleteSpace U]
    [NonUnitalNormedRing V] [NormedSpace ℂ V] [IsScalarTower ℂ V V] [SMulCommClass ℂ V V] [CompleteSpace V]
    (f : S →ₙₐ[ℂ] U) (g : S →ₙₐ[ℂ] V)
    (hf : DenseRange f) (hg : DenseRange g)
    (hfg : ∃ c, ∀ x, ‖g x‖ ≤ c * ‖f x‖)
    (hgf : ∃ c, ∀ x, ‖f x‖ ≤ c * ‖g x‖) : U →ₙₐ[ℂ] V where
  toFun := denseLinearEquiv (nonUnitalHomLinear f) (nonUnitalHomLinear g) hf hg hfg hgf
  map_zero' := (denseLinearEquiv (nonUnitalHomLinear f) (nonUnitalHomLinear g) hf hg hfg hgf).map_zero
  map_add' := (denseLinearEquiv (nonUnitalHomLinear f) (nonUnitalHomLinear g) hf hg hfg hgf).map_add
  map_smul' := (denseLinearEquiv (nonUnitalHomLinear f) (nonUnitalHomLinear g) hf hg hfg hgf).map_smul
  map_mul' x y := by
    let e := denseLinearEquiv (nonUnitalHomLinear f) (nonUnitalHomLinear g) hf hg hfg hgf
    have he (a : S) : e (f a) = g a :=
      denseLinearEquiv_apply (nonUnitalHomLinear f) (nonUnitalHomLinear g) hf hg hfg hgf a
    have hClosed : IsClosed {z : U × U | e (z.1*z.2) = e z.1 * e z.2} :=
      isClosed_eq (e.continuous.comp (continuous_fst.mul continuous_snd))
        ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))
    refine hf.induction_on₂ hClosed (fun a b => ?_) x y
    change e (f a * f b) = e (f a) * e (f b)
    rw [← map_mul]
    exact (he (a*b)).trans
      ((map_mul g a b).trans (congrArg₂ (·*·) (he a).symm (he b).symm))

def reducedComplexLinearEquiv :=
  denseLinearEquiv (nonUnitalHomLinear (N).toNonUnitalAlgHom)
    (nonUnitalHomLinear (reducedCoordinateMap α μ R hc))
    (denseRange_universalRegularHaarComparison β μ)
    (denseRange_reducedCoordinateMap α μ R hc)
    ⟨4, norm_reducedCoordinateMap_le α μ R hc⟩
    ⟨1, fun x => by
      rw [one_mul]
      exact norm_reduced_le_coordinateMap α μ R hc x⟩

theorem reducedComplexLinearEquiv_apply (b : Y) :
    reducedComplexLinearEquiv α μ R hc (N b) = reducedCoordinateMap α μ R hc b :=
  denseLinearEquiv_apply _ _ _ _ _ _ _

def reducedComplexHom : (Yᵣ) →ₙₐ[ℂ] Cplx (Xᵣ) :=
  denseAlgHom (NonUnitalStarAlgHom.toNonUnitalAlgHom (N)) (reducedCoordinateMap α μ R hc)
    (denseRange_universalRegularHaarComparison β μ)
    (denseRange_reducedCoordinateMap α μ R hc)
    ⟨4, norm_reducedCoordinateMap_le α μ R hc⟩
    ⟨1, fun x => (norm_reduced_le_coordinateMap α μ R hc x).trans_eq (one_mul _).symm⟩

theorem reducedComplexHom_apply (b : Y) :
    reducedComplexHom α μ R hc (N b) = reducedCoordinateMap α μ R hc b :=
  reducedComplexLinearEquiv_apply α μ R hc b

theorem continuous_reducedComplexHom : Continuous (reducedComplexHom α μ R hc) :=
  (reducedComplexLinearEquiv α μ R hc).continuous

theorem bijective_reducedComplexHom : Function.Bijective (reducedComplexHom α μ R hc) :=
  (reducedComplexLinearEquiv α μ R hc).bijective

theorem reducedComplexHom_square :
    (reducedComplexHom α μ R hc).comp (NonUnitalStarAlgHom.toNonUnitalAlgHom (N)) =
      (Cplx.map (NonUnitalStarAlgHom.toNonUnitalAlgHom (P))).comp (HaarComplexification.hom μ hc) :=
  NonUnitalAlgHom.ext (reducedComplexHom_apply α μ R hc)

def realReducedKComparison (j : ℤ) :=
  nonUnitalKComparisonMap (NonUnitalStarAlgHom.toNonUnitalAlgHom (P)) (continuous_toReduced μ A) j

local notation "cot" => Cplx.map (NonUnitalStarAlgHom.toNonUnitalAlgHom (P))
local notation "Kcot" j => nonUnitalKComparisonMap (𝕜 := ℂ) («E» := Cplx (X)) («R» := Cplx (Xᵣ)) (cot) (Cplx.continuous_map _ (continuous_toReduced μ A)) j
local notation "Kdom" j => nonUnitalKComparisonMap (𝕜 := ℂ) («E» := Y) («R» := Cplx (X))
  (HaarComplexification.hom μ hc) (ContinuousLinearEquiv.continuous E) j
local notation "Kcod" j => nonUnitalKComparisonMap (𝕜 := ℂ) («E» := Yᵣ) («R» := Cplx (Xᵣ)) (reducedComplexHom α μ R hc) (continuous_reducedComplexHom α μ R hc) j

include hc in
omit [T2Space G] [LocallyCompactSpace G] [CStarRing D] [StarModule ℝ D]
  [α.PreservesStar] [β.PreservesStar] [InnerRegular μ] in
private theorem complexifiedDomainK_bijective (j : ℤ) : Function.Bijective (Kdom j) :=
  nonUnitalKComparisonMap_bijective (HaarComplexification.hom μ hc) (E).toHomeomorph.isEmbedding
    (E).surjective (E).continuous j

include hc in
private theorem complexifiedCodomainK_bijective (j : ℤ) : Function.Bijective (Kcod j) := by
  let e := reducedComplexLinearEquiv α μ R hc
  let f := reducedComplexHom α μ R hc
  have hf : IsEmbedding f := e.toHomeomorph.isEmbedding
  have hs : Function.Surjective f := e.surjective
  have h := nonUnitalKComparisonMap_bijective (𝕜 := ℂ) («E» := Yᵣ) («R» := Cplx (Xᵣ))
    f hf hs (continuous_reducedComplexHom α μ R hc) j
  exact h

private theorem bijective_after_complexification_square {X₀ Y₀ U₀ V₀ : Type*}
    [AddZero X₀] [AddZero Y₀] [AddZero U₀] [AddZero V₀]
    {a : X₀ →+ Y₀} {b : U₀ →+ V₀} {u : X₀ →+ U₀} {v : Y₀ →+ V₀}
    (h : v.comp a = b.comp u) (hu : Function.Bijective u) (hv : Function.Bijective v)
    (ha : Function.Bijective a) : Function.Bijective b := by
  have hb : Function.Bijective (b.comp u) := h ▸ hv.comp ha
  exact (Function.Bijective.of_comp_iff b hu).mp hb

private theorem universalRegularK_bijective (j : ℤ)
    (h : Function.Bijective (universalRegularHaarComparisonK β μ j)) :
    Function.Bijective (nonUnitalKComparisonMap (𝕜 := ℂ) («E» := Y) («R» := Yᵣ)
      (NonUnitalStarAlgHom.toNonUnitalAlgHom (N))
      (continuous_universalRegularHaarComparison β μ) j) :=
  (universalRegularHaarComparisonK_bijective_iff β μ j).mp h

include hc in
theorem complexifiedReducedK_bijective (j : ℤ)
    (h : Function.Bijective (universalRegularHaarComparisonK β μ j)) : Function.Bijective (Kcot j) := by
  have hq := complexifiedCodomainK_bijective α μ R hc j
  have hl := complexifiedDomainK_bijective α μ R hc j
  have hSq := nonUnitalKComparisonMap_natural (𝕜 := ℂ) («A» := Y) (B := Yᵣ) (C := Cplx (X))
    (D := Cplx (Xᵣ)) j (NonUnitalStarAlgHom.toNonUnitalAlgHom (N)) (cot)
    (HaarComplexification.hom μ hc) (reducedComplexHom α μ R hc)
    (continuous_universalRegularHaarComparison β μ) (Cplx.continuous_map _ (continuous_toReduced μ A))
    (E).continuous (continuous_reducedComplexHom α μ R hc) (reducedComplexHom_square α μ R hc)
  exact bijective_after_complexification_square
    (a := nonUnitalKComparisonMap (𝕜 := ℂ) («E» := Y) («R» := Yᵣ)
      (NonUnitalStarAlgHom.toNonUnitalAlgHom (N))
      (continuous_universalRegularHaarComparison β μ) j) (b := Kcot j)
    (u := Kdom j) (v := Kcod j) hSq hl hq (universalRegularK_bijective μ j h)

include hc in
theorem realReducedKComparison_bijective
    (h : ∀ j, Function.Bijective (universalRegularHaarComparisonK β μ j)) (j : ℤ) :
    Function.Bijective (realReducedKComparison α μ j) := by
  have hd := descent_bijective («E» := X) (F := Xᵣ) (NonUnitalStarAlgHom.toNonUnitalAlgHom (P))
    (continuous_toReduced μ A)
  have ht (k : ℤ) := complexifiedReducedK_bijective α μ R hc k (h k)
  exact hd ht j

end Bost.Criterion.Haar
