module

public import Bost.Criterion.Haar.RealReducedIsometry
public import Bost.Criterion.Haar.RealReducedHomotopy
public import Bost.LocallyCompact.HaarReducedPathEquiv

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap Topology
open scoped unitInterval CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open KK Statement LocallyCompact Analytic KK.Complexify KK.Existence

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass

private def pathPointwise {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →L[ℝ] B) : C(I,A) →L[ℝ] C(I,B) :=
  (show C(I,A) →ₗ[ℝ] C(I,B) from
    { toFun := fun p => ⟨fun t => f (p t), f.continuous.comp p.continuous⟩
      map_add' _ _ := ContinuousMap.ext fun _ => map_add f _ _
      map_smul' _ _ := ContinuousMap.ext fun _ => map_smul f _ _ }).mkContinuous ‖f‖
    (fun p => (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t =>
      (f.le_opNorm (p t)).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm p t) (norm_nonneg _)))

private def pathIncl {A B : Type*} [NonUnitalNormedRing A] [StarRing A] [ContinuousStar A] [NormedSpace ℝ A]
    [NonUnitalCStarAlgebra B] (R : RealForm A B) : C(I,A) →⋆ₙₐ[ℝ] C(I,B) where
  toFun p := ⟨fun t => R.ι (p t), (AddMonoidHomClass.isometry_of_norm R.ι R.norm_ι).continuous.comp p.continuous⟩
  map_zero' := ContinuousMap.ext fun _ => map_zero R.ι
  map_add' _ _ := ContinuousMap.ext fun _ => map_add R.ι _ _
  map_smul' _ _ := ContinuousMap.ext fun _ => map_smul R.ι _ _
  map_mul' _ _ := ContinuousMap.ext fun _ => map_mul R.ι _ _
  map_star' _ := ContinuousMap.ext fun _ => map_star R.ι _

private def continuousPathRealForm {A B : Type*} [NonUnitalNormedRing A] [StarRing A] [ContinuousStar A] [NormedSpace ℝ A]
    [NonUnitalCStarAlgebra B] (R : RealForm A B) : RealForm C(I,A) C(I,B) where
  ι := pathIncl R
  norm_ι _ := norm_path fun _ => R.norm_ι _
  re := pathPointwise R.re
  im := pathPointwise R.im
  re_ι _ := ContinuousMap.ext fun _ => R.re_ι _
  im_ι _ := ContinuousMap.ext fun _ => R.im_ι _
  re_I _ := ContinuousMap.ext fun _ => R.re_I _
  im_I _ := ContinuousMap.ext fun _ => R.im_I _
  decompose _ := ContinuousMap.ext fun _ => R.decompose _
  norm_conj _ := norm_path fun _ => R.norm_conj _

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (X : Obj.{u} ℝ G)

private def pathRealForm : RealForm X.path.alg.carrier (Complexify.obj X).path.alg.carrier :=
  continuousPathRealForm (Complexify.form X)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem pathRealForm_compat :
    IsCompat (asData (pathRealForm X)) X.path.alg.action (Complexify.obj X).path.alg.action :=
  fun g a => ContinuousMap.ext fun t => Complexify.compat X g (a t)

local instance realReducedPathCoefficientOrder : PartialOrder (Complexify.obj X).alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance realReducedPathCoefficientStarOrder : StarOrderedRing (Complexify.obj X).alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

local notation "Xᵣ" => Reduced μ X.alg
local notation "Pᵣ" => Reduced μ X.path.alg

def pathEvaluationCLM {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : I → A →ₗ[ℝ] B)
    (hc : Continuous fun z : I × A => f z.1 z.2) (hb : ∀ t a, ‖f t a‖ ≤ ‖a‖) :
    A →L[ℝ] C(I,B) := by
  let L : A →ₗ[ℝ] C(I,B) :=
    { toFun := fun a => ⟨fun t => f t a,hc.comp (continuous_id.prodMk continuous_const)⟩
      map_add' _ _ := ContinuousMap.ext fun _ => map_add (f _) _ _
      map_smul' _ _ := ContinuousMap.ext fun _ => map_smul (f _) _ _ }
  exact L.mkContinuous 1 (fun a => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg a)).mpr
    exact fun t => hb t a)

def realReducedPathEvaluation : Pᵣ →L[ℝ] C(I,Xᵣ) := by
  let h : I × X.path.alg.carrier → X.alg.carrier := fun z => z.2 z.1
  have hc : Continuous h := continuous_eval.comp continuous_swap
  have he := continuous_regularReducedFamily (X := X.path) (Y := X) μ
    (fun t => (X.ev t).toHom) hc (fun t => (X.ev t).equivariant)
  let f (t : I) : Pᵣ →ₗ[ℝ] Xᵣ :=
    { toFun := regularReducedCrossed μ (X.ev t)
      map_add' := map_add (regularReducedCrossed μ (X.ev t))
      map_smul' := map_smul (regularReducedCrossed μ (X.ev t)) }
  have hb (t : I) (a : Pᵣ) :=
    Statement.norm_reducedMap_le μ (X.ev t).toHom (X.ev t).norm_le (X.ev t).equivariant a
  let L := @pathEvaluationCLM Pᵣ Xᵣ inferInstance inferInstance inferInstance inferInstance
  exact L f he hb

theorem realReducedPathEvaluation_apply (a : Pᵣ) (t : I) :
    realReducedPathEvaluation μ X a t = regularReducedCrossed μ (X.ev t) a := rfl

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
private theorem pathRealInclude_eval (a : GAlgebra.Crossed μ X.path.alg) (t : I) :
    crossed μ ((Complexify.obj X).ev t)
        (haarRealInclude (β := (Complexify.obj X).path.alg.action) μ (pathRealForm X) a) =
    haarRealInclude (β := (Complexify.obj X).alg.action) μ (Complexify.form X) (crossed μ (X.ev t) a) := by
  apply HaarCrossedProduct.ext
  let g := (Complexify.obj X).ev t
  let f := X.ev t
  have h₁ := HaarCrossedProduct.coe_mapCoefficients g.toHom.toNonUnitalAlgHom (continuous g)
    g.equivariant (haarRealInclude (β := (Complexify.obj X).path.alg.action) μ (pathRealForm X) a)
  have h₂ := haarRealInclude_ae (β := (Complexify.obj X).path.alg.action) μ (pathRealForm X) a
  have h₃ := haarRealInclude_ae (β := (Complexify.obj X).alg.action) μ (Complexify.form X) (crossed μ f a)
  have h₄ := HaarCrossedProduct.coe_mapCoefficients f.toHom.toNonUnitalAlgHom
    (continuous f) f.equivariant a
  filter_upwards [h₁,h₂,h₃,h₄] with u hu₁ hu₂ hu₃ hu₄
  have he : g.toHom ((pathRealForm X).ι (a u)) = (Complexify.form X).ι (f.toHom (a u)) := rfl
  exact hu₁.trans ((congrArg g.toHom hu₂).trans
    (he.trans ((congrArg (Complexify.form X).ι hu₄.symm).trans hu₃.symm)))

local notation "Y" => Complexify.obj X
local instance realReducedPathComplexPathOrder : PartialOrder (Y).path.alg.carrier :=
  CStarAlgebra.spectralOrder _
local instance realReducedPathComplexPathStarOrder : StarOrderedRing (Y).path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance realReducedPathFiberCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct (Y).alg.action μ) :=
  universalReducedHaarCStarAlgebra (Y).alg.action μ
local instance realReducedPathFiberAdd : NormedAddCommGroup ↥(UniversalReducedHaarCrossedProduct (Y).alg.action μ) :=
  (realReducedPathFiberCStar μ X).toNonUnitalNormedRing.toNormedAddCommGroup
local instance realReducedPathFiberStar : StarAddMonoid ↥(UniversalReducedHaarCrossedProduct (Y).alg.action μ) :=
  (realReducedPathFiberCStar μ X).toStarRing.toStarAddMonoid

local notation "χ" => universalRegularHaarComparison (GAlgebra.action (Obj.alg Y)) μ
local notation "χI" => universalRegularHaarComparison (GAlgebra.action (Obj.alg (Obj.path Y))) μ
local notation "ιR" => haarRealInclude (β := GAlgebra.action (Obj.alg Y)) μ (Complexify.form X)
local notation "ιRI" => haarRealInclude (β := GAlgebra.action (Obj.alg (Obj.path Y))) μ (pathRealForm X)
local notation "evI" => IsometricStarAlgebraEquiv.toLinearIsometryEquiv
  (reducedHaarPathEquiv (GAlgebra.action (Obj.alg Y)) μ)

private theorem norm_realReducedEval_dense (a : GAlgebra.Crossed μ X.path.alg) (t : I) :
    ‖realReducedPathEvaluation μ X (toReduced μ X.path.alg a) t‖ =
      ‖(χ) ((ιR) (crossed μ (X.ev t) a))‖ := by
  have hr := realReducedPathEvaluation_apply μ X (toReduced μ X.path.alg a) t
  exact (congrArg norm (hr.trans (regularReducedCrossed_apply μ (X.ev t) a))).trans
    (norm_realReduced_include μ X (Y) (Complexify.form X) (Complexify.compat X) (crossed μ (X.ev t) a))

private theorem complexReducedEval_dense (a : GAlgebra.Crossed μ X.path.alg) (t : I) :
    (evI) ((χI) ((ιRI) a)) t = (χ) ((ιR) (crossed μ (X.ev t) a)) := by
  have hR := reducedHaarPathEquiv_apply (Y).alg.action μ ((χI) ((ιRI) a)) t
  have hc := (universalReducedHaarMap_apply μ ((Y).ev t).toHom ((Y).ev t).equivariant ((ιRI) a)).trans
    (congrArg (χ) (pathRealInclude_eval μ X a t))
  exact hR.trans hc

private theorem norm_realReducedPath_dense (a : GAlgebra.Crossed μ X.path.alg) :
    ‖realReducedPathEvaluation μ X (toReduced μ X.path.alg a)‖ = ‖toReduced μ X.path.alg a‖ := by
  have he := norm_path (p := realReducedPathEvaluation μ X (toReduced μ X.path.alg a))
    (q := (evI) ((χI) ((ιRI) a))) fun t =>
      (norm_realReducedEval_dense μ X a t).trans (congrArg norm (complexReducedEval_dense μ X a t)).symm
  exact he.trans (((evI).norm_map ((χI) ((ιRI) a))).trans
    (norm_realReduced_include μ X.path (Y).path (pathRealForm X) (pathRealForm_compat X) a).symm)

theorem isometry_realReducedPathEvaluation : Isometry (realReducedPathEvaluation μ X) := by
  apply AddMonoidHomClass.isometry_of_norm
  exact isClosed_property (denseRange_toReduced μ X.path.alg)
    (isClosed_eq (realReducedPathEvaluation μ X).continuous.norm continuous_norm)
    (norm_realReducedPath_dense μ X)

end Bost.Criterion.Haar
