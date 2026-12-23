module

public import Bost.Criterion.GammaLift.Identify
public import Bost.Criterion.GammaLift.Support

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK KK.External Analytic Statement LocallyCompact Criterion.Haar
  Criterion.Gamma Bost.Amenable.HigsonKasparov OAI.WeakPureInfiniteness

universe u v

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj)
  (κ : Weight (Y := Z) μ) (hess : Essential c) (hsa : star c.operator = c.operator)
  (hn : ‖c.operator‖ ≤ 1)

local notation "Dz" => spaceObj (G := G) ℂ Z
local notation "H₀" => c.E.hilbert.V
local notation "H₁" => C₀(Z, H₀)
local notation "D₀" => C₀(Z, P.obj.alg.carrier)

def tensorWithFunctions : ((Obj.unit : Obj.{u} ℂ G).tensor Dz).Cycle (P.obj.tensor Dz) :=
  tensorObjCycle Dz c

def tensorVector (x : H₀) (f : C₀(Z, ℂ)) :
    (tensorWithFunctions (Z := Z) P c).E.hilbert.V :=
  TensorModel.tensorTmul c (External.Linking.operatorEmbedding
    (N := (Dz).alg.carrier) c.E.hilbert) (Dz).alg.action
    (External.Linking.equivariantEmbedding (N := (Dz).alg.carrier) c.E) x f

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem dense_tensorVector : Dense (Submodule.span ℂ
    (range fun p : H₀ × C₀(Z, ℂ) => tensorVector P c p.1 p.2) :
      Set (tensorWithFunctions (Z := Z) P c).E.hilbert.V) :=
  TensorModel.tensorTmul_dense c (External.Linking.operatorEmbedding
    (N := (Dz).alg.carrier) c.E.hilbert) (Dz).alg.action
    (External.Linking.equivariantEmbedding (N := (Dz).alg.carrier) c.E)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
include hess in
theorem tensor_representation_unit (a f : C₀(Z, ℂ)) (x : H₀) :
    (tensorWithFunctions (Z := Z) P c).representation
        ((Obj.unitTensorIn (Dz)).toHom a) (tensorVector P c x f) =
      tensorVector P c x (a * f) := by
  have h := TensorModel.tensorCycle_rep_tmul c (External.Linking.operatorEmbedding
    (N := (Dz).alg.carrier) c.E.hilbert) (Dz).alg.action
    (External.Linking.equivariantEmbedding (N := (Dz).alg.carrier) c.E)
    (unitOne : (Obj.unit : Obj.{u} ℂ G).alg.carrier)
    (show (Dz).alg.carrier from a) (show (Dz).alg.carrier from f) x
  exact h.trans (congrArg (fun w => tensorVector (Z := Z) P c w (a * f))
    (DFunLike.congr_fun (representation_one c hess) x))

def productHom : EquivHom (P.obj.tensor Dz) (sectionObj (Y := Z) P.obj) :=
  (tensorFlipHom P.obj (Dz)).comp (sectionHom Z P.obj)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem productHom_elementary (b : P.obj.alg.carrier) (f : C₀(Z, ℂ)) (y : Z) :
    (show D₀ from (productHom (Z := Z) P).toHom (shrinkUp (minimalElementary b f))) y =
      f y • b := by
  have h : (tensorFlipHom P.obj (Dz)).toHom (shrinkUp (minimalElementary b f)) =
      shrinkUp (minimalElementary f b) := by
    change shrinkEquiv.symm (flipMinimal (shrinkEquiv (shrinkEquiv.symm
      (minimalElementary b f)))) = _
    rw [Equiv.apply_symm_apply, flipMinimal_elementary]
    rfl
  change sectionTensor Z P.obj ((tensorFlipHom P.obj (Dz)).toHom
    (shrinkUp (minimalElementary b f))) y = f y • b
  rw [h]
  exact sectionTensor_elementary Z P.obj f b y

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem tensor_pair (x x' : H₀) (f f' : C₀(Z, ℂ)) :
    (baseModule (Z := Z) P c).inner (Suspension.weighted f x) (Suspension.weighted f' x') =
      (show D₀ from (productHom (Z := Z) P).toHom
        ((tensorWithFunctions (Z := Z) P c).E.hilbert.inner (tensorVector P c x f)
          (tensorVector P c x' f'))) := by
  have h : (tensorWithFunctions (Z := Z) P c).E.hilbert.inner (tensorVector P c x f)
      (tensorVector P c x' f') =
      shrinkUp (minimalElementary (c.E.hilbert.inner x x') (star f * f')) :=
    TensorModel.tensorCycle_inner_tmul c (External.Linking.operatorEmbedding
      (N := (Dz).alg.carrier) c.E.hilbert) (Dz).alg.action
      (External.Linking.equivariantEmbedding (N := (Dz).alg.carrier) c.E) x x' f f'
  rw [h]
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  refine Eq.trans ?_ (productHom_elementary P (c.E.hilbert.inner x x') (star f * f') y).symm
  change c.E.hilbert.inner (f y • x) (f' y • x') =
    (star (f y) * f' y) • c.E.hilbert.inner x x'
  rw [c.E.hilbert.inner_smul_left, c.E.hilbert.inner_smul, smul_smul]

def sectionLift : (tensorWithFunctions (Z := Z) P c).E.hilbert.V →L[ℂ] H₁ :=
  External.spanningMap (tensorWithFunctions (Z := Z) P c).E.hilbert
    (baseModule (Z := Z) P c)
    (fun p : H₀ × C₀(Z, ℂ) => tensorVector P c p.1 p.2)
    fun p => Suspension.weighted p.2 p.1

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem sectionLift_vector (x : H₀) (f : C₀(Z, ℂ)) :
    sectionLift P c (tensorVector P c x f) = Suspension.weighted f x :=
  External.spanningMap_apply (tensorWithFunctions (Z := Z) P c).E.hilbert
    (baseModule (Z := Z) P c) (productHom (Z := Z) P).toHom
    (fun p : H₀ × C₀(Z, ℂ) => tensorVector P c p.1 p.2)
    (fun p => Suspension.weighted p.2 p.1) (dense_tensorVector P c)
    (fun p q => tensor_pair P c p.1 q.1 p.2 q.2) (x, f)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem sectionLift_inner (x y : (tensorWithFunctions (Z := Z) P c).E.hilbert.V) :
    (baseModule (Z := Z) P c).inner (sectionLift P c x) (sectionLift P c y) =
      (show D₀ from (productHom (Z := Z) P).toHom
        ((tensorWithFunctions (Z := Z) P c).E.hilbert.inner x y)) :=
  External.spanningMap_inner (tensorWithFunctions (Z := Z) P c).E.hilbert
    (baseModule (Z := Z) P c) (productHom (Z := Z) P).toHom
    (fun p : H₀ × C₀(Z, ℂ) => tensorVector P c p.1 p.2)
    (fun p => Suspension.weighted p.2 p.1) (dense_tensorVector P c)
    (fun p q => tensor_pair P c p.1 q.1 p.2 q.2) x y

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem clm_eq_on_tensorVector {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (F F' : (tensorWithFunctions (Z := Z) P c).E.hilbert.V →L[ℂ] M)
    (h : ∀ x f, F (tensorVector P c x f) = F' (tensorVector P c x f)) : F = F' := by
  refine ContinuousLinearMap.ext_on (dense_tensorVector P c) ?_
  rintro _ ⟨⟨x, f⟩, rfl⟩
  exact h x f

def pulledTensor : (Dz).Cycle (P.obj.tensor Dz) :=
  (tensorWithFunctions (Z := Z) P c).homPullback (Obj.unitTensorIn (Dz)).toHom
    (Obj.unitTensorIn (Dz)).norm_le (Obj.unitTensorIn (Dz)).equivariant

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
include hess in
theorem essential_pulledTensor : Essential (pulledTensor (Z := Z) P c) := by
  refine (dense_tensorVector (Z := Z) P c).mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨x, f⟩, rfl⟩
  let r : ℝ := ‖f‖ + 1
  have hr : 0 < r := by positivity
  obtain ⟨h₁, h₂, he, -⟩ := exists_factor (((r⁻¹ : ℝ) : ℂ) • f) (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_one₀ hr]
    exact le_add_of_nonneg_right zero_le_one)
  have hf : f = (((r : ℝ) : ℂ) • h₁) * h₂ := by
    rw [smul_mul_assoc, ← he, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
      Complex.ofReal_one, one_smul]
  refine Submodule.subset_span ⟨((((r : ℝ) : ℂ) • h₁), tensorVector P c x h₂), ?_⟩
  change (tensorWithFunctions (Z := Z) P c).representation
    ((Obj.unitTensorIn (Dz)).toHom (((r : ℝ) : ℂ) • h₁)) (tensorVector P c x h₂) = _
  rw [tensor_representation_unit P c hess, ← hf]

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
include hess in
theorem essential_tensorWithFunctions : Essential (tensorWithFunctions (Z := Z) P c) := by
  refine (essential_pulledTensor (Z := Z) P c hess).mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨a, x⟩, rfl⟩
  exact Submodule.subset_span ⟨((Obj.unitTensorIn (Dz)).toHom a, x), rfl⟩

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
include hsa in
theorem star_tensorOperator :
    star (tensorWithFunctions (Z := Z) P c).operator =
      (tensorWithFunctions (Z := Z) P c).operator :=
  TensorModel.tensorCycle_star_operator c (External.Linking.operatorEmbedding
    (N := (Dz).alg.carrier) c.E.hilbert) (Dz).alg.action
    (External.Linking.equivariantEmbedding (N := (Dz).alg.carrier) c.E) hsa

omit [T2Space G] in
theorem isAdjoint_constantField :
    (liftModule (Z := Z) c).hilbert.IsAdjoint (constantCycle μ P c κ hess hsa).operator.val
      (constantCycle μ P c κ hess hsa).operator.val := fun x z => by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  have h : c.E.hilbert.IsAdjoint c.operator.val c.operator.val := by
    have h := c.E.hilbert.isAdjoint_star c.operator
    rwa [hsa] at h
  exact (congrArg (fun w => c.E.hilbert.inner w ((show H₁ from z) y))
    (constantField_apply μ P c κ hess hsa x y)).trans ((h _ _).trans
      (congrArg (c.E.hilbert.inner ((show H₁ from x) y))
        (constantField_apply μ P c κ hess hsa z y).symm))

omit [T2Space G] in
theorem star_constantOperator :
    star (constantCycle μ P c κ hess hsa).operator =
      (constantCycle μ P c κ hess hsa).operator :=
  Subtype.ext (((liftModule (Z := Z) c).hilbert.isAdjoint_star _).unique
    (isAdjoint_constantField μ P c κ hess hsa))

def productPairing : (tensorWithFunctions (Z := Z) P c).E.hilbert.V →L[ℂ] D₀ →L[ℂ] H₁ :=
  (baseModule (Z := Z) P c).right.flip.comp (sectionLift P c)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem productPairing_apply (x : (tensorWithFunctions (Z := Z) P c).E.hilbert.V) (b : D₀) :
    productPairing P c x b = (baseModule (Z := Z) P c).right b (sectionLift P c x) := rfl

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [ProperSMul G S] in
theorem dense_productPairing (w : H₁) : w ∈ closure (Submodule.span ℂ (range fun p :
    (tensorWithFunctions (Z := Z) P c).E.hilbert.V × D₀ => productPairing P c p.1 p.2) :
      Set H₁) := by
  let : PartialOrder D₀ := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D₀ := CStarAlgebra.spectralOrderedRing _
  let T : Submodule ℂ H₁ := (Submodule.span ℂ (range fun p :
    (tensorWithFunctions (Z := Z) P c).E.hilbert.V × D₀ =>
      productPairing P c p.1 p.2)).topologicalClosure
  have hw (f : C₀(Z, ℂ)) (x : H₀) : Suspension.weighted f x ∈ T := by
    have h := (baseModule (Z := Z) P c).mem_closure_right_range (Suspension.weighted f x)
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) h
    rintro _ ⟨b, rfl⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨(tensorVector P c x f, b), ?_⟩)
    change (baseModule (Z := Z) P c).right b (sectionLift P c (tensorVector P c x f)) = _
    rw [sectionLift_vector]
  have hT : w ∈ T := by
    have h := Suspension.dense_weighted (𝕜 := ℂ) (Y := Z) (V := H₀) dense_univ w
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) h
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, -, f, f', rfl⟩
    exact hw _ _
  exact hT

def tensorComparison : PushComparison (pulledTensor (Z := Z) P c)
    (constantCycle μ P c κ hess hsa) (productHom (Z := Z) P) where
  T := productPairing (Z := Z) P c
  inner x y d d' := by
    let b : D₀ := d
    let b' : D₀ := d'
    change (baseModule (Z := Z) P c).inner
        ((baseModule (Z := Z) P c).right b (sectionLift P c x))
        ((baseModule (Z := Z) P c).right b' (sectionLift P c y)) =
      star b * ((show D₀ from (productHom (Z := Z) P).toHom
        ((tensorWithFunctions (Z := Z) P c).E.hilbert.inner x y)) * b')
    rw [(baseModule (Z := Z) P c).inner_right,
      ← (baseModule (Z := Z) P c).inner_star (sectionLift P c y)
        ((baseModule (Z := Z) P c).right b (sectionLift P c x)),
      (baseModule (Z := Z) P c).inner_right, star_mul,
      (baseModule (Z := Z) P c).inner_star]
    exact (congrArg (fun w => star b * w * b') (sectionLift_inner P c x y)).trans
      (mul_assoc _ _ _)
  rep a x d := by
    let b : D₀ := d
    let a' : C₀(Z, ℂ) := a
    have h : sectionLift P c ((pulledTensor (Z := Z) P c).representation a x) =
        (show H₁ →L[ℂ] H₁ from liftRepresentation c a) (sectionLift P c x) := by
      have h1 : (sectionLift P c).comp ((pulledTensor (Z := Z) P c).representation a) =
          (show H₁ →L[ℂ] H₁ from liftRepresentation c a).comp (sectionLift P c) := by
        refine clm_eq_on_tensorVector P c _ _ fun x f => ?_
        change sectionLift P c ((tensorWithFunctions (Z := Z) P c).representation
            ((Obj.unitTensorIn (Dz)).toHom a') (tensorVector P c x f)) =
          (show H₁ →L[ℂ] H₁ from liftRepresentation c a)
            (sectionLift P c (tensorVector P c x f))
        rw [tensor_representation_unit P c hess, sectionLift_vector, sectionLift_vector]
        refine ZeroAtInftyContinuousMap.ext fun y => ?_
        change (a' y * f y) • x = a' y • f y • x
        rw [mul_smul]
      exact DFunLike.congr_fun h1 x
    change (show H₁ →L[ℂ] H₁ from liftRepresentation c a)
        ((baseModule (Z := Z) P c).right b (sectionLift P c x)) =
      (baseModule (Z := Z) P c).right b
        (sectionLift P c ((pulledTensor (Z := Z) P c).representation a x))
    rw [h]
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change a' y • c.E.hilbert.right (b y) (sectionLift P c x y) =
      c.E.hilbert.right (b y) (a' y • sectionLift P c x y)
    rw [map_smul]
  grading x d := by
    let b : D₀ := d
    have h : sectionLift P c ((pulledTensor (Z := Z) P c).grading.val x) =
        (liftGrading (Z := Z) c).val (sectionLift P c x) := by
      have h1 : (sectionLift P c).comp (pulledTensor (Z := Z) P c).grading.val =
          (show H₁ →L[ℂ] H₁ from (liftGrading (Z := Z) c).val).comp (sectionLift P c) := by
        refine clm_eq_on_tensorVector P c _ _ fun x f => ?_
        have hg : (pulledTensor (Z := Z) P c).grading.val (tensorVector P c x f) =
            tensorVector P c (c.grading.val x) f :=
          TensorModel.tensorCycle_grading_tmul c (External.Linking.operatorEmbedding
            (N := (Dz).alg.carrier) c.E.hilbert) (Dz).alg.action
            (External.Linking.equivariantEmbedding (N := (Dz).alg.carrier) c.E) x f
        change sectionLift P c ((pulledTensor (Z := Z) P c).grading.val (tensorVector P c x f)) =
          (show H₁ →L[ℂ] H₁ from (liftGrading (Z := Z) c).val)
            (sectionLift P c (tensorVector P c x f))
        rw [hg, sectionLift_vector, sectionLift_vector]
        refine ZeroAtInftyContinuousMap.ext fun y => ?_
        change f y • c.grading.val x = c.grading.val (f y • x)
        rw [map_smul]
      exact DFunLike.congr_fun h1 x
    change (show H₁ →L[ℂ] H₁ from (liftGrading (Z := Z) c).val)
        ((baseModule (Z := Z) P c).right b (sectionLift P c x)) =
      (baseModule (Z := Z) P c).right b
        (sectionLift P c ((pulledTensor (Z := Z) P c).grading.val x))
    rw [h]
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change c.grading.val (c.E.hilbert.right (b y) (sectionLift P c x y)) =
      c.E.hilbert.right (b y) (c.grading.val (sectionLift P c x y))
    exact (c.E.hilbert.isAdjoint_star c.grading).rightLinear (sectionLift P c x y) (b y)
  act g x d := by
    let b : D₀ := d
    have h : sectionLift P c ((pulledTensor (Z := Z) P c).E.act g x) =
        sectionModuleMap c.E g (sectionLift P c x) := by
      let L : (tensorWithFunctions (Z := Z) P c).E.hilbert.V →L[ℂ] H₁ :=
        (sectionLift P c).comp
          ((tensorWithFunctions (Z := Z) P c).E.act g).toLinearIsometry.toContinuousLinearMap
      let R : (tensorWithFunctions (Z := Z) P c).E.hilbert.V →L[ℂ] H₁ :=
        (sectionModuleEquiv (Y := Z) c.E g).toLinearIsometry.toContinuousLinearMap.comp
          (sectionLift P c)
      have h1 : L = R := by
        refine clm_eq_on_tensorVector P c _ _ fun x f => ?_
        have hg : (tensorWithFunctions (Z := Z) P c).E.act g (tensorVector P c x f) =
            tensorVector P c (c.E.act g x)
              (show C₀(Z, ℂ) from (Dz).alg.action g (show (Dz).alg.carrier from f)) :=
          TensorModel.tensorCycle_action_tmul c (External.Linking.operatorEmbedding
            (N := (Dz).alg.carrier) c.E.hilbert) (Dz).alg.action
            (External.Linking.equivariantEmbedding (N := (Dz).alg.carrier) c.E) g x f
        change sectionLift P c ((tensorWithFunctions (Z := Z) P c).E.act g
            (tensorVector P c x f)) =
          sectionModuleMap c.E g (sectionLift P c (tensorVector P c x f))
        rw [hg, sectionLift_vector, sectionLift_vector]
        refine ZeroAtInftyContinuousMap.ext fun y => ?_
        exact (map_smul (c.E.act g) _ x).symm
      exact DFunLike.congr_fun h1 x
    change sectionModuleMap c.E g
        ((baseModule (Z := Z) P c).right b (sectionLift P c x)) =
      (baseModule (Z := Z) P c).right (sectionAction (Y := Z) P.obj g b)
        (sectionLift P c ((pulledTensor (Z := Z) P c).E.act g x))
    rw [h]
    exact (sectionModule (Y := Z) c.E).act_right g (sectionLift P c x) b
  operator x d := by
    let b : D₀ := d
    have h : sectionLift P c ((pulledTensor (Z := Z) P c).operator.val x) =
        constantField μ P c κ hess hsa (sectionLift P c x) := by
      have h1 : (sectionLift P c).comp (pulledTensor (Z := Z) P c).operator.val =
          (constantField μ P c κ hess hsa).comp (sectionLift P c) := by
        refine clm_eq_on_tensorVector P c _ _ fun x f => ?_
        have hg : (pulledTensor (Z := Z) P c).operator.val (tensorVector P c x f) =
            tensorVector P c (c.operator.val x) f :=
          TensorModel.tensorCycle_operator_tmul c (External.Linking.operatorEmbedding
            (N := (Dz).alg.carrier) c.E.hilbert) (Dz).alg.action
            (External.Linking.equivariantEmbedding (N := (Dz).alg.carrier) c.E) x f
        change sectionLift P c ((pulledTensor (Z := Z) P c).operator.val (tensorVector P c x f)) =
          constantField μ P c κ hess hsa (sectionLift P c (tensorVector P c x f))
        rw [hg, sectionLift_vector, sectionLift_vector]
        refine ZeroAtInftyContinuousMap.ext fun y => ?_
        rw [constantField_apply]
        change f y • c.operator.val x = c.operator.val (f y • x)
        rw [map_smul]
      exact DFunLike.congr_fun h1 x
    change constantField μ P c κ hess hsa
        ((baseModule (Z := Z) P c).right b (sectionLift P c x)) =
      (baseModule (Z := Z) P c).right b
        (sectionLift P c ((pulledTensor (Z := Z) P c).operator.val x))
    rw [h]
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change constantField μ P c κ hess hsa
        ((baseModule (Z := Z) P c).right b (sectionLift P c x)) y =
      c.E.hilbert.right (b y) (constantField μ P c κ hess hsa (sectionLift P c x) y)
    rw [constantField_apply, constantField_apply]
    change c.operator.val (c.E.hilbert.right (b y) (sectionLift P c x y)) = _
    exact (c.E.hilbert.isAdjoint_star c.operator).rightLinear (sectionLift P c x y) (b y)
  rep_mem a v := dense_productPairing P c
    ((constantCycle μ P c κ hess hsa).representation a v)

include hess hsa in
theorem cls_liftClass :
    cls (liftClass μ c κ hess hsa) =
      CategoryStruct.comp (ofHom (Obj.unitTensorIn (Dz)))
        (CategoryStruct.comp (tensorClassMap (Dz) (cls c))
          (ofHom (productHom (Z := Z) P))) := by
  rw [cls_constantCycle μ P c κ hess hsa, tensorClassMap_cls]
  obtain ⟨d, hd, ⟨w⟩⟩ := exists_push (pulledTensor (Z := Z) P c)
    (star_tensorOperator P c hsa) (productHom (Z := Z) P)
  rw [(tensorComparison μ P c κ hess hsa).class_eq w (essential_pulledTensor P c hess)
    (star_tensorOperator P c hsa) (star_constantOperator μ P c κ hess hsa) (fun a => ?_), hd,
    ← Category.assoc]
  · congr 1
    exact (ofHom_comp_cls_pullback (Obj.unitTensorIn (Dz)) (tensorWithFunctions (Z := Z) P c)
      (star_tensorOperator P c hsa) (essential_tensorWithFunctions P c hess)).symm
  · refine ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => ?_
    let a' : C₀(Z, ℂ) := a
    let v' : H₁ := v
    change constantField μ P c κ hess hsa
        ((show H₁ →L[ℂ] H₁ from liftRepresentation c a) v') y =
      a' y • constantField μ P c κ hess hsa v' y
    rw [constantField_apply, constantField_apply]
    change c.operator.val (a' y • v' y) = a' y • c.operator.val (v' y)
    rw [map_smul]

end Bost.Criterion.GammaLift
