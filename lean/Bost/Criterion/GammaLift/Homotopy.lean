module

public import Bost.Criterion.GammaLift.Push
public import Bost.Criterion.GammaLift.Fiber
public import Bost.Criterion.Haar.StageMap
public import Bost.KK.Group.Section
public import Bost.LocallyCompact.KasparovLeftCoefficientFunctor
public import Bost.Analytic.KasparovPathPointwiseOrder

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty unitInterval

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Criterion.Haar.Top
  Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj)
  (κ : Weight (Y := Z) μ) (hess : Essential c) (hsa : star c.operator = c.operator)
  (hn : ‖c.operator‖ ≤ 1) (W : CocompactSubspace G (Z × P.space))
  (hW : ∀ (y : Z) (h : C₀(P.space, ℂ)), FiberVanishes P W y h →
    (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0)

local notation "H₀" => c.E.hilbert.V
local notation "H₁" => C₀(Z, H₀)
local notation "D₀" => C₀(Z, P.obj.alg.carrier)

instance sectionCarrier_cstar : Fact (IsCStar ℂ C₀(Z, P.obj.alg.carrier)) :=
  ⟨(sectionObj (Y := Z) P.obj).admissible.2.1⟩

abbrev baseModule : HilbertModule ℂ C₀(Z, P.obj.alg.carrier) :=
  Suspension.c0Module P.obj.admissible.2.1 c.E.hilbert Z

abbrev baseSections : HilbertModule ℂ C(I, C₀(Z, P.obj.alg.carrier)) :=
  Group.sectionModule (baseModule (Z := Z) P c) (J := I)

def firstProjection : StageMap (G := G) W Z where
  map := ⟨fun x => (x : Z × P.space).1, continuous_fst.comp continuous_subtype_val⟩
  equivariant _ _ := rfl

def pathVectors : Submodule ℂ C(I, H₁) :=
  (supportedVectors P W c.E).comap (ContinuousMap.evalCLM ℂ (M := H₁) (0 : I)).toLinearMap

def pathSubmodule : CoeffSubmodule (baseSections (Z := Z) P c) C(I, D₀) where
  coeff := NonUnitalStarAlgHom.id ℂ _
  norm_coeff _ := rfl
  vectors := pathVectors P c W
  closed := (isClosed_supportedVectors P W c.E).preimage
    (ContinuousMap.evalCLM ℂ (M := H₁) (0 : I)).continuous
  right_mem f x hx := right_mem_supportedVectors P W c.E (f 0) (x 0) hx
  inner_mem _ _ _ _ := ⟨_, rfl⟩
  positive x _ := (baseSections (Z := Z) P c).inner_positive x

local instance baseSections_starRing : StarRing (baseSections (Z := Z) P c).adjointable :=
  Suspension.adjointableStarRing _

def constantPath (T : (baseModule (Z := Z) P c).adjointable) : (baseSections (Z := Z) P c).adjointable :=
  Group.sectionAdjointable (baseModule (Z := Z) P c) (ContinuousMap.const I T)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [ProperSMul G S] in
theorem constantPath_apply (T : (baseModule (Z := Z) P c).adjointable) (x : C(I, H₁)) (t : I) :
    (show C(I, H₁) from (constantPath P c T).val x) t = T.val (x t) := rfl

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [ProperSMul G S] in
theorem constantPath_star (T : (baseModule (Z := Z) P c).adjointable) (h : star T = T) :
    star (constantPath P c (Z := Z) T) = constantPath P c T := by
  refine Subtype.ext (((baseSections (Z := Z) P c).isAdjoint_star _).unique fun x y => ContinuousMap.ext fun t => ?_)
  have h1 := (baseModule (Z := Z) P c).isAdjoint_star T
  rw [h] at h1
  exact h1 _ _

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [ProperSMul G S] in
theorem constantPath_mem (T : (baseModule (Z := Z) P c).adjointable)
    (h : ∀ v ∈ supportedVectors P W c.E, T.val v ∈ supportedVectors P W c.E) :
    ∀ x ∈ (pathSubmodule P c W).vectors,
      (constantPath P c T).val x ∈ (pathSubmodule P c W).vectors :=
  fun _ hx => h _ hx

def pathOperator (T : (baseModule (Z := Z) P c).adjointable)
    (h : ∀ v ∈ supportedVectors P W c.E, T.val v ∈ supportedVectors P W c.E) :
    (pathSubmodule P c W).module.V →L[ℂ] (pathSubmodule P c W).module.V :=
  (pathSubmodule P c W).restrictCLM (constantPath P c T).val (constantPath_mem P c W T h)

def pathAdjointable (T : (baseModule (Z := Z) P c).adjointable) (hT : star T = T)
    (h : ∀ v ∈ supportedVectors P W c.E, T.val v ∈ supportedVectors P W c.E) :
    (pathSubmodule P c W).module.adjointable :=
  ⟨pathOperator P c W T h, pathOperator P c W T h,
    (pathSubmodule P c W).isAdjoint_restrictCLM (by
      have h1 := (baseSections (Z := Z) P c).isAdjoint_star (constantPath P c T)
      rwa [constantPath_star P c T hT] at h1) _ _⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ProperSMul G S] in
theorem grading_preserves : ∀ v ∈ supportedVectors P W c.E,
    (liftGrading (Z := Z) c).val v ∈ supportedVectors P W c.E :=
  fun v hv => grading_mem P c W (sectionSubmodule P W c.E) rfl v hv

omit [T2Space G] in
theorem sharp_preserves : ∀ v ∈ supportedVectors P W c.E,
    (sharpClass μ c κ hess hsa hn).operator.val v ∈ supportedVectors P W c.E :=
  fun v hv => operator_mem μ P c κ hess hsa hn W (sectionSubmodule P W c.E) rfl v hv

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [ProperSMul G S] in
theorem representation_preserves (a : C₀(Z, ℂ)) : ∀ v ∈ supportedVectors P W c.E,
    (show H₁ →L[ℂ] H₁ from liftRepresentation c a) v ∈ supportedVectors P W c.E := by
  intro v hv y h hh
  change c.E.hilbert.right (P.centerHom h) (a y • v y) = 0
  rw [map_smul, hv y h hh, smul_zero]

def pathRepresentation : C₀(Z, ℂ) →ₙₐ[ℂ]
    ((pathSubmodule P c W).module.V →L[ℂ] (pathSubmodule P c W).module.V) where
  toFun a := (pathSubmodule P c W).restrictCLM
    (Group.sectionOperator (baseModule (Z := Z) P c) (ContinuousMap.const I
      (show H₁ →L[ℂ] H₁ from liftRepresentation c a)))
    fun _ hx => representation_preserves P c W a _ hx
  map_smul' r a := ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_smul (liftRepresentation c) r a) (x.1 t))
  map_zero' := ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_zero (liftRepresentation c (Z := Z))) (x.1 t))
  map_add' a b := ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_add (liftRepresentation c) a b) (x.1 t))
  map_mul' a b := ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext fun t =>
    DFunLike.congr_fun (map_mul (liftRepresentation c) a b) (x.1 t))

def pathAct (g : G) : (pathSubmodule P c W).module.V ≃ₗᵢ[ℂ] (pathSubmodule P c W).module.V where
  toFun x := ⟨(Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act g x.1,
    supportedVectors_act P W c.E g _ x.2⟩
  invFun x := ⟨(Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act g⁻¹ x.1,
    supportedVectors_act P W c.E g⁻¹ _ x.2⟩
  left_inv x := Subtype.ext (by
    have h := (Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act_inv g⁻¹ x.1
    rw [inv_inv] at h
    exact h)
  right_inv x := Subtype.ext
    ((Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act_inv g x.1)
  map_add' x y := Subtype.ext
    (((Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act g).map_add x.1 y.1)
  map_smul' r x := Subtype.ext
    (((Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act g).map_smul r x.1)
  norm_map' x :=
    ((Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act g).norm_map x.1

def pathModule : EquivariantHilbertModule
    (Bost.Analytic.sectionAction (J := I) (sectionAction (Y := Z) P.obj)) where
  hilbert := (pathSubmodule P c W).module
  act := pathAct P c W
  act_one x := Subtype.ext
    ((Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act_one x.1)
  act_mul g h x := Subtype.ext
    ((Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act_mul g h x.1)
  act_right g x b := Subtype.ext
    ((Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act_right g x.1 b)
  act_inner g x y := (pathSubmodule P c W).coeff_injective (by
    change (pathSubmodule P c W).coeff ((pathSubmodule P c W).pair (pathAct P c W g x)
        (pathAct P c W g y)) =
      Bost.Analytic.sectionAction (J := I) (sectionAction P.obj) g ((pathSubmodule P c W).pair x y)
    have h1 := (pathSubmodule P c W).coeff_pair (pathAct P c W g x) (pathAct P c W g y)
    have h2 := (pathSubmodule P c W).coeff_pair x y
    refine h1.trans (Eq.trans ?_ (congrArg (Bost.Analytic.sectionAction (J := I)
      (sectionAction P.obj) g) h2).symm)
    exact (Group.sectionEquivariantModule (liftModule (Z := Z) c) (J := I)).act_inner g x.1 y.1)

omit [T2Space G] in
include hW in
theorem path_compact_selfAdjoint (a : C₀(Z, ℂ)) (ha : star a = a) :
    ((pathOperator P c W _ (sharp_preserves μ P c κ hess hsa hn W)) *
        (pathOperator P c W _ (sharp_preserves μ P c κ hess hsa hn W)) - 1) *
      pathRepresentation P c W a ∈ (pathSubmodule P c W).module.compactOperators := by
  let F : (baseModule (Z := Z) P c).adjointable := (sharpClass μ c κ hess hsa hn).operator
  let R : (baseModule (Z := Z) P c).adjointable := ⟨liftRepresentation c a, liftRepresentation c (star a),
    (liftCycle μ c κ hess hsa).representation_star a⟩
  let T : (baseModule (Z := Z) P c).adjointable := (F * F - 1) * R
  have hF : star F = F := Subtype.ext (((baseModule (Z := Z) P c).isAdjoint_star F).unique
    (isAdjoint_sharpOperator μ P c κ hess hsa hn))
  have hR : star R = R := by
    refine Subtype.ext (((baseModule (Z := Z) P c).isAdjoint_star R).unique ?_)
    have h := (liftCycle μ c κ hess hsa).representation_star a
    rw [show star (show (spaceObj ℂ Z).alg.carrier from a) = a from ha] at h
    exact h
  have hc : Commute F R := by
    refine Subtype.ext (ContinuousLinearMap.ext fun v =>
      ZeroAtInftyContinuousMap.ext fun y => ?_)
    change sharpField μ P c κ hess hsa hn (show H₁ from R.val v) y =
      a y • sharpField μ P c κ hess hsa hn v y
    rw [sharpField_apply, sharpField_apply]
    change (sharp μ c κ hess hsa y).val (a y • v y) = a y • (sharp μ c κ hess hsa y).val (v y)
    rw [map_smul]
  have hc2 : Commute (F * F - 1) R := (Commute.mul_left hc hc).sub_left (Commute.one_left R)
  have hT : star T = T := by
    change star ((F * F - 1) * R) = (F * F - 1) * R
    rw [star_mul, star_sub, star_mul, star_one, hF, hR]
    exact hc2.eq.symm
  have hTK : T.val ∈ (baseModule (Z := Z) P c).compactOperators :=
    (sharpClass μ c κ hess hsa hn).compact_square a
  have hTN (v : H₁) : (show H₁ from T.val v) ∈ supportedVectors P W c.E := by
    intro y h hh
    change (central P c.E.hilbert h).val
      (sharpField μ P c κ hess hsa hn (sharpField μ P c κ hess hsa hn
          (show H₁ from R.val v)) y - (show H₁ from R.val v) y) = 0
    rw [sharpField_apply, sharpField_apply]
    have h0 := hW y h hh
    have h1 : central P c.E.hilbert h *
        (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) = 0 := by
      rw [central_commute]
      exact h0
    exact DFunLike.congr_fun (congrArg Subtype.val h1) ((show H₁ from R.val v) y)
  have hTp : ∀ x : C(I, H₁), (show C(I, H₁) from (constantPath P c T).val x) ∈
      (pathSubmodule P c W).vectors := fun x => hTN (x 0)
  have hK : (constantPath P c T).val ∈ (baseSections (Z := Z) P c).compactOperators :=
    Group.sectionOperator_mem_compact (baseModule (Z := Z) P c) (ContinuousMap.const I T.val) fun _ => hTK
  have h := (pathSubmodule P c W).restrictCLM_mem_compact (constantPath P c T)
    (constantPath_star P c T hT) hTp hK
  refine Eq.subst (motive := fun X => X ∈ (pathSubmodule P c W).module.compactOperators) ?_ h
  exact ContinuousLinearMap.ext fun x => rfl

omit [T2Space G] in
include hW in
theorem path_compact_square (a : C₀(Z, ℂ)) :
    ((pathOperator P c W _ (sharp_preserves μ P c κ hess hsa hn W)) *
        (pathOperator P c W _ (sharp_preserves μ P c κ hess hsa hn W)) - 1) *
      pathRepresentation P c W a ∈ (pathSubmodule P c W).module.compactOperators := by
  obtain ⟨b, hb, d, hd, ha⟩ : ∃ b : C₀(Z, ℂ), star b = b ∧ ∃ d : C₀(Z, ℂ), star d = d ∧
      a = b + Complex.I • d := by
    refine ⟨(2 : ℂ)⁻¹ • (a + star a), ?_, (-Complex.I * (2 : ℂ)⁻¹) • (a - star a), ?_, ?_⟩
    · rw [star_smul, star_add, star_star, add_comm, star_inv₀, star_ofNat]
    · refine ZeroAtInftyContinuousMap.ext fun x => ?_
      change starRingEnd ℂ ((-Complex.I * (2 : ℂ)⁻¹) * (a x - starRingEnd ℂ (a x))) =
        (-Complex.I * (2 : ℂ)⁻¹) * (a x - starRingEnd ℂ (a x))
      rw [map_mul, map_mul, map_neg, Complex.conj_I, map_inv₀, map_sub, Complex.conj_conj,
        map_ofNat]
      ring
    · refine ZeroAtInftyContinuousMap.ext fun x => ?_
      change a x = (2 : ℂ)⁻¹ * (a x + star (a x)) +
        Complex.I * ((-Complex.I * (2 : ℂ)⁻¹) * (a x - star (a x)))
      have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      rw [← mul_assoc, ← mul_assoc, hI]
      ring
  rw [ha, map_add, map_smul, mul_add, mul_smul_comm]
  exact add_mem (path_compact_selfAdjoint μ P c κ hess hsa hn W hW b hb)
    ((pathSubmodule P c W).module.compactOperators.smul_mem _
      (path_compact_selfAdjoint μ P c κ hess hsa hn W hW d hd))

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [ProperSMul G S] in
theorem separableSpace_path :
    TopologicalSpace.SeparableSpace (pathSubmodule P c W).module.V := by
  have := P.obj.admissible.2.2
  have : TopologicalSpace.SeparableSpace H₀ :=
    c.E.hilbert.separableSpace_of_countablyGenerated c.countablyGenerated
  have := UniformSpace.secondCountable_of_separable H₀
  change TopologicalSpace.SeparableSpace (pathVectors P c W)
  infer_instance

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [ProperSMul G S] in
theorem countablyGenerated_path : (pathSubmodule P c W).module.CountablyGenerated := by
  let : PartialOrder D₀ := CStarAlgebra.spectralOrder _
  let : StarOrderedRing D₀ := CStarAlgebra.spectralOrderedRing _
  have : StarOrderedRing C(I, D₀) := pathCoefficientsPointwiseStarOrdered
  have := (sectionObj (Y := Z) P.obj).admissible.2.2
  have : TopologicalSpace.SeparableSpace D₀ := this
  have := UniformSpace.secondCountable_of_separable D₀
  have := separableSpace_path P c W
  exact (pathSubmodule P c W).module.countablyGenerated_of_separableSpace

end Bost.Criterion.GammaLift
