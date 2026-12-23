module

public import Bost.Criterion.GammaLift.Homotopy

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure CategoryTheory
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

instance sectionObj_cstar :
    Fact (IsCStar ℂ (sectionObj (Y := Z) P.obj).alg.carrier) :=
  ⟨(sectionObj (Y := Z) P.obj).admissible.2.1⟩

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [ProperSMul G S] in
theorem star_pathAdjointable (T : (baseModule (Z := Z) P c).adjointable) (hT : star T = T)
    (h : ∀ v ∈ supportedVectors P W c.E, T.val v ∈ supportedVectors P W c.E) :
    star (pathAdjointable P c W T hT h) = pathAdjointable P c W T hT h :=
  Subtype.ext (((pathSubmodule P c W).module.isAdjoint_star _).unique
    ((pathSubmodule P c W).isAdjoint_restrictCLM (by
      have h1 := (baseSections (Z := Z) P c).isAdjoint_star (constantPath P c T)
      rwa [constantPath_star P c T hT] at h1) (constantPath_mem P c W T h)
      (constantPath_mem P c W T h)))

def pathGrading : (pathSubmodule P c W).module.adjointable :=
  pathAdjointable P c W (liftGrading c)
    (show star (liftGrading (Z := Z) c) = liftGrading c from
      (liftCycle μ c κ hess hsa).grading_star)
    (grading_preserves P c W)

def pathSharp : (pathSubmodule P c W).module.adjointable :=
  pathAdjointable P c W (sharpClass μ c κ hess hsa hn).operator
    (Subtype.ext (((baseModule (Z := Z) P c).isAdjoint_star _).unique
      (isAdjoint_sharpOperator μ P c κ hess hsa hn)))
    (sharp_preserves μ P c κ hess hsa hn W)

include hW in
def pathCycle : KasparovCycle (spaceObj ℂ Z).alg.action
    (Bost.Analytic.sectionAction (J := I) (sectionAction (Y := Z) P.obj)) where
  E := pathModule P c W
  countablyGenerated := countablyGenerated_path P c W
  grading := pathGrading μ P c κ hess hsa W
  grading_star := star_pathAdjointable P c W _ _ _
  grading_square := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext
    (ContinuousMap.ext fun t => by
      change (liftGrading (Z := Z) c).val ((liftGrading (Z := Z) c).val (x.1 t)) = x.1 t
      exact DFunLike.congr_fun (congrArg Subtype.val
        (liftCycle μ c κ hess hsa).grading_square) (x.1 t)))
  grading_equivariant g := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext
    (ContinuousMap.ext fun t =>
      DFunLike.congr_fun (congrArg Subtype.val
        ((liftCycle μ c κ hess hsa).grading_equivariant g)) (x.1 t)))
  representation := pathRepresentation P c W
  representation_star a x y := (pathSubmodule P c W).coeff_injective (by
    have h1 := (pathSubmodule P c W).coeff_pair (pathRepresentation P c W a x) y
    have h2 := (pathSubmodule P c W).coeff_pair x (pathRepresentation P c W (star a) y)
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine ContinuousMap.ext fun t => ?_
    exact (liftCycle μ c κ hess hsa).representation_star a (x.1 t) (y.1 t))
  representation_bound a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
    change ‖(show C(I, H₁) from (pathRepresentation P c W a x).1)‖ ≤ ‖a‖ * ‖x.1‖
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg _))).mpr fun t => ?_
    change ‖(liftCycle μ c κ hess hsa).representation a (x.1 t)‖ ≤ ‖a‖ * ‖x.1‖
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((liftCycle μ c κ hess hsa).representation_bound a)
      (ContinuousMap.norm_coe_le_norm (show C(I, H₁) from x.1) t) (norm_nonneg _) (norm_nonneg _))
  representation_even a := ContinuousLinearMap.ext fun x => Subtype.ext
    (ContinuousMap.ext fun t =>
      DFunLike.congr_fun ((liftCycle μ c κ hess hsa).representation_even a) (x.1 t))
  representation_equivariant g a := ContinuousLinearMap.ext fun x => Subtype.ext
    (ContinuousMap.ext fun t =>
      DFunLike.congr_fun ((liftCycle μ c κ hess hsa).representation_equivariant g a) (x.1 t))
  operator := pathSharp μ P c κ hess hsa hn W
  operator_odd := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext
    (ContinuousMap.ext fun t =>
      DFunLike.congr_fun (congrArg Subtype.val
        (sharpClass μ c κ hess hsa hn).operator_odd) (x.1 t)))
  compact_commutator a := by
    have h : (pathSharp μ P c κ hess hsa hn W).val * pathRepresentation P c W a -
        pathRepresentation P c W a * (pathSharp μ P c κ hess hsa hn W).val = 0 := by
      refine sub_eq_zero.mpr (ContinuousLinearMap.ext fun x => Subtype.ext
        (ContinuousMap.ext fun t => ?_))
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change sharpField μ P c κ hess hsa hn
          ((liftCycle μ c κ hess hsa).representation a (x.1 t)) y =
        (show C₀(Z, ℂ) from a) y • sharpField μ P c κ hess hsa hn (x.1 t) y
      exact (sharpField_apply μ P c κ hess hsa hn _ y).trans
        ((map_smul (sharp μ c κ hess hsa y).val _ _).trans (congrArg
          ((show C₀(Z, ℂ) from a) y • ·) (sharpField_apply μ P c κ hess hsa hn (x.1 t) y).symm))
    exact Eq.subst (motive := fun X => X ∈ (pathSubmodule P c W).module.compactOperators)
      h.symm (zero_mem _)
  compact_square a := path_compact_square μ P c κ hess hsa hn W hW a
  compact_adjoint a := by
    have h : (star (pathSharp μ P c κ hess hsa hn W)).val =
        (pathSharp μ P c κ hess hsa hn W).val :=
      congrArg Subtype.val (star_pathAdjointable P c W _ _ _)
    have h' : ((pathSharp μ P c κ hess hsa hn W).val -
        (star (pathSharp μ P c κ hess hsa hn W)).val) * pathRepresentation P c W a = 0 :=
      (congrArg (fun T : (pathSubmodule P c W).module.V →L[ℂ] (pathSubmodule P c W).module.V =>
        ((pathSharp μ P c κ hess hsa hn W).val - T) * pathRepresentation P c W a) h).trans
          ((congrArg (· * pathRepresentation P c W a) (sub_self _)).trans (zero_mul _))
    exact Eq.subst (motive := fun X => X ∈ (pathSubmodule P c W).module.compactOperators)
      h'.symm (zero_mem _)
  compact_equivariance g a := by
    let τ : (pathSubmodule P c W).module.V →L[ℂ] (pathSubmodule P c W).module.V :=
      (pathModule P c W).translateMap g (pathSharp μ P c κ hess hsa hn W).val
    have h : τ = (pathSharp μ P c κ hess hsa hn W).val := by
      refine ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext fun t => ?_)
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change c.E.act g (sharpField μ P c κ hess hsa hn
          (sectionModuleMap c.E g⁻¹ (x.1 t)) (g⁻¹ • y)) =
        sharpField μ P c κ hess hsa hn (x.1 t) y
      rw [sharpField_apply, sharpField_apply, ← translate_sharp μ c κ hess hsa g y]
      change c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val
          (c.E.act g⁻¹ ((show H₁ from x.1 t) (g⁻¹⁻¹ • g⁻¹ • y)))) =
        c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val
          (c.E.act g⁻¹ ((show H₁ from x.1 t) y)))
      rw [inv_inv, smul_inv_smul]
    have h' : (τ - (pathSharp μ P c κ hess hsa hn W).val) * pathRepresentation P c W a = 0 :=
      (congrArg (fun T : (pathSubmodule P c W).module.V →L[ℂ] (pathSubmodule P c W).module.V =>
        (T - (pathSharp μ P c κ hess hsa hn W).val) * pathRepresentation P c W a) h).trans
          ((congrArg (· * pathRepresentation P c W a) (sub_self _)).trans (zero_mul _))
    change (τ - (pathSharp μ P c κ hess hsa hn W).val) * pathRepresentation P c W a ∈
      (pathSubmodule P c W).module.compactOperators
    exact Eq.subst (motive := fun X => X ∈ (pathSubmodule P c W).module.compactOperators)
      h'.symm (zero_mem _)

def continuousPathCycle : ContinuousKasparovCycle (spaceObj ℂ Z).alg.action
    (Bost.Analytic.sectionAction (J := I) (sectionAction (Y := Z) P.obj)) where
  toKasparovCycle := pathCycle μ P c κ hess hsa hn W hW
  continuous_domain := (spaceObj ℂ Z).continuous
  continuous_codomain := ⟨fun f => ContinuousMap.continuous_of_continuous_uncurry _ (by
    have h : Continuous fun q : G × C₀(Z, P.obj.alg.carrier) =>
        sectionAction (Y := Z) P.obj q.1 q.2 := by
      refine continuous_prod_of_continuous_lipschitzWith'
        (fun q : G × C₀(Z, P.obj.alg.carrier) => sectionAction (Y := Z) P.obj q.1 q.2) 1
        (fun g => LipschitzWith.of_dist_le_mul fun b b' => ?_) fun b => ?_
      · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub,
          IsometricAction.norm_apply]
      · exact IsometricAction.StronglyContinuous.continuous_orbit b
    exact (h.comp (continuous_fst.prodMk
      ((show C(I, C₀(Z, P.obj.alg.carrier)) from f).continuous.comp continuous_snd)) :))⟩
  continuous_module := by
    have := Group.stronglyContinuous_sectionModule (liftClass μ c κ hess hsa)
    refine ⟨fun x => Continuous.subtype_mk ?_ _⟩
    exact this.continuous_orbit x.1
  continuous_equivariance_defect a := by
    let τ (g : G) : (pathSubmodule P c W).module.V →L[ℂ] (pathSubmodule P c W).module.V :=
      (pathModule P c W).translateMap g (pathSharp μ P c κ hess hsa hn W).val
    have h1 (g : G) : τ g = (pathSharp μ P c κ hess hsa hn W).val := by
      refine ContinuousLinearMap.ext fun x => Subtype.ext (ContinuousMap.ext fun t => ?_)
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      change c.E.act g (sharpField μ P c κ hess hsa hn
          (sectionModuleMap c.E g⁻¹ (x.1 t)) (g⁻¹ • y)) =
        sharpField μ P c κ hess hsa hn (x.1 t) y
      rw [sharpField_apply, sharpField_apply, ← translate_sharp μ c κ hess hsa g y]
      change c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val
          (c.E.act g⁻¹ ((show H₁ from x.1 t) (g⁻¹⁻¹ • g⁻¹ • y)))) =
        c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val
          (c.E.act g⁻¹ ((show H₁ from x.1 t) y)))
      rw [inv_inv, smul_inv_smul]
    have h : (fun g => (τ g - (pathSharp μ P c κ hess hsa hn W).val) *
        pathRepresentation P c W a) = fun _ => 0 := funext fun g =>
      (congrArg (fun T : (pathSubmodule P c W).module.V →L[ℂ] (pathSubmodule P c W).module.V =>
        (T - (pathSharp μ P c κ hess hsa hn W).val) * pathRepresentation P c W a) (h1 g)).trans
          ((congrArg (· * pathRepresentation P c W a) (sub_self _)).trans (zero_mul _))
    change Continuous fun g => (τ g - (pathSharp μ P c κ hess hsa hn W).val) *
      pathRepresentation P c W a
    rw [h]
    exact continuous_const

def pulledCycle : (spaceObj ℂ Z).Cycle (sectionObj (Y := Z) P.obj) :=
  (coefficientCycle μ P c κ hess hsa hn W hW).homPullback (firstProjection P W).pull.toHom
    (firstProjection P W).pull.norm_le (firstProjection P W).pull.equivariant

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem pulled_representation_value (a : C₀(Z, ℂ))
    (v : (sectionSubmodule P W c.E).module.V) (y : Z) :
    (show H₁ from ((representation P c W (sectionSubmodule P W c.E) rfl
      ((firstProjection P W).pull.toHom (show (spaceObj ℂ Z).alg.carrier from a)) v).1)) y =
      a y • (show H₁ from v.1) y := by
  refine supported_central_const P W c.E v.1 v.2 y
    (slice y (extension P W ((firstProjection P W).pull.toHom
      (show (spaceObj ℂ Z).alg.carrier from a)))) (a y) fun t ht => ?_
  exact (extension_apply P W _ ⟨(y, t), ht⟩).trans rfl

def pathStart : KasparovFiberEvaluation (pathCycle μ P c κ hess hsa hn W hW) 0
    (pulledCycle μ P c κ hess hsa hn W hW).toKasparovCycle where
  map := show (pathSubmodule P c W).module.V →L[ℂ] (sectionSubmodule P W c.E).module.V from
    LinearMap.mkContinuous
      { toFun := fun x : (pathSubmodule P c W).module.V =>
          (⟨x.1 0, x.2⟩ : (sectionSubmodule P W c.E).module.V)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun x => by
      rw [one_mul]
      exact ContinuousMap.norm_coe_le_norm (show C(I, H₁) from x.1) 0
  dense := (Function.Surjective.denseRange
    (f := fun x : (pathSubmodule P c W).module.V =>
      (⟨x.1 0, x.2⟩ : (sectionSubmodule P W c.E).module.V))
    (fun v => ⟨⟨ContinuousMap.const I v.1, v.2⟩, rfl⟩) :)
  right _ _ := rfl
  inner x y := (sectionSubmodule P W c.E).coeff_injective (by
    have h1 := (sectionSubmodule P W c.E).coeff_pair
      (⟨x.1 0, x.2⟩ : (sectionSubmodule P W c.E).module.V) ⟨y.1 0, y.2⟩
    have h2 := (pathSubmodule P c W).coeff_pair x y
    exact h1.trans (DFunLike.congr_fun h2 0).symm)
  action _ _ := rfl
  grading _ := rfl
  representation a x := Subtype.ext (ZeroAtInftyContinuousMap.ext fun y =>
    (pulled_representation_value P c W a ⟨x.1 0, x.2⟩ y).symm)
  operator _ := rfl

def pathFinish : KasparovFiberEvaluation (pathCycle μ P c κ hess hsa hn W hW) 1
    (sharpClass μ c κ hess hsa hn).toKasparovCycle where
  map := show (pathSubmodule P c W).module.V →L[ℂ] H₁ from
    LinearMap.mkContinuous
      { toFun := fun x : (pathSubmodule P c W).module.V => (show H₁ from x.1 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun x => by
      rw [one_mul]
      exact ContinuousMap.norm_coe_le_norm (show C(I, H₁) from x.1) 1
  dense := (Function.Surjective.denseRange
    (f := fun x : (pathSubmodule P c W).module.V => (show H₁ from x.1 1)) (fun v => by
    let f : C(I, H₁) := ⟨fun t => ((t : ℝ) : ℂ) • (show H₁ from v),
      (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩
    have hf : f 0 ∈ supportedVectors P W c.E := by
      have h : f 0 = 0 := by
        change (((0 : I) : ℝ) : ℂ) • (show H₁ from v) = 0
        rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul]
      rw [h]
      exact zero_mem _
    refine ⟨⟨f, hf⟩, ?_⟩
    change (((1 : I) : ℝ) : ℂ) • (show H₁ from v) = v
    rw [Set.Icc.coe_one, Complex.ofReal_one, one_smul]) :)
  right _ _ := rfl
  inner x y := (DFunLike.congr_fun ((pathSubmodule P c W).coeff_pair x y) 1).symm
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

theorem cls_pulledCycle :
    cls (pulledCycle μ P c κ hess hsa hn W hW) = cls (sharpClass μ c κ hess hsa hn) :=
  Quotient.sound (Relation.EqvGen.rel _ _
    ⟨⟨continuousPathCycle μ P c κ hess hsa hn W hW, pathStart μ P c κ hess hsa hn W hW,
      pathFinish μ P c κ hess hsa hn W hW⟩⟩)

theorem cls_sharp_factor :
    cls (sharpClass μ c κ hess hsa hn) =
      ofHom (firstProjection P W).pull ≫
        cls (coefficientCycle μ P c κ hess hsa hn W hW) := by
  rw [ofHom_comp_cls_pullback (firstProjection P W).pull _
    (star_coefficientOperator μ P c κ hess hsa hn W hW)
    (essential_coefficientCycle μ P c κ hess hsa hn W hW)]
  exact (cls_pulledCycle μ P c κ hess hsa hn W hW).symm

end Bost.Criterion.GammaLift
