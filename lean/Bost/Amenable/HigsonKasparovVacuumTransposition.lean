module

public import Bost.Amenable.HigsonKasparovVacuumCentral

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic Bost.Criterion.Universal
  ContinuousField FockSpace OAI.Pureness

universe u v

local instance vacuumTranspositionOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance vacuumTranspositionDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance vacuumTranspositionCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local notation "T" => Set.Ici (1 : ℝ)

theorem continuous_transpositionSymbol {X : Type*} [TopologicalSpace X] (r : X → ℝ)
    (hr : ∀ x, 1 ≤ r x) (hc : Continuous r)
    (F : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    Continuous fun x => transpositionSymbol (r x) (hr x) F := by
  have h₁ : Continuous (c0Reindex diracBaseHomeomorph.{u} :
      C₀(OpenTime × ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(DiracBase.{u}, ℂ)) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun a =>
      (NonUnitalStarAlgHom.norm_apply_le _ a).trans_eq (one_mul _).symm
  have h₂ : Continuous c0UncurryHom :=
    AddMonoidHomClass.continuous_of_bound c0UncurryHom 1 fun a =>
      (NonUnitalStarAlgHom.norm_apply_le _ a).trans_eq (one_mul _).symm
  exact h₁.comp (h₂.comp (continuous_reparamHom r hr hc (outerSymbol F)))

theorem transpositionSymbol_congr {r r' : ℝ} (h : r = r') (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    transpositionSymbol r hr f = transpositionSymbol r' hr' f := by
  subst h
  rfl

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)

local notation "Ed" => diracBottTarget A hlinear hcocycle

local instance vacuumTranspositionAdjointable : CStarAlgebra (Ed).module.hilbert.adjointable :=
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  Bost.Analytic.HilbertModule.complexAdjointable _

local instance vacuumTranspositionCoefficient :
    (Bost.IsometricAction.trivial :
      Bost.IsometricAction ℂ G C₀(DiracBase.{u}, ℂ)).PreservesStar :=
  ⟨fun _ _ => rfl⟩

local instance vacuumTranspositionBounded :
    (Bost.IsometricAction.trivial :
      Bost.IsometricAction ℂ G (DiracBase.{u} →ᵇ ℂ)).PreservesStar :=
  ⟨fun _ _ => rfl⟩

omit [IsTopologicalGroup G] in
theorem continuous_vacuumIdealHom : Continuous (vacuumIdealHom A hlinear hcocycle) := by
  let _ := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  exact AddMonoidHomClass.continuous_of_bound _ 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le (vacuumIdealHom A hlinear hcocycle) a).trans_eq
      (one_mul _).symm

omit [IsTopologicalGroup G] in
theorem vacuumSection_hom_mod (a b : C₀(openCube 1, ULift.{u} ℂ)) :
    vacuumSectionOperator A hlinear hcocycle (a * b) -
        vacuumSectionOperator A hlinear hcocycle a * vacuumSectionOperator A hlinear hcocycle b ∈
      range (Ed).compactsInclusion := by
  obtain ⟨k, hk⟩ := scalarSection_mul_sub.{u} a b
  refine ⟨vacuumIdealHom A hlinear hcocycle k, ?_⟩
  rw [compactsInclusion_vacuumIdealHom, hk]
  exact (map_sub (vacuumMultiplier A hlinear hcocycle) _ _).trans
    (congrArg _ (map_mul (vacuumMultiplier A hlinear hcocycle) _ _))

omit [IsTopologicalGroup G] in
theorem vacuumSection_add (a b : C₀(openCube 1, ULift.{u} ℂ)) :
    vacuumSectionOperator A hlinear hcocycle (a + b) =
      vacuumSectionOperator A hlinear hcocycle a + vacuumSectionOperator A hlinear hcocycle b :=
  (congrArg (vacuumMultiplier A hlinear hcocycle) (scalarSection_add a b)).trans
    (map_add (vacuumMultiplier A hlinear hcocycle) _ _)

omit [IsTopologicalGroup G] in
theorem vacuumSection_smul (c : ℂ) (a : C₀(openCube 1, ULift.{u} ℂ)) :
    vacuumSectionOperator A hlinear hcocycle (c • a) =
      c • vacuumSectionOperator A hlinear hcocycle a :=
  (congrArg (vacuumMultiplier A hlinear hcocycle) (scalarSection_smul c a)).trans
    (map_smul (vacuumMultiplier A hlinear hcocycle) c _)

omit [IsTopologicalGroup G] in
theorem vacuumSection_star (a : C₀(openCube 1, ULift.{u} ℂ)) :
    vacuumSectionOperator A hlinear hcocycle (star a) =
      star (vacuumSectionOperator A hlinear hcocycle a) :=
  (congrArg (vacuumMultiplier A hlinear hcocycle) (scalarSection_star a)).trans
    (map_star (vacuumMultiplier A hlinear hcocycle) _)

omit [IsTopologicalGroup G] in
theorem vacuumUnitValue_commute (v : (Ed).compacts.alg.carrier) (t : T)
    (a : C₀(openCube 1, ULift.{u} ℂ)) :
    (Ed).compactsInclusion (vacuumUnitValue A hlinear hcocycle v t) *
        vacuumSectionOperator A hlinear hcocycle a -
      vacuumSectionOperator A hlinear hcocycle a *
        (Ed).compactsInclusion (vacuumUnitValue A hlinear hcocycle v t) = 0 := by
  have h₁ : vacuumComplement A hlinear hcocycle *
      vacuumSectionOperator A hlinear hcocycle a = 0 := vacuumComplement_mul A hlinear hcocycle _
  have h₂ : vacuumSectionOperator A hlinear hcocycle a *
      vacuumComplement A hlinear hcocycle = 0 := mul_vacuumComplement A hlinear hcocycle _
  have h₃ : vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t)) *
        vacuumSectionOperator A hlinear hcocycle a =
      vacuumSectionOperator A hlinear hcocycle a *
        vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t)) := by
    refine (map_mul (vacuumMultiplier A hlinear hcocycle) _ _).symm.trans
      ((congrArg _ (mul_comm _ _)).trans (map_mul (vacuumMultiplier A hlinear hcocycle) _ _))
  rw [compactsInclusion_vacuumUnitValue, add_mul, mul_add, mul_assoc, h₁, mul_zero, add_zero,
    ← mul_assoc (vacuumSectionOperator A hlinear hcocycle a),
    ← mul_assoc (vacuumSectionOperator A hlinear hcocycle a), h₂, zero_mul, zero_mul, add_zero,
    h₃, sub_self]

omit [IsTopologicalGroup G] in
theorem action_vacuumUnitValue_sub (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (v : (Ed).compacts.alg.carrier) (t : T) :
    (Ed).compacts.alg.action g (vacuumUnitValue A hlinear hcocycle v t) -
        vacuumUnitValue A hlinear hcocycle v t =
      vacuumCorner A hlinear hcocycle ((Ed).compacts.alg.action g v - v) := by
  have h : (Ed).compacts.alg.action g (vacuumUnitValue A hlinear hcocycle v t) =
      vacuumIdealHom A hlinear hcocycle (ramp t) +
        vacuumCorner A hlinear hcocycle ((Ed).compacts.alg.action g v) :=
    (map_add ((Ed).compacts.alg.action g) _ _).trans
      (congrArg₂ (· + ·) (action_vacuumIdealHom A hlinear hcocycle h₀ g _)
        (action_vacuumCorner A hlinear hcocycle h₀ g v))
  rw [h, vacuumUnitValue, vacuumCorner_sub, add_sub_add_left_eq_sub]

def vacuumUnit (h₀ : ∀ g, A.cocycle g = 0)
    (v : QuasicentralUnit (Ed).compacts.alg.action (Ed).compactsInclusion
      (range (vacuumSectionOperator A hlinear hcocycle))) :
    QuasicentralUnit (Ed).compacts.alg.action (Ed).compactsInclusion
      (range (vacuumSectionOperator A hlinear hcocycle)) where
  unit t := vacuumUnitValue A hlinear hcocycle (v.unit t) t
  continuous_unit := ((continuous_vacuumIdealHom A hlinear hcocycle).comp continuous_ramp).add
    ((continuous_vacuumCorner A hlinear hcocycle).comp v.continuous_unit)
  positive t := vacuumUnitValue_positive A hlinear hcocycle (v.positive t) t
  norm_le_one t := norm_vacuumUnitValue_le A hlinear hcocycle (v.positive t) (v.norm_le_one t) t
  approximate x := tendsto_vacuumUnitValue_mul A hlinear hcocycle v.unit v.approximate x
  central x hx := by
    obtain ⟨a, rfl⟩ := hx
    exact tendsto_const_nhds.congr fun t =>
      (vacuumUnitValue_commute A hlinear hcocycle (v.unit t) t a).symm
  invariant K hK := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (v.invariant K hK) ε hε] with t ht g hg
    have h := ht g hg
    rw [dist_zero_left] at h ⊢
    rw [action_vacuumUnitValue_sub A hlinear hcocycle h₀]
    exact (norm_vacuumCorner_le A hlinear hcocycle _).trans_lt h

omit [IsTopologicalGroup G] in
theorem cfc_vacuumUnitValue_mul (v : (Ed).compacts.alg.carrier)
    (hv : ∃ b : (Ed).compacts.alg.carrier, v = star b * b) (t : T) (f : C₀(openCube 1, ℂ))
    (a : C₀(openCube 1, ULift.{u} ℂ)) :
    cfc (extendZero cubeCoordinate f)
          ((Ed).compactsInclusion (vacuumUnitValue A hlinear hcocycle v t)) *
        vacuumSectionOperator A hlinear hcocycle a =
      vacuumMultiplier A hlinear hcocycle
        (cfc (extendZero cubeCoordinate f) (diracBoundedHom (ramp t)) * scalarSection a) := by
  have hf := continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f
  have hf₀ : extendZero cubeCoordinate f 0 = 0 := by
    have h := extendZero_cube_eq_zero f (r := 0) fun h => lt_irrefl _ h.1
    rwa [Complex.ofReal_zero] at h
  set w := (Ed).compactsInclusion (vacuumUnitValue A hlinear hcocycle v t) with hw
  set p := vacuumMultiplier A hlinear hcocycle 1 with hp
  set b := diracBoundedHom (ramp.{u} t) with hb
  have hp' : IsStarProjection p := isStarProjection_vacuumMultiplier_one A hlinear hcocycle
  have hwsa : IsSelfAdjoint w := by
    obtain ⟨c, hc⟩ := vacuumUnitValue_positive A hlinear hcocycle hv t
    rw [hw, hc, map_mul (Ed).compactsInclusion, map_star (Ed).compactsInclusion]
    exact IsSelfAdjoint.star_mul_self _
  have hqp : vacuumComplement A hlinear hcocycle * p = 0 := vacuumComplement_mul A hlinear hcocycle 1
  have hpq : p * vacuumComplement A hlinear hcocycle = 0 := mul_vacuumComplement A hlinear hcocycle 1
  have hwp : w * p = vacuumMultiplier A hlinear hcocycle b := by
    rw [hw, compactsInclusion_vacuumUnitValue, add_mul, mul_assoc, hp, hqp, mul_zero, add_zero]
    exact mul_vacuumMultiplier_one A hlinear hcocycle _
  have hpw : p * w = vacuumMultiplier A hlinear hcocycle b := by
    rw [hw, compactsInclusion_vacuumUnitValue, mul_add, ← mul_assoc, ← mul_assoc, hp, hpq,
      zero_mul, zero_mul, add_zero]
    exact vacuumMultiplier_one_mul A hlinear hcocycle _
  have hcomm : Commute w p := hwp.trans hpw.symm
  have h₁ := cfc_mul_projection hwsa hp' hcomm _ hf hf₀
  rw [hwp] at h₁
  have hbsa : IsSelfAdjoint b := isSelfAdjoint_diracBoundedHom_ramp t
  have h₂ : vacuumMultiplier A hlinear hcocycle (cfc (extendZero cubeCoordinate f) b) =
      cfc (extendZero cubeCoordinate f) (vacuumMultiplier A hlinear hcocycle b) := by
    have h := NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) (vacuumMultiplier A hlinear hcocycle)
      (extendZero cubeCoordinate f) b hf.continuousOn hf₀
      (continuous_vacuumMultiplier A hlinear hcocycle) hbsa.isStarNormal
      (hbsa.map (vacuumMultiplier A hlinear hcocycle)).isStarNormal
    rwa [cfcₙ_eq_cfc hf.continuousOn hf₀, cfcₙ_eq_cfc hf.continuousOn hf₀] at h
  have hs : p * vacuumSectionOperator A hlinear hcocycle a =
      vacuumSectionOperator A hlinear hcocycle a := vacuumMultiplier_one_mul A hlinear hcocycle _
  rw [← hs, ← mul_assoc, h₁, ← h₂]
  exact (map_mul (vacuumMultiplier A hlinear hcocycle) _ _).symm

omit [IsTopologicalGroup G] in
theorem extensionOperator_transpositionElement
    {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J] {F : J → Type*}
    [∀ i, NonUnitalCStarAlgebra (F i)]
    (ex : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
    (hc : ∀ i x t s, IsCompactOperator ((ex i x).2 t s)) (hσ : IsBasicFamily ex)
    (f : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ))) :
    (extensionOperator ex hc hσ (transpositionElement ex hc hσ f) :
        (Ed).module.hilbert.adjointable) =
      vacuumMultiplier A hlinear hcocycle (diracBoundedHom (transpositionSymbol 1 le_rfl f)) := by
  refine vacuumFieldOperator_ext fun ξ y => ?_
  have h₁ : openValue (vacuumPath (H := H) f) (openTime y.down.1) = vacuumPath f y.down.1 :=
    openValue_open _ _
  have h₂ : transpositionSymbol 1 le_rfl f y =
      innerSymbol (f (openTimeCube y.down.1)) y.down.2 := by
    have h := congrArg (fun z : C₀(OpenTime, C₀(ℝ, ℂ)) => z y.down.1 y.down.2)
      (reparamHom_one (outerSymbol f))
    exact h
  change (openValue (vacuumPath (H := H) f) (openTime y.down.1) y.down.2).val (ξ y) =
    transpositionSymbol 1 le_rfl f y • vacuumOp H (ξ y)
  rw [h₁, h₂]
  rfl

end Bost.Amenable.HigsonKasparov
