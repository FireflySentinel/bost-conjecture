module

public import Bost.Amenable.HigsonKasparovVacuumUnit

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction InnerProductSpace
open scoped ZeroAtInfty unitInterval InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic Bost.Criterion.Universal
  ContinuousField FockSpace OAI.Pureness

universe u v

local instance vacuumCentralOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance vacuumCentralDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance vacuumCentralCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local notation "T" => Set.Ici (1 : ℝ)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)

local notation "Ed" => diracBottTarget A hlinear hcocycle

local instance vacuumCentralAdjointable : CStarAlgebra (Ed).module.hilbert.adjointable :=
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  Bost.Analytic.HilbertModule.complexAdjointable _

def vacuumMultiplier : (DiracBase.{u} →ᵇ ℂ) →⋆ₙₐ[ℂ] (Ed).module.hilbert.adjointable :=
  vacuumFieldHom

omit [IsTopologicalGroup G] in
theorem continuous_vacuumMultiplier : Continuous (vacuumMultiplier A hlinear hcocycle) :=
  continuous_vacuumFieldHom

def vacuumSectionOperator (a : C₀(openCube 1, ULift.{u} ℂ)) : (Ed).module.hilbert.adjointable :=
  vacuumMultiplier A hlinear hcocycle (scalarSection a)

omit [IsTopologicalGroup G] in
theorem vacuumMultiplier_compact (k : C₀(DiracBase.{u}, ℂ)) :
    (vacuumMultiplier A hlinear hcocycle (diracBoundedHom k)).val ∈
      (Ed).module.hilbert.compactOperators :=
  vacuumFieldHom_compact k

def vacuumIdealHom : C₀(DiracBase.{u}, ℂ) →⋆ₙₐ[ℂ] (Ed).compacts.alg.carrier :=
  let R := (vacuumMultiplier A hlinear hcocycle).comp diracBoundedHom
  { toFun := fun k => (⟨vacuumMultiplier A hlinear hcocycle (diracBoundedHom k),
      vacuumMultiplier_compact A hlinear hcocycle k⟩ : compact (Ed).module)
    map_zero' := (Ed).compactsInclusion_injective (map_zero R)
    map_add' := fun f g => (Ed).compactsInclusion_injective (map_add R f g)
    map_mul' := fun f g => (Ed).compactsInclusion_injective (map_mul R f g)
    map_smul' := fun c f => (Ed).compactsInclusion_injective (map_smul R c f)
    map_star' := fun f => (Ed).compactsInclusion_injective (map_star R f) }

omit [IsTopologicalGroup G] in
theorem compactsInclusion_vacuumIdealHom (k : C₀(DiracBase.{u}, ℂ)) :
    (Ed).compactsInclusion (vacuumIdealHom A hlinear hcocycle k) =
      vacuumMultiplier A hlinear hcocycle (diracBoundedHom k) := rfl

omit [IsTopologicalGroup G] in
theorem multiplierAction_vacuumMultiplier (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (F : DiracBase.{u} →ᵇ ℂ) :
    multiplierAction (Ed).module g (vacuumMultiplier A hlinear hcocycle F) =
      vacuumMultiplier A hlinear hcocycle F :=
  translate_vacuumFieldHom A hlinear hcocycle h₀ g F

omit [IsTopologicalGroup G] in
theorem action_vacuumIdealHom (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (k : C₀(DiracBase.{u}, ℂ)) :
    (Ed).compacts.alg.action g (vacuumIdealHom A hlinear hcocycle k) =
      vacuumIdealHom A hlinear hcocycle k :=
  (Ed).compactsInclusion_injective
    (((Ed).compactsInclusion_equivariant g _).trans
      (multiplierAction_vacuumMultiplier A hlinear hcocycle h₀ g _))

def vacuumComplement : (Ed).module.hilbert.adjointable :=
  1 - vacuumMultiplier A hlinear hcocycle 1

omit [IsTopologicalGroup G] in
theorem isStarProjection_vacuumMultiplier_one :
    IsStarProjection (vacuumMultiplier A hlinear hcocycle 1) :=
  ⟨(map_mul (vacuumMultiplier A hlinear hcocycle) 1 1).symm.trans (by rw [mul_one]),
    (map_star (vacuumMultiplier A hlinear hcocycle) 1).symm.trans (by rw [star_one])⟩

omit [IsTopologicalGroup G] in
theorem isStarProjection_vacuumComplement :
    IsStarProjection (vacuumComplement A hlinear hcocycle) :=
  (isStarProjection_vacuumMultiplier_one A hlinear hcocycle).one_sub

omit [IsTopologicalGroup G] in
theorem vacuumMultiplier_one_mul (F : DiracBase.{u} →ᵇ ℂ) :
    vacuumMultiplier A hlinear hcocycle 1 * vacuumMultiplier A hlinear hcocycle F =
      vacuumMultiplier A hlinear hcocycle F := by
  rw [← map_mul, one_mul]

omit [IsTopologicalGroup G] in
theorem mul_vacuumMultiplier_one (F : DiracBase.{u} →ᵇ ℂ) :
    vacuumMultiplier A hlinear hcocycle F * vacuumMultiplier A hlinear hcocycle 1 =
      vacuumMultiplier A hlinear hcocycle F := by
  rw [← map_mul, mul_one]

omit [IsTopologicalGroup G] in
theorem vacuumComplement_mul (F : DiracBase.{u} →ᵇ ℂ) :
    vacuumComplement A hlinear hcocycle * vacuumMultiplier A hlinear hcocycle F = 0 := by
  rw [vacuumComplement, sub_mul, one_mul, vacuumMultiplier_one_mul, sub_self]

omit [IsTopologicalGroup G] in
theorem mul_vacuumComplement (F : DiracBase.{u} →ᵇ ℂ) :
    vacuumMultiplier A hlinear hcocycle F * vacuumComplement A hlinear hcocycle = 0 := by
  rw [vacuumComplement, mul_sub, mul_one, mul_vacuumMultiplier_one, sub_self]

omit [IsTopologicalGroup G] in
theorem vacuumCorner_compact (k : (Ed).compacts.alg.carrier) :
    (vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion k *
      vacuumComplement A hlinear hcocycle).val ∈ (Ed).module.hilbert.compactOperators :=
  (Ed).module.hilbert.mul_adjointable_mem_compact (vacuumComplement A hlinear hcocycle)
    ((Ed).module.hilbert.adjointable_mul_mem_compact (vacuumComplement A hlinear hcocycle)
      (show compact (Ed).module from k).property)

def vacuumCorner (k : (Ed).compacts.alg.carrier) : (Ed).compacts.alg.carrier :=
  (⟨vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion k *
    vacuumComplement A hlinear hcocycle, vacuumCorner_compact A hlinear hcocycle k⟩ :
      compact (Ed).module)

omit [IsTopologicalGroup G] in
theorem compactsInclusion_vacuumCorner (k : (Ed).compacts.alg.carrier) :
    (Ed).compactsInclusion (vacuumCorner A hlinear hcocycle k) =
      vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion k *
        vacuumComplement A hlinear hcocycle := rfl

omit [IsTopologicalGroup G] in
theorem norm_compactsInclusion (k : (Ed).compacts.alg.carrier) :
    ‖(Ed).compactsInclusion k‖ = ‖k‖ :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  NonUnitalStarAlgHom.norm_map (Ed).compactsInclusion (Ed).compactsInclusion_injective k

omit [IsTopologicalGroup G] in
theorem continuous_compactsInclusion : Continuous (Ed).compactsInclusion :=
  (AddMonoidHomClass.isometry_of_norm (Ed).compactsInclusion
    (norm_compactsInclusion A hlinear hcocycle)).continuous

omit [IsTopologicalGroup G] in
theorem norm_vacuumComplement_le : ‖vacuumComplement A hlinear hcocycle‖ ≤ 1 := by
  have h := isStarProjection_vacuumComplement A hlinear hcocycle
  have e : ‖vacuumComplement A hlinear hcocycle‖ * ‖vacuumComplement A hlinear hcocycle‖ =
      ‖vacuumComplement A hlinear hcocycle‖ := by
    rw [← CStarRing.norm_star_mul_self, h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq]
  nlinarith [norm_nonneg (vacuumComplement A hlinear hcocycle)]

omit [IsTopologicalGroup G] in
theorem norm_vacuumCorner_le (k : (Ed).compacts.alg.carrier) :
    ‖vacuumCorner A hlinear hcocycle k‖ ≤ ‖k‖ := by
  rw [← norm_compactsInclusion, ← norm_compactsInclusion A hlinear hcocycle k,
    compactsInclusion_vacuumCorner]
  have hq := norm_vacuumComplement_le A hlinear hcocycle
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hq)

omit [IsTopologicalGroup G] in
theorem vacuumCorner_sub (k l : (Ed).compacts.alg.carrier) :
    vacuumCorner A hlinear hcocycle (k - l) =
      vacuumCorner A hlinear hcocycle k - vacuumCorner A hlinear hcocycle l := by
  refine (Ed).compactsInclusion_injective ?_
  rw [map_sub (Ed).compactsInclusion, compactsInclusion_vacuumCorner,
    compactsInclusion_vacuumCorner, compactsInclusion_vacuumCorner,
    map_sub (Ed).compactsInclusion, mul_sub, sub_mul]

omit [IsTopologicalGroup G] in
theorem continuous_vacuumCorner : Continuous (vacuumCorner A hlinear hcocycle) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun k l => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← vacuumCorner_sub]
  exact norm_vacuumCorner_le A hlinear hcocycle _

omit [IsTopologicalGroup G] in
theorem action_vacuumCorner (h₀ : ∀ g, A.cocycle g = 0) (g : G)
    (k : (Ed).compacts.alg.carrier) :
    (Ed).compacts.alg.action g (vacuumCorner A hlinear hcocycle k) =
      vacuumCorner A hlinear hcocycle ((Ed).compacts.alg.action g k) := by
  have hq : multiplierAction (Ed).module g (vacuumComplement A hlinear hcocycle) =
      vacuumComplement A hlinear hcocycle := by
    rw [vacuumComplement, map_sub, map_one,
      multiplierAction_vacuumMultiplier A hlinear hcocycle h₀]
  have e : multiplierAction (Ed).module g
      (vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion k *
        vacuumComplement A hlinear hcocycle) =
      vacuumComplement A hlinear hcocycle *
        multiplierAction (Ed).module g ((Ed).compactsInclusion k) *
          vacuumComplement A hlinear hcocycle := by
    rw [map_mul (multiplierAction (Ed).module g), map_mul (multiplierAction (Ed).module g), hq]
  refine (Ed).compactsInclusion_injective ?_
  exact ((Ed).compactsInclusion_equivariant g _).trans (e.trans
    ((congrArg (fun z => vacuumComplement A hlinear hcocycle * z *
      vacuumComplement A hlinear hcocycle) ((Ed).compactsInclusion_equivariant g k).symm).trans
        (compactsInclusion_vacuumCorner A hlinear hcocycle _).symm))

omit [IsTopologicalGroup G] in
theorem tendsto_vacuumMultiplier_rankOne (ξ η : (Ed).module.hilbert.V) :
    Tendsto (fun t : T =>
      (vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))).val *
          (Ed).module.hilbert.rankOne ξ η -
        (vacuumMultiplier A hlinear hcocycle 1).val * (Ed).module.hilbert.rankOne ξ η)
      atTop (𝓝 0) := by
  let M := (Ed).module.hilbert
  let x : C₀(DiracBase.{u}, Fock H) := ξ
  let k : C₀(DiracBase.{u}, ℂ) := ⟨⟨fun y => (‖x y‖ : ℂ),
    Complex.continuous_ofReal.comp x.continuous.norm⟩, by
      have h := (Complex.continuous_ofReal.tendsto 0).comp
        (show Tendsto (fun y => ‖x y‖) (cocompact DiracBase.{u}) (𝓝 0) by
          simpa only [norm_zero] using (zero_at_infty x).norm)
      rwa [Complex.ofReal_zero] at h⟩
  have h := ((tendsto_ramp_mul_sub k).norm).mul_const ‖η‖
  rw [norm_zero, zero_mul] at h
  refine squeeze_zero_norm (fun t => ?_) h
  let z : M.V :=
    (vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))).val ξ -
      (vacuumMultiplier A hlinear hcocycle 1).val ξ
  have e : (vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))).val *
        M.rankOne ξ η - (vacuumMultiplier A hlinear hcocycle 1).val * M.rankOne ξ η =
      M.rankOne z η := by
    have h₁ := M.adjointable_mul_rankOne
      (vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))) ξ η
    have h₂ := M.adjointable_mul_rankOne (vacuumMultiplier A hlinear hcocycle 1) ξ η
    change (vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))).val *
      M.rankOne ξ η = _ at h₁
    change (vacuumMultiplier A hlinear hcocycle 1).val * M.rankOne ξ η = _ at h₂
    rw [h₁, h₂]
    refine ContinuousLinearMap.ext fun w => ?_
    change M.rankOne _ η w - M.rankOne _ η w = M.rankOne z η w
    rw [M.rankOne_apply, M.rankOne_apply, M.rankOne_apply, ← map_sub]
  rw [e]
  have hrank : ‖M.rankOne z η‖ ≤ ‖z‖ * ‖η‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [M.rankOne_apply]
    refine (M.right_bound _ _).trans ?_
    rw [mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (M.inner_bound η w) (norm_nonneg _)
  refine hrank.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  change ‖(show C₀(DiracBase.{u}, Fock H) from z)‖ ≤ ‖ramp t * k - k‖
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y => ?_
  have hz : (show C₀(DiracBase.{u}, Fock H) from z) y =
      (rampValue t y : ℂ) • vacuumOp H (x y) - (1 : ℂ) • vacuumOp H (x y) := rfl
  change ‖(show C₀(DiracBase.{u}, Fock H) from z) y‖ ≤ _
  rw [hz, ← sub_smul, norm_smul]
  have hP : ‖vacuumOp H (x y)‖ ≤ ‖x y‖ := by
    refine ((vacuumOp H).le_opNorm (x y)).trans ?_
    rw [show ‖vacuumOp H‖ = 1 from norm_vacuumProjection, one_mul]
  refine (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans ?_
  have hk : ‖(ramp t * k - k : C₀(DiracBase.{u}, ℂ)) y‖ = ‖(rampValue t y : ℂ) - 1‖ * ‖x y‖ := by
    change ‖(rampValue t y : ℂ) * (‖x y‖ : ℂ) - (‖x y‖ : ℂ)‖ = _
    rw [← sub_one_mul, norm_mul, Complex.norm_real, norm_norm]
  rw [← hk]
  exact (ramp t * k - k).toBCF.norm_coe_le_norm y

omit [IsTopologicalGroup G] in
theorem norm_vacuumMultiplier_ramp_le (t : T) :
    ‖(vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))).val‖ ≤ 1 := by
  change ‖vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))‖ ≤ 1
  refine (NonUnitalStarAlgHom.norm_apply_le (vacuumMultiplier A hlinear hcocycle) _).trans ?_
  change ‖(ramp.{u} t).toBCF‖ ≤ 1
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact norm_ramp_le t

omit [IsTopologicalGroup G] in
theorem tendsto_vacuumMultiplier_compact {S : (Ed).module.hilbert.V →L[ℂ] (Ed).module.hilbert.V}
    (hS : S ∈ (Ed).module.hilbert.compactOperators) :
    Tendsto (fun t : T =>
      (vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))).val * S -
        (vacuumMultiplier A hlinear hcocycle 1).val * S) atTop (𝓝 0) := by
  let M := (Ed).module.hilbert
  let U (t : T) := (vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))).val
  let P₁ := (vacuumMultiplier A hlinear hcocycle 1).val
  let K : Submodule ℂ (M.V →L[ℂ] M.V) :=
    { carrier := {S | Tendsto (fun t => U t * S - P₁ * S) atTop (𝓝 0)}
      zero_mem' := tendsto_const_nhds.congr fun t => by rw [mul_zero, mul_zero, sub_self]
      add_mem' := fun {a b} ha hb => by
        have h := Tendsto.add ha hb
        rw [add_zero] at h
        exact h.congr fun t => by
          rw [mul_add, mul_add]
          abel
      smul_mem' := fun c a ha => by
        have h := Tendsto.const_smul ha c
        rw [smul_zero] at h
        exact h.congr fun t => by rw [mul_smul_comm, mul_smul_comm, smul_sub] }
  have hclosed : IsClosed (K : Set (M.V →L[ℂ] M.V)) := by
    refine isClosed_of_closure_subset fun S hS => ?_
    change Tendsto (fun t => U t * S - P₁ * S) atTop (𝓝 0)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨R, hR, hd⟩ := Metric.mem_closure_iff.mp hS (ε / (2 * (1 + ‖P₁‖ + 1)))
      (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hR (ε / 2) (half_pos hε)] with t ht
    rw [dist_zero_right] at ht ⊢
    rw [dist_eq_norm] at hd
    have e : U t * S - P₁ * S = (U t - P₁) * (S - R) + (U t * R - P₁ * R) := by
      rw [sub_mul, mul_sub, mul_sub]
      abel
    have hb : ‖U t - P₁‖ ≤ 1 + ‖P₁‖ + 1 := by
      refine (norm_sub_le _ _).trans ?_
      have h := norm_vacuumMultiplier_ramp_le A hlinear hcocycle t
      change ‖U t‖ ≤ 1 at h
      linarith
    have h₁ : ‖(U t - P₁) * (S - R)‖ ≤ ε / 2 := by
      refine (norm_mul_le _ _).trans ((mul_le_mul hb hd.le (norm_nonneg _)
        (by positivity)).trans_eq ?_)
      field_simp
    rw [e]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have h : M.compactOperators ≤ K := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    exact tendsto_vacuumMultiplier_rankOne A hlinear hcocycle ξ η
  exact h hS

def vacuumUnitValue (v : (Ed).compacts.alg.carrier) (t : T) : (Ed).compacts.alg.carrier :=
  vacuumIdealHom A hlinear hcocycle (ramp t) + vacuumCorner A hlinear hcocycle v

omit [IsTopologicalGroup G] in
theorem compactsInclusion_vacuumUnitValue (v : (Ed).compacts.alg.carrier) (t : T) :
    (Ed).compactsInclusion (vacuumUnitValue A hlinear hcocycle v t) =
      vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t)) +
        vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion v *
          vacuumComplement A hlinear hcocycle :=
  map_add (Ed).compactsInclusion _ _

omit [IsTopologicalGroup G] in
theorem vacuumUnitValue_positive {v : (Ed).compacts.alg.carrier}
    (hv : ∃ b : (Ed).compacts.alg.carrier, v = star b * b) (t : T) :
    ∃ b : (Ed).compacts.alg.carrier,
      vacuumUnitValue A hlinear hcocycle v t = star b * b := by
  let _ := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
  let _ : PartialOrder (Ed).compacts.alg.carrier := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Ed).compacts.alg.carrier := CStarAlgebra.spectralOrderedRing _
  obtain ⟨b, hb⟩ := exists_ramp_star_mul_self.{u} t
  obtain ⟨d, hd⟩ := hv
  have hm : (vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion d *
      vacuumComplement A hlinear hcocycle).val ∈ (Ed).module.hilbert.compactOperators :=
    vacuumCorner_compact A hlinear hcocycle d
  have hm' : ((Ed).compactsInclusion d * vacuumComplement A hlinear hcocycle).val ∈
      (Ed).module.hilbert.compactOperators :=
    (Ed).module.hilbert.mul_adjointable_mem_compact (vacuumComplement A hlinear hcocycle)
      (show compact (Ed).module from d).property
  let e : (Ed).compacts.alg.carrier :=
    (⟨(Ed).compactsInclusion d * vacuumComplement A hlinear hcocycle, hm'⟩ :
      compact (Ed).module)
  have he : (Ed).compactsInclusion e =
      (Ed).compactsInclusion d * vacuumComplement A hlinear hcocycle := rfl
  have hc : vacuumCorner A hlinear hcocycle v = star e * e := by
    refine (Ed).compactsInclusion_injective ?_
    have hq := isStarProjection_vacuumComplement A hlinear hcocycle
    rw [compactsInclusion_vacuumCorner, map_mul (Ed).compactsInclusion,
      map_star (Ed).compactsInclusion, he, hd, map_mul (Ed).compactsInclusion,
      map_star (Ed).compactsInclusion, star_mul, hq.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ?_
  rw [vacuumUnitValue, hb, map_mul (vacuumIdealHom A hlinear hcocycle),
    map_star (vacuumIdealHom A hlinear hcocycle), hc]
  exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

omit [IsTopologicalGroup G] in
theorem norm_vacuumUnitValue_le {v : (Ed).compacts.alg.carrier}
    (hv : ∃ b : (Ed).compacts.alg.carrier, v = star b * b) (hn : ‖v‖ ≤ 1) (t : T) :
    ‖vacuumUnitValue A hlinear hcocycle v t‖ ≤ 1 := by
  let _ : PartialOrder (Ed).module.hilbert.adjointable := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Ed).module.hilbert.adjointable := CStarAlgebra.spectralOrderedRing _
  rw [← norm_compactsInclusion]
  have hq := isStarProjection_vacuumComplement A hlinear hcocycle
  obtain ⟨d, hd⟩ := hv
  have hv₀ : 0 ≤ (Ed).compactsInclusion v := by
    rw [hd, map_mul (Ed).compactsInclusion, map_star (Ed).compactsInclusion]
    exact star_mul_self_nonneg _
  have hv₁ : (Ed).compactsInclusion v ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ hv₀).mp
      ((norm_compactsInclusion A hlinear hcocycle v).trans_le hn)
  obtain ⟨b, hb⟩ := exists_ramp_star_mul_self.{u} t
  have ha₀ : 0 ≤ vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t)) := by
    rw [hb, map_mul diracBoundedHom, map_star diracBoundedHom,
      map_mul (vacuumMultiplier A hlinear hcocycle),
      map_star (vacuumMultiplier A hlinear hcocycle)]
    exact star_mul_self_nonneg _
  have ha₁ : vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t)) ≤
      vacuumMultiplier A hlinear hcocycle 1 := by
    have h : ∃ c : DiracBase.{u} →ᵇ ℂ, 1 - diracBoundedHom (ramp t) = star c * c := by
      refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
        (fun y => (Real.sqrt (1 - rampValue t y) : ℂ))
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
          (continuous_rampValue.comp (continuous_const.prodMk continuous_id))))) 1
        (fun y => ?_), BoundedContinuousFunction.ext fun y => ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
        exact sub_le_self _ (rampValue_nonneg (zero_le_one.trans t.property) y)
      · change 1 - (rampValue t y : ℂ) =
          star (Real.sqrt (1 - rampValue t y) : ℂ) * (Real.sqrt (1 - rampValue t y) : ℂ)
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (sub_nonneg.mpr (rampValue_le_one _ _)), Complex.ofReal_sub,
          Complex.ofReal_one]
    obtain ⟨c, hc⟩ := h
    refine sub_nonneg.mp ?_
    rw [← map_sub, hc, map_mul (vacuumMultiplier A hlinear hcocycle),
      map_star (vacuumMultiplier A hlinear hcocycle)]
    exact star_mul_self_nonneg _
  have hc₀ : 0 ≤ vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion v *
      vacuumComplement A hlinear hcocycle := by
    have h := star_left_conjugate_nonneg hv₀ (vacuumComplement A hlinear hcocycle)
    rwa [hq.isSelfAdjoint.star_eq] at h
  have hc₁ : vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion v *
      vacuumComplement A hlinear hcocycle ≤ vacuumComplement A hlinear hcocycle := by
    have h := star_left_conjugate_le_conjugate hv₁ (vacuumComplement A hlinear hcocycle)
    rwa [hq.isSelfAdjoint.star_eq, mul_one, hq.isIdempotentElem.eq] at h
  have h₀ : 0 ≤ (Ed).compactsInclusion (vacuumUnitValue A hlinear hcocycle v t) := by
    rw [compactsInclusion_vacuumUnitValue]
    exact add_nonneg ha₀ hc₀
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ h₀).mpr ?_
  rw [compactsInclusion_vacuumUnitValue]
  refine (add_le_add ha₁ hc₁).trans_eq ?_
  exact add_sub_cancel _ _

theorem tendsto_unit_mul_of_conjugate {J R ι' : Type*} [NonUnitalNormedRing J]
    [NormedRing R] {l : Filter ι'} (φ : J → R) (hφn : ∀ x, ‖φ x‖ = ‖x‖)
    (hφm : ∀ x y, φ (x * y) = φ x * φ y) (hφs : ∀ x y, φ (x - y) = φ x - φ y)
    {q : R} (hq : q * q = q) (w v : ι' → J) (a : ι' → R) (x y : J) (hy : φ y = q * φ x)
    (hw : ∀ t, φ (w t) = a t + q * φ (v t) * q)
    (h₁ : Tendsto (fun t => a t * φ x - (1 - q) * φ x) l (𝓝 0))
    (h₂ : Tendsto (fun t => φ (v t * y - y)) l (𝓝 0)) :
    Tendsto (fun t => w t * x - x) l (𝓝 0) := by
  have h := h₁.add (h₂.const_mul q)
  rw [mul_zero, add_zero] at h
  have e (t : ι') : φ (w t * x - x) =
      (a t * φ x - (1 - q) * φ x) + q * φ (v t * y - y) := by
    have h : q * (q * φ x) = q * φ x := by rw [← mul_assoc, hq]
    rw [hφs, hφm, hw, hφs, hφm, hy, add_mul, sub_mul, one_mul, mul_sub q, h,
      mul_assoc (q * φ (v t)), mul_assoc q]
    abel
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_zero_iff_norm_tendsto_zero.mp h).congr fun t => ?_)
  rw [← e, hφn]

omit [IsTopologicalGroup G] in
theorem tendsto_vacuumMultiplier_adjointable (k : (Ed).compacts.alg.carrier) :
    Tendsto (fun t : T =>
      vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t)) *
          (Ed).compactsInclusion k -
        vacuumMultiplier A hlinear hcocycle 1 * (Ed).compactsInclusion k) atTop (𝓝 0) := by
  have h := tendsto_vacuumMultiplier_compact A hlinear hcocycle
    (show compact (Ed).module from k).property
  have hn (S : (Ed).module.hilbert.adjointable) : ‖S‖ = ‖S.val‖ := rfl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_zero_iff_norm_tendsto_zero.mp h).congr fun t => ?_)
  rw [hn]
  rfl

omit [IsTopologicalGroup G] in
theorem tendsto_vacuumUnitValue_mul (v : T → (Ed).compacts.alg.carrier)
    (hv : ∀ x : (Ed).compacts.alg.carrier, Tendsto (fun t => v t * x - x) atTop (𝓝 0))
    (x : (Ed).compacts.alg.carrier) :
    Tendsto (fun t => vacuumUnitValue A hlinear hcocycle (v t) t * x - x) atTop (𝓝 0) := by
  have hQm : ((vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion x).val) ∈
      (Ed).module.hilbert.compactOperators :=
    (Ed).module.hilbert.adjointable_mul_mem_compact (vacuumComplement A hlinear hcocycle)
      (show compact (Ed).module from x).property
  let y : (Ed).compacts.alg.carrier :=
    (⟨vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion x, hQm⟩ :
      compact (Ed).module)
  have hy : (Ed).compactsInclusion y =
      vacuumComplement A hlinear hcocycle * (Ed).compactsInclusion x := rfl
  have h₂ := ((continuous_compactsInclusion A hlinear hcocycle).tendsto 0).comp (hv y)
  rw [map_zero] at h₂
  have hs : vacuumMultiplier A hlinear hcocycle 1 = 1 - vacuumComplement A hlinear hcocycle :=
    (sub_sub_cancel _ _).symm
  have h₁ := tendsto_vacuumMultiplier_adjointable A hlinear hcocycle x
  rw [hs] at h₁
  exact tendsto_unit_mul_of_conjugate (fun k => (Ed).compactsInclusion k)
    (norm_compactsInclusion A hlinear hcocycle) (map_mul (Ed).compactsInclusion)
    (map_sub (Ed).compactsInclusion)
    (isStarProjection_vacuumComplement A hlinear hcocycle).isIdempotentElem.eq
    (fun t => vacuumUnitValue A hlinear hcocycle (v t) t) v
    (fun t => vacuumMultiplier A hlinear hcocycle (diracBoundedHom (ramp t))) x y hy
    (fun t => compactsInclusion_vacuumUnitValue A hlinear hcocycle (v t) t) h₁ h₂

end Bost.Amenable.HigsonKasparov
