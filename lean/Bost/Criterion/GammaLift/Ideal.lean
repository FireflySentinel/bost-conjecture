module

public import Bost.Criterion.GammaLift.Module
public import Bost.Criterion.GammaLift.Central
public import Bost.Criterion.GammaLift.Submodule
public import Bost.Criterion.Haar.StageObject
public import Bost.Statement.Cocompact

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] (P : ProperSupportedObject.{u,v} G)
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MulAction G Y] [ContinuousSMul G Y]
  (W : CocompactSubspace G (Y × P.space))

local notation "B" => P.obj.alg.carrier

def FiberVanishes (y : Y) (h : C₀(P.space, ℂ)) : Prop :=
  ∀ t, (y, t) ∈ (W : Set (Y × P.space)) → h t = 0

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y] in
theorem fiberVanishes_star {y : Y} {h : C₀(P.space, ℂ)} (hh : FiberVanishes P W y h) :
    FiberVanishes P W y (star h) := fun t ht => by
  rw [ZeroAtInftyContinuousMap.star_apply, hh t ht, star_zero]

def supportedAlgebra : NonUnitalStarSubalgebra ℂ C₀(Y, B) where
  carrier := {f | ∀ y h, FiberVanishes P W y h → f y * P.centerHom h = 0}
  zero_mem' y h _ := by
    change (0 : B) * P.centerHom h = 0
    rw [zero_mul]
  add_mem' {a b} ha hb y h hh := by
    change (a y + b y) * P.centerHom h = 0
    rw [add_mul, ha y h hh, hb y h hh, add_zero]
  mul_mem' {a b} _ hb y h hh := by
    change a y * b y * P.centerHom h = 0
    rw [mul_assoc, hb y h hh, mul_zero]
  smul_mem' r a ha y h hh := by
    change (r • a y) * P.centerHom h = 0
    rw [smul_mul_assoc, ha y h hh, smul_zero]
  star_mem' {a} ha y h hh := by
    change star (a y) * P.centerHom h = 0
    have h1 := ha y (star h) (fiberVanishes_star P W hh)
    have h2 := congrArg star h1
    rw [star_mul, star_zero, ← map_star, star_star] at h2
    rw [← (P.central h (star (a y))).eq]
    exact h2

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y] in
theorem isClosed_supportedAlgebra : IsClosed (supportedAlgebra P W : Set C₀(Y, B)) := by
  have h : (supportedAlgebra P W : Set C₀(Y, B)) = ⋂ y : Y, ⋂ h : C₀(P.space, ℂ),
      ⋂ _ : FiberVanishes P W y h, {f | f y * P.centerHom h = 0} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [h]
  refine isClosed_iInter fun y => isClosed_iInter fun h => isClosed_iInter fun _ =>
    isClosed_eq (Continuous.mul ?_ continuous_const) continuous_const
  have he : Continuous fun f : C₀(Y, B) => f.toBCF y :=
    (BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  exact he

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [ContinuousSMul G Y] in
theorem fiberVanishes_translate (g : G) {y : Y} {h : C₀(P.space, ℂ)}
    (hh : FiberVanishes P W y h) :
    FiberVanishes P W (g⁻¹ • y)
      (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) g⁻¹ h) := fun t ht => by
  change h ((g⁻¹)⁻¹ • t) = 0
  rw [inv_inv]
  refine hh _ ?_
  have h1 := W.smul_mem g ht
  rwa [Prod.smul_mk, smul_inv_smul] at h1

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem action_mul_center (g : G) (b : B) (h : C₀(P.space, ℂ)) :
    P.obj.alg.action g b * P.centerHom h = P.obj.alg.action g (b * P.centerHom
      (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) g⁻¹ h)) := by
  have h1 : P.obj.alg.action g⁻¹ (P.centerHom h) = P.centerHom
      (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) g⁻¹ h) :=
    P.equivariant g⁻¹ h _ fun _ => rfl
  rw [map_mul, ← h1, ← IsometricAction.mul_apply, mul_inv_cancel, IsometricAction.one_apply]

def supportedStage : SeparableCoefficientStage (sectionAction (Y := Y) P.obj) where
  algebra := supportedAlgebra P W
  closed := isClosed_supportedAlgebra P W
  separable := by
    have := P.obj.admissible.2.2
    have := UniformSpace.secondCountable_of_separable B
    exact TopologicalSpace.IsSeparable.of_separableSpace _
  invariant g f hf y h hh := by
    change P.obj.alg.action g (f (g⁻¹ • y)) * P.centerHom h = 0
    rw [action_mul_center, hf _ _ (fiberVanishes_translate P W g hh), map_zero]

instance sectionAlgebra_continuous :
    (sectionAlgebra (Y := Y) P.obj).action.StronglyContinuous :=
  sectionAction_continuous P.obj

instance sectionAlgebra_star : (sectionAlgebra (Y := Y) P.obj).action.PreservesStar :=
  (sectionAlgebra_admissible P.obj).1

instance sectionAlgebra_cstar : Fact (IsCStar ℂ (sectionAlgebra (Y := Y) P.obj).carrier) :=
  ⟨(sectionAlgebra_admissible P.obj).2.1⟩

def supportedObj : Obj.{u} ℂ G :=
  Stages.obj (A := sectionAlgebra (Y := Y) P.obj) (supportedStage P W)

def supportedInclusion : EquivHom (supportedObj P W) (sectionObj (Y := Y) P.obj) where
  toHom := Stages.incl (A := sectionAlgebra (Y := Y) P.obj) (supportedStage P W)
  equivariant _ _ := rfl

variable (E : EquivariantHilbertModule P.obj.alg.action)

def supportedVectors : Submodule ℂ C₀(Y, E.hilbert.V) where
  carrier := {v | ∀ y h, FiberVanishes P W y h → E.hilbert.right (P.centerHom h) (v y) = 0}
  zero_mem' y h _ := by
    change E.hilbert.right (P.centerHom h) 0 = 0
    rw [map_zero]
  add_mem' {a b} ha hb y h hh := by
    change E.hilbert.right (P.centerHom h) (a y + b y) = 0
    rw [map_add, ha y h hh, hb y h hh, add_zero]
  smul_mem' r a ha y h hh := by
    change E.hilbert.right (P.centerHom h) (r • a y) = 0
    rw [map_smul, ha y h hh, smul_zero]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [ContinuousSMul G Y] in
theorem isClosed_supportedVectors : IsClosed (supportedVectors P W E : Set C₀(Y, E.hilbert.V)) := by
  have h : (supportedVectors P W E : Set C₀(Y, E.hilbert.V)) = ⋂ y : Y, ⋂ h : C₀(P.space, ℂ),
      ⋂ _ : FiberVanishes P W y h, {v | E.hilbert.right (P.centerHom h) (v y) = 0} := by
    ext v
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [h]
  refine isClosed_iInter fun y => isClosed_iInter fun h => isClosed_iInter fun _ =>
    isClosed_eq ((E.hilbert.right (P.centerHom h)).continuous.comp ?_) continuous_const
  have he : Continuous fun v : C₀(Y, E.hilbert.V) => v.toBCF y :=
    (BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  exact he

omit [IsTopologicalGroup G] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem supportedVectors_act (g : G) (v : C₀(Y, E.hilbert.V))
    (hv : v ∈ supportedVectors P W E) : sectionModuleMap E g v ∈ supportedVectors P W E := by
  intro y h hh
  have h1 : P.obj.alg.action g⁻¹ (P.centerHom h) = P.centerHom
      (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := P.space) (A := ℂ) g⁻¹ h) :=
    P.equivariant g⁻¹ h _ fun _ => rfl
  have h2 := hv _ _ (fiberVanishes_translate P W g hh)
  change E.hilbert.right (P.centerHom h) (E.act g (v (g⁻¹ • y))) = 0
  have h3 : E.hilbert.right (P.centerHom h) (E.act g (v (g⁻¹ • y))) =
      E.act g (E.hilbert.right (P.obj.alg.action g⁻¹ (P.centerHom h)) (v (g⁻¹ • y))) := by
    rw [E.act_right, ← IsometricAction.mul_apply, mul_inv_cancel, IsometricAction.one_apply]
  rw [h3, h1, h2, map_zero]

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [ContinuousSMul G Y] in
theorem right_mem_supportedVectors (f : C₀(Y, B)) (v : C₀(Y, E.hilbert.V))
    (hv : v ∈ supportedVectors P W E) :
    (Suspension.c0Module P.obj.admissible.2.1 E.hilbert Y).right f v ∈
      supportedVectors P W E := fun y h hh => by
  change E.hilbert.right (P.centerHom h) (E.hilbert.right (f y) (v y)) = 0
  rw [← E.hilbert.right_mul, ← (P.central h (f y)).eq, E.hilbert.right_mul, hv y h hh, map_zero]

def sectionSubmodule : CoeffSubmodule
    (Suspension.c0Module P.obj.admissible.2.1 E.hilbert Y) C₀(Y, B) where
  coeff := NonUnitalStarAlgHom.id ℂ _
  norm_coeff _ := rfl
  vectors := supportedVectors P W E
  closed := isClosed_supportedVectors P W E
  right_mem := right_mem_supportedVectors P W E
  inner_mem x y _ _ := ⟨_, rfl⟩
  positive x _ := by
    obtain ⟨s, hs⟩ := (Suspension.c0Module P.obj.admissible.2.1 E.hilbert Y).inner_positive x
    exact ⟨s, hs⟩

def idealSubmodule : CoeffSubmodule
    (Suspension.c0Module P.obj.admissible.2.1 E.hilbert Y) (supportedObj P W).alg.carrier where
  coeff := Stages.incl (A := sectionAlgebra (Y := Y) P.obj) (supportedStage P W)
  norm_coeff _ := rfl
  vectors := supportedVectors P W E
  closed := isClosed_supportedVectors P W E
  right_mem f := right_mem_supportedVectors P W E _
  inner_mem x z _ hz := by
    refine ⟨⟨Suspension.inner0 E.hilbert Y x z, fun y h hh => ?_⟩, rfl⟩
    change E.hilbert.inner ((show C₀(Y, E.hilbert.V) from x) y)
      ((show C₀(Y, E.hilbert.V) from z) y) * P.centerHom h = 0
    rw [← E.hilbert.inner_right, hz y h hh, ← zero_smul ℂ (0 : E.hilbert.V),
      E.hilbert.inner_smul, zero_smul]
  positive x hx := by
    obtain ⟨s, hs⟩ := (Suspension.c0Module P.obj.admissible.2.1 E.hilbert Y).inner_positive x
    let q : C₀(Y, B) := Suspension.inner0 E.hilbert Y x x
    have hq : q = star s * s := hs
    have hm : s ∈ supportedAlgebra P W := fun y h hh => by
      have h1 : q y * P.centerHom h = 0 := by
        change E.hilbert.inner ((show C₀(Y, E.hilbert.V) from x) y)
          ((show C₀(Y, E.hilbert.V) from x) y) * P.centerHom h = 0
        rw [← E.hilbert.inner_right, hx y h hh, ← zero_smul ℂ (0 : E.hilbert.V),
          E.hilbert.inner_smul, zero_smul]
      have h2 : star ((show C₀(Y, B) from s) y * P.centerHom h) *
          ((show C₀(Y, B) from s) y * P.centerHom h) = 0 := by
        have h3 : star ((show C₀(Y, B) from s) y) * (show C₀(Y, B) from s) y = q y := by
          rw [hq]
          rfl
        rw [star_mul, mul_assoc, ← mul_assoc (star ((show C₀(Y, B) from s) y)), h3, h1, mul_zero]
      exact star_mul_self_eq_zero.mp h2
    exact ⟨⟨s, hm⟩, hq⟩

end Bost.Criterion.GammaLift
