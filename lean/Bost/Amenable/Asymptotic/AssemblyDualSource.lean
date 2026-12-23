module

public import Bost.Amenable.Asymptotic.HomotopyCompose
public import Bost.Amenable.Asymptotic.EndpointSymbol
public import Bost.Amenable.Asymptotic.MultiplierExtension
public import Bost.Amenable.HigsonKasparovDualDiracEta
public import Bost.Amenable.HigsonKasparovDualDiracUnits
public import Bost.Amenable.Asymptotic.UnitTransport

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement Bost.Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Λ" => hilbertLeft A hlinear hcocycle
local notation "E" => dualDiracTarget A hlinear hcocycle

local instance factDualSource : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance dualSourceCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance dualSourceStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

local instance dualSourceCompacts : NonUnitalCStarAlgebra (E).compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg

omit [CompleteSpace H] in
theorem selfLeftAdjointable_eq_hilbertLeft (a : HilbertAlgebra H) :
    selfLeftAdjointable (C := HilbertAlgebra H) a = Λ a :=
  Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

def compactLeftEquiv : HilbertAlgebra H ≃⋆ₐ[ℂ] (E).compacts.alg.carrier :=
  StarAlgEquiv.ofBijective (compactLeft A hlinear hcocycle) ⟨fun a b h =>
    injective_hilbertLeft A hlinear hcocycle
      (congrArg (fun k => dualTargetStar A hlinear hcocycle ((E).compactsInclusion k)) h),
    fun k => by
      obtain ⟨a, ha⟩ := mem_leftRange_of_compact A hlinear hcocycle
        (dualTargetStar A hlinear hcocycle ((E).compactsInclusion k))
        (((E).mem_range_compactsInclusion ((E).compactsInclusion k)).mp ⟨k, rfl⟩)
      refine ⟨a, (E).compactsInclusion_injective (Subtype.ext ?_)⟩
      exact congrArg Subtype.val ha⟩

def compactLeftInverse : (E).compacts.alg.carrier →⋆ₙₐ[ℂ] HilbertAlgebra H :=
  NonUnitalStarAlgHom.ofClass (compactLeftEquiv A hlinear hcocycle).symm

omit [CompleteSpace H] in
theorem compactLeft_inverse (k : (E).compacts.alg.carrier) :
    compactLeft A hlinear hcocycle (compactLeftInverse A hlinear hcocycle k) = k :=
  (compactLeftEquiv A hlinear hcocycle).apply_symm_apply k

omit [CompleteSpace H] in
theorem inverse_compactLeft (a : HilbertAlgebra H) :
    compactLeftInverse A hlinear hcocycle (compactLeft A hlinear hcocycle a) = a :=
  (compactLeftEquiv A hlinear hcocycle).symm_apply_apply a

omit [CompleteSpace H] in
theorem selfLeftHom_compactLeftInverse (k : (E).compacts.alg.carrier) :
    selfLeftHom (C := HilbertAlgebra H) (compactLeftInverse A hlinear hcocycle k) =
      dualTargetStar A hlinear hcocycle ((E).compactsInclusion k) := by
  conv_rhs => rw [← compactLeft_inverse A hlinear hcocycle k]
  exact Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

omit [CompleteSpace H] in
theorem compactLeftInverse_equivariant (g : G) (k : (E).compacts.alg.carrier) :
    compactLeftInverse A hlinear hcocycle ((E).compacts.alg.action g k) =
      hilbertAlgebraAction A g (compactLeftInverse A hlinear hcocycle k) := by
  conv_lhs => rw [← compactLeft_inverse A hlinear hcocycle k,
    ← compactLeft_equivariant A hlinear hcocycle, inverse_compactLeft]

include A hlinear hcocycle in
omit [CompleteSpace H] in
theorem exists_bottProjection_square :
    ∃ c : HilbertAlgebra H, bottProjection (H := H) * bottProjection (H := H) -
      bottProjection (H := H) = selfLeftAdjointable (C := HilbertAlgebra H) c := by
  let c := dualDiracOddCycle A hlinear hcocycle
  let Q := bottProjection (H := H)
  have hone : unitRepresentation (G := G) (H := H) (ULift.up 1 : ULift.{u} ℂ) = 1 :=
    one_smul ℂ _
  have h : unitRepresentation (G := G) (H := H) (ULift.up 1 : ULift.{u} ℂ) * (Q * Q - Q) =
      Q * Q - Q := by
    rw [hone, one_mul]
  obtain ⟨b, hb⟩ := mem_leftRange_of_compact A hlinear hcocycle (Q * Q - Q)
    (h ▸ c.compact_square (ULift.up 1 : ULift.{u} ℂ))
  exact ⟨b, hb.symm.trans (selfLeftAdjointable_eq_hilbertLeft A hlinear hcocycle b).symm⟩

include hlinear hcocycle in
omit [CompleteSpace H] in
theorem exists_translate_bottProjection (g : G) :
    ∃ c : HilbertAlgebra H, (selfEquivariantModule (hilbertAlgebraAction A)).translate g
      (bottProjection (H := H)) - bottProjection (H := H) =
        selfLeftAdjointable (C := HilbertAlgebra H) c := by
  refine ⟨(1 / 2 : ℂ) • bottEquivarianceElement A g, ?_⟩
  rw [selfLeftAdjointable_eq_hilbertLeft A hlinear hcocycle, map_smul]
  exact translate_bottProjection A hlinear hcocycle g

include hlinear hcocycle in
omit [CompleteSpace H] in
theorem continuous_translate_bottProjection :
    Continuous fun g : G => (selfEquivariantModule (hilbertAlgebraAction A)).translate g
      (bottProjection (H := H)) := by
  have h (g : G) : (selfEquivariantModule (hilbertAlgebraAction A)).translate g
      (bottProjection (H := H)) =
        (1 / 2 : ℂ) • Λ (bottEquivarianceElement A g) + bottProjection (H := H) :=
    sub_eq_iff_eq_add.mp (translate_bottProjection A hlinear hcocycle g)
  have hc : Continuous (Λ) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun f =>
      (NonUnitalStarAlgHom.norm_apply_le _ f).trans_eq (one_mul _).symm
  exact ((((hc.comp (continuous_bottEquivarianceElement A hcocycle)).const_smul
    (1 / 2 : ℂ)).add continuous_const).congr fun g => (h g).symm)

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [CompleteSpace H] in
include hlinear in
theorem exists_dualSource_units :
    ∃ (u : QuasicentralUnit (hilbertAlgebraAction A)
        (selfLeftHom (C := HilbertAlgebra H)) {bottProjection (H := H)})
      (φ₀ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
        (hilbertAlgebraAction A)),
      (∀ x : Susp 1 (dualUnit.{u,v} G).alg.carrier, Tendsto (fun t =>
        selfLeftHom (C := HilbertAlgebra H) (φ₀.map t x) -
          cfc (extendZero cubeCoordinate (unitSymbol x))
            (selfLeftHom (C := HilbertAlgebra H) (u.unit t)) * bottProjection (H := H))
        atTop (𝓝 0)) ∧
      Relation.EqvGen (fun a b => Nonempty (Bost.Asymptotic.Homotopy a b))
        (dualDiracPrecomposed A hcocycle) φ₀ := by
  let c := dualDiracOddCycle A hlinear hcocycle
  obtain ⟨φ, hφ⟩ := c.exists_isEta
  have hchain := eqvGen_dualDirac_eta A hlinear hcocycle φ hφ
  obtain ⟨w', hw⟩ := hφ
  let w : QuasicentralUnit (E).compacts.alg.action (E).compactsInclusion c.centralSet := w'
  change ∀ (f : C₀(openCube 1, ℂ)) (a : ULift.{u} ℂ), Tendsto (fun t =>
    (E).compactsInclusion (φ.map t (scalarCoefficientSection f a)) -
      cfc (extendZero cubeCoordinate f) ((E).compactsInclusion (w.unit t)) *
        (show (E).module.hilbert.adjointable from c.product a))
    atTop (𝓝 0) at hw
  let _ : (E).compacts.alg.action.StronglyContinuous := (E).compacts.continuous
  let Q := bottProjection (H := H)
  let ρ := compactLeftInverse A hlinear hcocycle
  have hone : unitRepresentation (G := G) (H := H) (ULift.up 1 : ULift.{u} ℂ) = 1 :=
    one_smul ℂ _
  have hP : (show (E).module.hilbert.adjointable from Q) ∈ c.centralSet := by
    refine Or.inr ⟨(ULift.up 1 : ULift.{u} ℂ), ?_⟩
    change unitRepresentation (G := G) (H := H) (ULift.up 1 : ULift.{u} ℂ) * Q = Q
    rw [hone, one_mul]
  obtain ⟨u, hu⟩ := Bost.Asymptotic.exists_transported_unit (E).compacts.alg.action
    (hilbertAlgebraAction A) (E).compactsInclusion (E).compactsInclusion_injective
    (dualTargetStar A hlinear hcocycle) (fun _ => rfl) ρ
    (compactLeftInverse_equivariant A hlinear hcocycle) (compactLeft A hlinear hcocycle)
    (inverse_compactLeft A hlinear hcocycle) (selfLeftHom (C := HilbertAlgebra H))
    (selfLeftHom_compactLeftInverse A hlinear hcocycle) (fun g => ⇑(translateStar A g))
    (fun g k => congrArg (dualTargetStar A hlinear hcocycle)
      ((E).compactsInclusion_equivariant g k).symm) w hP Q rfl
  refine ⟨u, φ.compHom ρ (compactLeftInverse_equivariant A hlinear hcocycle), fun x => ?_, ?_⟩
  · have hx : scalarCoefficientSection (unitSymbol x) (ULift.up 1 : ULift.{u} ℂ) = x :=
      ZeroAtInftyContinuousMap.ext fun z => ULift.ext (mul_one _)
    have hwx : Tendsto (fun t => (E).compactsInclusion (φ.map t x) -
        cfc (extendZero cubeCoordinate (unitSymbol x)) ((E).compactsInclusion (w.unit t)) *
          (show (E).module.hilbert.adjointable from c.product (ULift.up 1))) atTop (𝓝 0) :=
      (hw (unitSymbol x) (ULift.up 1)).congr fun t =>
        congrArg (fun z => (E).compactsInclusion (φ.map t z) -
          cfc (extendZero cubeCoordinate (unitSymbol x)) ((E).compactsInclusion (w.unit t)) *
            (show (E).module.hilbert.adjointable from c.product (ULift.up 1))) hx
    have h := hu (extendZero cubeCoordinate (unitSymbol x))
      (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate (unitSymbol x))
      (fun t => (E).compactsInclusion (φ.map t x))
      (show (E).module.hilbert.adjointable from c.product (ULift.up 1)) hwx
    have hz : dualTargetStar A hlinear hcocycle
        (show (E).module.hilbert.adjointable from c.product (ULift.up 1)) = Q := by
      refine Subtype.ext ?_
      change ((ULift.up 1 : ULift.{u} ℂ).down • (1 : (M).adjointable)).val * Q.val = Q.val
      rw [show (ULift.up 1 : ULift.{u} ℂ).down • (1 : (M).adjointable) = 1 from one_smul ℂ _]
      rfl
    rw [hz] at h
    exact h.congr fun t => congrArg (fun z => z -
      cfc (extendZero cubeCoordinate (unitSymbol x))
        (selfLeftHom (C := HilbertAlgebra H) (u.unit t)) * Q)
      (selfLeftHom_compactLeftInverse A hlinear hcocycle (φ.map t x)).symm
  · have h := eqvGen_compHom ρ (compactLeftInverse_equivariant A hlinear hcocycle) hchain
    have e : (dualDiracSuspension A hlinear hcocycle).compHom ρ
        (compactLeftInverse_equivariant A hlinear hcocycle) =
          dualDiracPrecomposed A hcocycle := by
      exact AsymptoticMorphism.eq_of_map_eq fun t a => inverse_compactLeft A hlinear hcocycle _
    rw [e] at h
    exact .symm _ _ h

end Bost.Amenable.HigsonKasparov
