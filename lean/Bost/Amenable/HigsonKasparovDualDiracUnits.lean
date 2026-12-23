module

public import Bost.Amenable.HigsonKasparovDualDiracUnit
public import Bost.Amenable.Asymptotic.EtaClass
public import Bost.Amenable.HigsonKasparovEtaTransfer

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Λ" => hilbertLeft A hlinear hcocycle
local notation "E" => dualDiracTarget A hlinear hcocycle

local instance factUnits : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance UnitsCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance UnitsPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

def dualTargetStar : (E).module.hilbert.adjointable →⋆ₐ[ℂ] (M).adjointable where
  toFun T := ⟨T.val,T.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' T := Subtype.ext (((M).isAdjoint_star ⟨T.val,T.property⟩).unique
    ((E).module.hilbert.isAdjoint_star T)).symm

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [CompleteSpace H] [T2Space G] [SecondCountableTopology G] in
theorem exists_dualDiracUnits
    (φ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (dualDiracOddCycle A hlinear hcocycle).target.compacts.alg.action)
    (hφ : (dualDiracOddCycle A hlinear hcocycle).IsEta φ) :
    ∃ V : Ici (1:ℝ) → (M).adjointable, (∀ t, IsSelfAdjoint (V t)) ∧ (∀ t, ‖V t‖ ≤ 1) ∧
      (∀ t, V t ∈ leftRange A hlinear hcocycle) ∧ Continuous V ∧
      (∀ x ∈ leftRange A hlinear hcocycle, Tendsto (fun t => V t*x) atTop (𝓝 x)) ∧
      Tendsto (fun t => V t*bottProjection (H:=H)-bottProjection (H:=H)*V t) atTop (𝓝 0) ∧
      (∀ g : G, Tendsto (fun t => translateStar A g (V t)-V t) atTop (𝓝 0)) ∧
      (∀ ε > 0, ∀ᶠ g in 𝓝 (1:G), ∀ t, ‖translateStar A g (V t)-V t‖ ≤ ε) ∧
      bottProjection (H:=H)*bottProjection (H:=H)-bottProjection (H:=H) ∈
        leftRange A hlinear hcocycle ∧
      ∀ (f : C₀(openCube 1,ℂ)) (a : ULift.{u} ℂ), Tendsto (fun t =>
        dualTargetStar A hlinear hcocycle
          ((E).compactsInclusion (φ.map t (scalarCoefficientSection f a)))-
          cfc (extendZero cubeCoordinate f) (V t)*(a.down • bottProjection (H:=H)))
        atTop (𝓝 0) := by
  let c := dualDiracOddCycle A hlinear hcocycle
  obtain ⟨w',hw⟩ := hφ
  let w : QuasicentralUnit (E).compacts.alg.action (E).compactsInclusion c.centralSet := w'
  change ∀ (f : C₀(openCube 1,ℂ)) (a : ULift.{u} ℂ), Tendsto (fun t =>
    (E).compactsInclusion (φ.map t (scalarCoefficientSection f a))-
      cfc (extendZero cubeCoordinate f) ((E).compactsInclusion (w.unit t)) *
        (show (E).module.hilbert.adjointable from c.product a))
    atTop (𝓝 0) at hw
  let _ := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg
  let _ : (E).compacts.alg.action.StronglyContinuous := (E).compacts.continuous
  let Q := bottProjection (H:=H)
  have hone : unitRepresentation (G:=G) (H:=H) (ULift.up 1 : ULift.{u} ℂ) = 1 := one_smul ℂ _
  have hP : (show (E).module.hilbert.adjointable from Q) ∈ c.centralSet := by
    refine Or.inr ⟨(ULift.up 1 : ULift.{u} ℂ),?_⟩
    change unitRepresentation (G:=G) (H:=H) (ULift.up 1 : ULift.{u} ℂ)*Q = Q
    rw [hone,one_mul]
  obtain ⟨V,hV,hVs,hVn,hVc,hVl,hVQ,hVg,hVu,hVf⟩ := Bost.Asymptotic.exists_transferred_units
    (E).compacts.alg.action (E).compactsInclusion (E).compactsInclusion_injective
    (dualTargetStar A hlinear hcocycle) (fun _ => rfl) (fun g => ⇑(translateStar A g))
    (fun g k => congrArg (dualTargetStar A hlinear hcocycle)
      ((E).compactsInclusion_equivariant g k).symm) w hP
  have hVm (t) : V t ∈ leftRange A hlinear hcocycle := by
    rw [hV]
    exact mem_leftRange_of_compact A hlinear hcocycle _
      (((E).mem_range_compactsInclusion ((E).compactsInclusion (w.unit t))).mp ⟨w.unit t,rfl⟩)
  have hVl' : ∀ x ∈ leftRange A hlinear hcocycle, Tendsto (fun t => V t*x) atTop (𝓝 x) := by
    rintro _ ⟨a,rfl⟩
    exact hVl (compactLeft A hlinear hcocycle a)
  have hQm : Q*Q-Q ∈ leftRange A hlinear hcocycle := by
    refine mem_leftRange_of_compact A hlinear hcocycle _ ?_
    have h : unitRepresentation (G:=G) (H:=H) (ULift.up 1 : ULift.{u} ℂ)*(Q*Q-Q) = Q*Q-Q := by
      rw [hone,one_mul]
    exact h ▸ c.compact_square (ULift.up 1 : ULift.{u} ℂ)
  refine ⟨V,hVs,hVn,hVm,hVc,hVl',hVQ,hVg,hVu,hQm,fun f a => ?_⟩
  have hz : dualTargetStar A hlinear hcocycle
      (show (E).module.hilbert.adjointable from c.product a) = a.down • Q := by
    refine Subtype.ext ?_
    change (a.down • (1 : (M).adjointable)).val*Q.val = (a.down • Q).val
    exact congrArg Subtype.val (show (a.down • (1 : (M).adjointable))*Q = a.down • Q by
      rw [smul_mul_assoc,one_mul])
  have h := hVf (extendZero cubeCoordinate f)
    (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f)
    (fun t => (E).compactsInclusion (φ.map t (scalarCoefficientSection f a)))
    (show (E).module.hilbert.adjointable from c.product a) (hw f a)
  rw [hz] at h
  exact h

end Bost.Amenable.HigsonKasparov
