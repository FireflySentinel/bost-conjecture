module

public import Bost.Amenable.HigsonKasparovDualDiracUnits
public import Bost.Amenable.HigsonKasparovDualDiracEndpoints
public import Bost.Amenable.HigsonKasparovDualDiracCompressionLimit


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

local instance factStart : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance StartCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance StartPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

omit [CompleteSpace H] in
theorem asymptoticEquivalent_dualDirac_endpoint
    (φ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (E).compacts.alg.action)
    (V : Ici (1:ℝ) → (M).adjointable) (hVs : ∀ t, IsSelfAdjoint (V t)) (hVn : ∀ t, ‖V t‖ ≤ 1)
    (hVl : ∀ x ∈ leftRange A hlinear hcocycle, Tendsto (fun t => V t*x) atTop (𝓝 x))
    (hVQ : Tendsto (fun t => V t*bottProjection (H:=H)-bottProjection (H:=H)*V t) atTop (𝓝 0))
    (hQm : bottProjection (H:=H)*bottProjection (H:=H)-bottProjection (H:=H) ∈
      leftRange A hlinear hcocycle)
    (hw : ∀ (f : C₀(openCube 1,ℂ)) (a : ULift.{u} ℂ), Tendsto (fun t =>
      dualTargetStar A hlinear hcocycle
        ((E).compactsInclusion (φ.map t (scalarCoefficientSection f a)))-
        cfc (extendZero cubeCoordinate f) (V t)*(a.down • bottProjection (H:=H))) atTop (𝓝 0))
    (s : Ici (1:ℝ) → Ici (1:ℝ))
    (hsd : Tendsto (fun t =>
      Λ (dualDiracMorphism H unitTime (bottDilationDefect (s t)))-
        V t*Λ (dualDiracMorphism H unitTime (bottDilationDefect (s t)))) atTop (𝓝 0))
    (Φ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (Bost.Analytic.sectionAction (J:=I) (hilbertAlgebraAction A)))
    (hΦ : ∀ t x r, Λ (Φ.map t x r) = cfc (extendZero cubeCoordinate (downSections x))
      (compressionElement A hlinear hcocycle V s r t)) :
    AsymptoticEquivalent φ (endpointMorphism A hlinear hcocycle Φ 1) := by
  let := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg
  have hιn (k : (E).compacts.alg.carrier) : ‖(E).compactsInclusion k‖ = ‖k‖ :=
    NonUnitalStarAlgHom.norm_map (E).compactsInclusion (E).compactsInclusion_injective k
  let Q := bottProjection (H:=H)
  let W1 : I → Ici (1:ℝ) → (M).adjointable := compressionElement A hlinear hcocycle V s
  refine asymptoticEquivalent_of_scalarSections _ _ fun f a => ?_
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h₃ := tendsto_cfc_compressionElement_one A hlinear hcocycle V hVs hVn hVl hVQ hQm s hsd f
  have h₄ : Tendsto (fun t => (show (M).adjointable from
      (E).compactsInclusion (φ.map t (scalarCoefficientSection f a)))-
      cfc (extendZero cubeCoordinate f) (V t)*(a.down • Q)) atTop (𝓝 0) := hw f a
  have h₅ := h₄.sub (h₃.const_smul a.down)
  rw [smul_zero,sub_zero] at h₅
  have h₆ := h₅.norm
  rw [norm_zero] at h₆
  refine h₆.congr fun t => ?_
  refine Eq.trans ?_ (hιn _)
  refine congrArg norm ?_
  have he : (show (M).adjointable from (E).compactsInclusion
      ((endpointMorphism A hlinear hcocycle Φ 1).map t (scalarCoefficientSection f a))) =
      a.down • cfc (extendZero cubeCoordinate f) (W1 1 t) := by
    change Λ (Φ.map t (scalarCoefficientSection f a) 1) = _
    rw [hΦ]
    have hd : downSections (scalarCoefficientSection f a) = a.down • f :=
      ZeroAtInftyContinuousMap.ext fun y => by
        change f y*a.down = a.down*f y
        rw [mul_comm]
    refine (congrArg (fun z => cfc (extendZero cubeCoordinate z) (W1 1 t)) hd).trans ?_
    exact map_smul (cubeCalculus (W1 1 t)
      (compressionElement_selfAdjoint A hlinear hcocycle V s 1 t)) a.down f
  change _ = (show (M).adjointable from
      (E).compactsInclusion (φ.map t (scalarCoefficientSection f a)-
        (endpointMorphism A hlinear hcocycle Φ 1).map t (scalarCoefficientSection f a)))
  have hsub : (show (M).adjointable from
      (E).compactsInclusion (φ.map t (scalarCoefficientSection f a)-
        (endpointMorphism A hlinear hcocycle Φ 1).map t (scalarCoefficientSection f a))) =
      (show (M).adjointable from
        (E).compactsInclusion (φ.map t (scalarCoefficientSection f a)))-
      (show (M).adjointable from (E).compactsInclusion
        ((endpointMorphism A hlinear hcocycle Φ 1).map t (scalarCoefficientSection f a))) :=
    congrArg (dualTargetStar A hlinear hcocycle)
      (map_sub (E).compactsInclusion _ _) |>.trans
        (map_sub (dualTargetStar A hlinear hcocycle) _ _)
  rw [hsub,he,mul_smul_comm]
  change (show (M).adjointable from
      (E).compactsInclusion (φ.map t (scalarCoefficientSection f a)))-
    a.down • (cfc (extendZero cubeCoordinate f) (V t)*Q)-
    a.down • (cfc (extendZero cubeCoordinate f) (W1 1 t)-
      cfc (extendZero cubeCoordinate f) (V t)*Q) =
    (show (M).adjointable from
        (E).compactsInclusion (φ.map t (scalarCoefficientSection f a)))-
      a.down • cfc (extendZero cubeCoordinate f) (W1 1 t)
  rw [smul_sub]
  abel

end Bost.Amenable.HigsonKasparov
