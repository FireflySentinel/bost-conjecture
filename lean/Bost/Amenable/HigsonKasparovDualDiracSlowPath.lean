module

public import Bost.Amenable.HigsonKasparovDualDiracPaths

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

local instance factSlowPath : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance SlowPathCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance SlowPathPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

omit [CompleteSpace H] in
theorem exists_dualDiracSlowPath (s : Ici (1:ℝ) → Ici (1:ℝ)) (hsc : Continuous s)
    (hst : Tendsto s atTop atTop) :
    ∃ Ψ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
        (Bost.Analytic.sectionAction (J:=I) (hilbertAlgebraAction A)),
      ∀ t x r, Λ (Ψ.map t x r) = cfc (extendZero cubeCoordinate (downSections x))
        (1-dilatedProjection A hlinear hcocycle (slowPath s r t)) := by
  let Qs : Ici (1:ℝ) → (M).adjointable := dilatedProjection A hlinear hcocycle
  have hQs (θ) : IsSelfAdjoint (Qs θ) := dilatedProjection_selfAdjoint A hlinear hcocycle θ
  have hQsn (θ) : ‖Qs θ‖ ≤ 2 := norm_dilatedProjection_le A hlinear hcocycle θ
  have hQsc (X : Type) [TopologicalSpace X] (θ : X → Ici (1:ℝ)) (hθ : Continuous θ) :
      Continuous fun x => Qs (θ x) :=
    (continuous_dilatedProjection A hlinear hcocycle id continuous_bottDilationDefect).comp hθ
  let sp : I → Ici (1:ℝ) → Ici (1:ℝ) := slowPath s
  have hspc : Continuous fun p : I × Ici (1:ℝ) => sp p.1 p.2 := by
    have hr : Continuous fun p : I × Ici (1:ℝ) => (p.1:ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h₁ : Continuous fun p : I × Ici (1:ℝ) => (s p.2 : ℝ) :=
      continuous_subtype_val.comp (hsc.comp continuous_snd)
    have h₂ : Continuous fun p : I × Ici (1:ℝ) => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (((continuous_const.sub hr).mul h₁).add (hr.mul h₂)).subtype_mk _
  let W2 : I → Ici (1:ℝ) → (M).adjointable := fun r t => 1-Qs (sp r t)
  have hτn (g : G) (b : (M).adjointable) : ‖translateStar A g b‖ = ‖b‖ := norm_translate A g b
  have hτm := translateStar_mul A
  have hβ (g : G) (k : HilbertAlgebra H) :
      Λ (hilbertAlgebraAction A g k) = translateStar A g (Λ k) :=
    (hilbertLeft_translate A hlinear hcocycle g k).symm
  have hQt (g : G) (θ : Ici (1:ℝ)) :
      ‖translateStar A g (Qs θ)-Qs θ‖ ≤ ‖A.cocycle g‖/(θ:ℝ) :=
    norm_translate_dilatedProjection_sub_le A hlinear hcocycle g θ
  have hκ := eventually_norm_cocycle_le A hcocycle
  have hdiv := norm_cocycle_div_le A
  have hbig := eventually_norm_cocycle_div_le A hst
  have h29 (r t) : ‖W2 r t‖ ≤ 9 := by
    refine (norm_sub_le _ _).trans ?_
    have h : ‖(1 : (M).adjointable)‖ ≤ 1 := by
      change ‖ContinuousLinearMap.id ℂ (HilbertAlgebra H)‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    linarith [hQsn (sp r t)]
  have hW2t (g : G) (r t) :
      ‖translateStar A g (W2 r t)-W2 r t‖ ≤ ‖A.cocycle g‖/(sp r t : ℝ) := by
    change ‖translateStar A g (1-Qs (sp r t))-(1-Qs (sp r t))‖ ≤ _
    rw [map_sub,map_one,sub_sub_sub_cancel_left,norm_sub_rev]
    exact hQt g (sp r t)
  obtain ⟨Ψ,hΨ⟩ := exists_cubePath (Λ) (injective_hilbertLeft A hlinear hcocycle)
    (translateStar A) hτn hτm (hilbertAlgebraAction A) hβ
    (suspensionAction (dualUnit.{u,v} G).alg.action 1) (suspensionAction_dualUnit) W2
    (fun r t => (IsSelfAdjoint.one _).sub (hQs _)) h29
    (continuous_const.sub (hQsc _ (fun p : I × Ici (1:ℝ) => sp p.1 p.2) hspc))
    (fun f r t => cfc_complement_mem A hlinear hcocycle (sp r t) f)
    (fun g ε hε => by
      filter_upwards [hbig g ε hε] with t h r
      refine (hW2t g r t).trans (h (sp r t) ?_)
      change min (s t:ℝ) (t:ℝ) ≤ (1-(r:ℝ))*(s t:ℝ)+(r:ℝ)*(t:ℝ)
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (s t:ℝ) t)
        (sub_nonneg.mpr r.property.2),
        mul_le_mul_of_nonneg_left (min_le_right (s t:ℝ) t) r.property.1])
    (fun ε hε => by
      filter_upwards [hκ ε hε] with g h r t
      exact (hW2t g r t).trans ((hdiv g _).trans h))
  exact ⟨Ψ,hΨ⟩

end Bost.Amenable.HigsonKasparov
