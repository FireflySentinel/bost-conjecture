module

public import Bost.Amenable.HigsonKasparovDualDiracCompressionTranslate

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

local instance factCompression : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance CompressionCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance CompressionPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

omit [CompleteSpace H] in
theorem exists_dualDiracCompressionPath (V : Ici (1:ℝ) → (M).adjointable)
    (hVs : ∀ t, IsSelfAdjoint (V t))
    (hVn : ∀ t, ‖V t‖ ≤ 1) (hVm : ∀ t, V t ∈ leftRange A hlinear hcocycle) (hVc : Continuous V)
    (hVg : ∀ g : G, Tendsto (fun t => translateStar A g (V t)-V t) atTop (𝓝 0))
    (hVu : ∀ ε > 0, ∀ᶠ g in 𝓝 (1:G), ∀ t, ‖translateStar A g (V t)-V t‖ ≤ ε)
    (s : Ici (1:ℝ) → Ici (1:ℝ)) (hsc : Continuous s) (hst : Tendsto s atTop atTop) :
    ∃ Φ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
        (Bost.Analytic.sectionAction (J:=I) (hilbertAlgebraAction A)),
      ∀ t x r, Λ (Φ.map t x r) = cfc (extendZero cubeCoordinate (downSections x))
        (compressionElement A hlinear hcocycle V s r t) := by
  have hβ (g : G) (k : HilbertAlgebra H) :
      Λ (hilbertAlgebraAction A g k) = translateStar A g (Λ k) :=
    (hilbertLeft_translate A hlinear hcocycle g k).symm
  have hQt (g : G) (θ : Ici (1:ℝ)) :
      ‖translateStar A g (dilatedProjection A hlinear hcocycle θ)-
        dilatedProjection A hlinear hcocycle θ‖ ≤ ‖A.cocycle g‖/(θ:ℝ) :=
    norm_translate_dilatedProjection_sub_le A hlinear hcocycle g θ
  exact exists_cubePath (Λ) (injective_hilbertLeft A hlinear hcocycle)
    (translateStar A) (norm_translate A) (translateStar_mul A) (hilbertAlgebraAction A) hβ
    (suspensionAction (dualUnit.{u,v} G).alg.action 1) (suspensionAction_dualUnit)
    (compressionElement A hlinear hcocycle V s)
    (compressionElement_selfAdjoint A hlinear hcocycle V s)
    (norm_compressionElement_le A hlinear hcocycle V hVs hVn s)
    (continuous_compressionElement A hlinear hcocycle V hVs hVn hVc s hsc)
    (fun f r t => cfc_compression_mem A hlinear hcocycle hVs hVn hVm (s t) r t f)
    (fun g ε hε => by
      obtain ⟨δ,hδ,hm⟩ := exists_cfc_modulus continuous_complementRoot zero_le_one
        (show 0 < ε/16 by positivity)
      filter_upwards [Metric.tendsto_nhds.mp (hVg g) δ hδ,
        eventually_norm_cocycle_div_le A hst g (ε/8) (by positivity)] with t h₁ h₂ r
      rw [dist_zero_right] at h₁
      refine (norm_translate_compressionElement_sub_le A hlinear hcocycle V hVs hVn s g r t
        (fun a b ha hb han hbn hab => hm _ a b ha hb han hbn hab) h₁.le
        ((hQt g (s t)).trans (h₂ (s t) (min_le_left _ _)))).trans (by linarith))
    (fun ε hε => by
      obtain ⟨δ,hδ,hm⟩ := exists_cfc_modulus continuous_complementRoot zero_le_one
        (show 0 < ε/16 by positivity)
      filter_upwards [hVu δ hδ,eventually_norm_cocycle_le A hcocycle (ε/8) (by positivity)]
        with g h₁ h₂ r t
      exact (norm_translate_compressionElement_sub_le A hlinear hcocycle V hVs hVn s g r t
        (fun a b ha hb han hbn hab => hm _ a b ha hb han hbn hab) (h₁ t)
        ((hQt g (s t)).trans ((norm_cocycle_div_le A g (s t)).trans h₂))).trans (by linarith))

end Bost.Amenable.HigsonKasparov
