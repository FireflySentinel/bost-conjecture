module

public import Bost.LocallyCompact.HaarFrameProjection
public import Bost.LocallyCompact.HaarSmoothFamily

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Bost.Analytic Bost.An.Rows

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 A V : Type*} {ι G : Type} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "ν" => HaarLabel.measure μ

def taggedFamilyWeight (p : B) : HaarFamilyWeight (ι := ι) (A := V) ν
    (∫ g, ‖taggedCoefficient α p g‖ ∂ν) where
  act _ g := (P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).restrictScalars ℝ
  measured _ a := (P.continuous_homogeneous_apply a).comp_stronglyMeasurable
    ((HaarLabel.continuous_groupValue.comp_stronglyMeasurable HaarLabel.stronglyMeasurable_id).prodMk
      (stronglyMeasurable_taggedCoefficient α p))
  bound _ g := ‖taggedCoefficient α p g‖
  integrable _ := (integrable_taggedCoefficient α p).norm
  nonneg := integral_nonneg (fun _ => norm_nonneg _)
  mass_le _ := le_rfl
  op_norm_le _ g := by simpa only [ContinuousLinearMap.norm_restrictScalars] using P.homogeneous_bound g.groupValue (taggedCoefficient α p g)

omit [CompleteSpace V] in
theorem smooth_frameProjection_family (p : B) (c : ι → G) (f : ι × G → (ℤ → ℝ) → V)
    (hf : SmoothFamily f) (hm : ∀ v i, Continuous fun g => f (i,g) v) :
    SmoothFamily fun i v => frameProjection α P p (fun g => f (i,g) v) (c i) := by
  let q : ι × HaarLabel G → ι × G := fun z => (z.1,nextFrame (c z.1) z.2)
  have hsm (v : ℤ → ℝ) (i : ι) : StronglyMeasurable fun g => f (q (i,g)) v :=
    ((hm v i).comp (continuous_nextFrame (c i))).comp_stronglyMeasurable HaarLabel.stronglyMeasurable_id
  exact (taggedFamilyWeight α P p).smooth (hf.reindex q) hsm

end Bost.LocallyCompact.HaarWords
