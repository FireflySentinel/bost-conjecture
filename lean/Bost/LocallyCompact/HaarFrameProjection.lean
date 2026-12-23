module

public import Bost.LocallyCompact.HaarPathVectorTest
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Topology

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

variable (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

def nextFrame (c : G) (g : HaarLabel G) : G := c * HaarLabel.groupValue g

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_nextFrame (c : G) : Continuous (nextFrame c : HaarLabel G → G) :=
  continuous_const.mul HaarLabel.continuous_groupValue

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
    [α.StronglyContinuous] in
private theorem continuous_taggedHomogeneous :
    Continuous (fun z : HaarLabel G × A₁ × V => P.homogeneous (HaarLabel.groupValue z.1) z.2.1 z.2.2) :=
  ((taggedRepresentationLinear α P).continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
    (P.continuous_group.comp ((HaarLabel.continuous_groupValue.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

omit [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] in
theorem integrable_taggedFrameDensity (p : B) {F : G → V} (hF : Continuous F) {M : ℝ}
    (hM : ∀ c, ‖F c‖ ≤ M) (c : G) :
    Integrable (fun g => P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) (F (nextFrame c g)))
      (HaarLabel.measure μ) := by
  have h : StronglyMeasurable fun g => F (nextFrame c g) :=
    (hF.comp (continuous_nextFrame c)).comp_stronglyMeasurable HaarLabel.stronglyMeasurable_id
  refine ((integrable_taggedCoefficient α p).norm.mul_const M).mono'
    ((continuous_taggedHomogeneous α P).comp_stronglyMeasurable
      (HaarLabel.stronglyMeasurable_id.prodMk ((stronglyMeasurable_taggedCoefficient α p).prodMk h))).aestronglyMeasurable ?_
  exact ae_of_all _ fun g => ((P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).le_opNorm _).trans
    (mul_le_mul (P.homogeneous_bound _ _) (hM _) (norm_nonneg _) (norm_nonneg _))

def frameProjection (p : B) (F : G → V) (c : G) : V :=
  ∫ g, P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g) (F (nextFrame c g)) ∂HaarLabel.measure μ

theorem continuous_frameProjection (p : B) {F : G → V} (hF : Continuous F) {M : ℝ}
    (hM : ∀ c, ‖F c‖ ≤ M) : Continuous (frameProjection α P p F) := by
  apply continuous_of_dominated (bound := fun g => ‖taggedCoefficient α p g‖*M)
  · exact fun c => (integrable_taggedFrameDensity α P p hF hM c).aestronglyMeasurable
  · exact fun c => ae_of_all _ fun g =>
      ((P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).le_opNorm _).trans
        (mul_le_mul (P.homogeneous_bound _ _) (hM _) (norm_nonneg _) (norm_nonneg _))
  · exact (integrable_taggedCoefficient α p).norm.mul_const M
  · refine ae_of_all _ fun g => ?_
    exact (P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).continuous.comp
      (hF.comp (continuous_id.mul continuous_const))

theorem norm_frameProjection_le (p : B) {F : G → V} (hF : Continuous F) {M : ℝ}
    (hM : ∀ c, ‖F c‖ ≤ M) (c : G) :
    ‖frameProjection α P p F c‖ ≤ (∫ g, ‖taggedCoefficient α p g‖ ∂HaarLabel.measure μ)*M := by
  unfold frameProjection
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine integral_mono (integrable_taggedFrameDensity α P p hF hM c).norm
    ((integrable_taggedCoefficient α p).norm.mul_const M) (fun g => ?_)
  exact ((P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)).le_opNorm _).trans
    (mul_le_mul (P.homogeneous_bound _ _) (hM _) (norm_nonneg _) (norm_nonneg _))

theorem frameProjection_idem (p : B) (hp : p*p = p) {F : G → V} (hF : Continuous F) {M : ℝ}
    (hM : ∀ c, ‖F c‖ ≤ M) (c : G) :
    frameProjection α P p (frameProjection α P p F) c = frameProjection α P p F c := by
  let K := fun g => P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)
  let v := fun z : HaarLabel G × HaarLabel G => K z.1 (K z.2 (F (nextFrame (nextFrame c z.1) z.2)))
  let ξ := HaarLabel.measure μ
  have hν : Integrable (taggedCoefficient α p) ξ := integrable_taggedCoefficient α p
  have hv : Integrable v (ξ.prod ξ) := by
    have hcont : Continuous (fun z : (HaarLabel G × HaarLabel G) × (A₁ × A₁) =>
        P.homogeneous (HaarLabel.groupValue z.1.1) z.2.1
          (P.homogeneous (HaarLabel.groupValue z.1.2) z.2.2 (F (nextFrame (nextFrame c z.1.1) z.1.2)))) := by
      have hF' : Continuous (fun z : (HaarLabel G × HaarLabel G) × (A₁ × A₁) =>
          F (nextFrame (nextFrame c z.1.1) z.1.2)) := by
        let T := (HaarLabel G × HaarLabel G) × (A₁ × A₁)
        have h₁ : Continuous (fun z : T => HaarLabel.groupValue z.1.1) :=
          HaarLabel.continuous_groupValue.comp (continuous_fst.comp continuous_fst)
        have h₂ : Continuous (fun z : T => HaarLabel.groupValue z.1.2) :=
          HaarLabel.continuous_groupValue.comp (continuous_snd.comp continuous_fst)
        exact hF.comp ((continuous_const.mul h₁).mul h₂)
      exact (continuous_taggedHomogeneous α P).comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk ((continuous_taggedHomogeneous α P).comp
          ((continuous_snd.comp continuous_fst).prodMk ((continuous_snd.comp continuous_snd).prodMk hF')))))
    have hsm : StronglyMeasurable v := hcont.comp_stronglyMeasurable
      (((HaarLabel.stronglyMeasurable_id.comp_measurable measurable_fst).prodMk
        (HaarLabel.stronglyMeasurable_id.comp_measurable measurable_snd)).prodMk
        (((stronglyMeasurable_taggedCoefficient α p).comp_measurable measurable_fst).prodMk
          ((stronglyMeasurable_taggedCoefficient α p).comp_measurable measurable_snd)))
    refine ((hν.norm.mul_prod hν.norm).mul_const M).mono' hsm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hv' := (K z.1).le_opNorm (K z.2 (F (nextFrame (nextFrame c z.1) z.2)))
    have hK (g : HaarLabel G) : ‖K g‖ ≤ ‖taggedCoefficient α p g‖ := P.homogeneous_bound _ _
    have hinner := ((K z.2).le_opNorm (F (nextFrame (nextFrame c z.1) z.2))).trans
      (mul_le_mul (hK z.2) (hM _) (norm_nonneg _) (norm_nonneg _))
    exact (hv'.trans (mul_le_mul (hK z.1) hinner (norm_nonneg _) (norm_nonneg _))).trans_eq (by
      simp only [mul_assoc])
  calc
    frameProjection α P p (frameProjection α P p F) c = ∫ g, ∫ h, v (g,h) ∂ξ ∂ξ := by
      apply integral_congr_ae
      exact ae_of_all _ fun g => ((K g).integral_comp_comm (integrable_taggedFrameDensity α P p hF hM (nextFrame c g))).symm
    _ = ∫ z, v z ∂ξ.prod ξ := (integral_prod v hv).symm
    _ = frameProjection α P p F c := by
      let L := taggedVectorTest α P (fun g => F (nextFrame c g))
      have h := integral_taggedVectorTest_merge α P p hp (fun g => F (nextFrame c g))
        (hF.comp (continuous_nextFrame c)) (fun g => hM (nextFrame c g))
      refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans h.symm
      have he : nextFrame (nextFrame c z.1) z.2 = nextFrame c (HaarLabel.mul z.1 z.2) := by
        simp only [nextFrame,HaarLabel.groupValue_mul,mul_assoc]
      change K z.1 (K z.2 (F (nextFrame (nextFrame c z.1) z.2))) = L (HaarLabel.mul z.1 z.2) (taggedPairCoefficient α p p z)
      rw [he]
      change (K z.1 * K z.2) _ = _
      rw [show K z.1*K z.2 = P.homogeneous (HaarLabel.groupValue z.1*HaarLabel.groupValue z.2)
          (taggedPairCoefficient α p p z) from P.homogeneous_mul _ _ _ _]
      simp only [L,taggedVectorTest_apply,HaarLabel.groupValue_mul]

theorem hasDerivAt_frameProjection (p : B) (F F' : ℝ → G → V) (c : G) (t : ℝ)
    (hF : ∀ s, Continuous (F s)) (hF' : Continuous (F' t))
    (hd : ∀ s g, HasDerivAt (fun u => F u g) (F' s g) s)
    {M D : ℝ} (hM : ∀ s g, ‖F s g‖ ≤ M) (hD : ∀ s g, ‖F' s g‖ ≤ D) :
    HasDerivAt (fun s => frameProjection α P p (F s) c) (frameProjection α P p (F' t) c) t := by
  let K := fun g => P.homogeneous (HaarLabel.groupValue g) (taggedCoefficient α p g)
  let f := fun s g => K g (F s (nextFrame c g))
  let f' := fun s g => K g (F' s (nextFrame c g))
  have hI (s : ℝ) : Integrable (f s) (HaarLabel.measure μ) :=
    integrable_taggedFrameDensity α P p (hF s) (hM s) c
  have hI' : Integrable (f' t) (HaarLabel.measure μ) := integrable_taggedFrameDensity α P p hF' (hD t) c
  have hC : Integrable (fun g => ‖taggedCoefficient α p g‖*D) (HaarLabel.measure μ) :=
    (integrable_taggedCoefficient α p).norm.mul_const D
  have hnorm (s : ℝ) (g : HaarLabel G) : ‖f' s g‖ ≤ ‖taggedCoefficient α p g‖*D :=
    ((K g).le_opNorm _).trans (mul_le_mul (P.homogeneous_bound _ _) (hD _ _) (norm_nonneg _) (norm_nonneg _))
  have hdiff (s : ℝ) (g : HaarLabel G) : HasDerivAt (fun u => f u g) (f' s g) s :=
    ((K g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd s (nextFrame c g))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f')
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 t) (Eventually.of_forall fun s => (hI s).aestronglyMeasurable)
    (hI t) hI'.aestronglyMeasurable (ae_of_all _ fun g s _ => hnorm s g) hC
    (ae_of_all _ fun g s _ => hdiff s g)).2

omit [CompleteSpace V] [P.StronglyContinuous] in
theorem frameProjection_const_smul (p : B) (F : G → V) (c : G) (z : ℝ) :
    frameProjection α P p (fun g => z • F g) c = z • frameProjection α P p F c := by
  unfold frameProjection
  rw [← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun g => ((P.homogeneous (HaarLabel.groupValue g)
    (taggedCoefficient α p g)).restrictScalars ℝ).map_smul z _

omit [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] [P.StronglyContinuous] in
@[simp] theorem frameProjection_zero (p : B) (c : G) : frameProjection α P p (fun _ => (0:V)) c = 0 := by
  simp [frameProjection]

theorem frameProjection_add (p : B) {F Q : G → V} (hF : Continuous F) (hQ : Continuous Q)
    {M N : ℝ} (hM : ∀ c, ‖F c‖ ≤ M) (hN : ∀ c, ‖Q c‖ ≤ N) (c : G) :
    frameProjection α P p (fun g => F g+Q g) c = frameProjection α P p F c+frameProjection α P p Q c := by
  unfold frameProjection
  simp_rw [map_add]
  exact integral_add (integrable_taggedFrameDensity α P p hF hM c)
    (integrable_taggedFrameDensity α P p hQ hN c)

end Bost.LocallyCompact.HaarWords
