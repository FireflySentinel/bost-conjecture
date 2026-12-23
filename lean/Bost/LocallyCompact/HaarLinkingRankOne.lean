module

public import Bost.LocallyCompact.HaarLinkingPairing
public import Bost.LocallyCompact.HaarApproximateIdentity

@[expose] public section

noncomputable section
open Filter Set Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Pointwise ENNReal

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact


variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E : EquivariantHilbertModule β) [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "V" => E.hilbert.V
local notation "D" => E.linkingModule
local notation "L" => E.linkingModule.CompactEndomorphismAlgebra
local notation "λ₀" => E.linkingModule.compactAction

omit [TopologicalSpace G] in
omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [β.StronglyContinuous] [E.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ ℂ E.hilbert.V] in
private theorem linkingCompressionVector_creation (x : V) : E.linkingCompressionVector (E.linkingCreationCompact x) = x := by
  let F : V →ₗᵢ[ℂ] (D).hilbert.adjointable := E.hilbert.linkingCreationIsometry
  apply F.injective
  change E.hilbert.linkingCreation (E.linkingCompressionVector (E.linkingCreationCompact x)) = E.hilbert.linkingCreation x
  rw [E.linkingCompressionVector_spec]
  let T : (D).hilbert.adjointable := E.hilbert.linkingCreation x
  change E.linkingFirstProjection * T * E.linkingSecondProjection = T
  rw [show E.linkingFirstProjection * T = T from E.linkingCreation_leftProjection x,
    show T * E.linkingSecondProjection = T from E.linkingCreation_rightProjection x]

def realScaledCoefficient (f : G → ℝ) (hf : Continuous f) (hK : HasCompactSupport f) (T : L) :
    HaarCrossedProduct λ₀ μ := HaarCrossedProduct.ofIntegrable (fun g => f g • T)
      ((hf.smul continuous_const).integrable_of_hasCompactSupport (hK.smul_right (f' := fun _ => T)))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [β.StronglyContinuous] [E.StronglyContinuous] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ ℂ E.hilbert.V] [μ.InnerRegular] [SFinite μ] in
theorem realScaledCoefficient_ae (f : G → ℝ) (hf : Continuous f) (hK : HasCompactSupport f) (T : L) :
    (E.realScaledCoefficient μ f hf hK T : G → L) =ᵐ[μ] fun g => f g • T :=
  HaarCrossedProduct.coe_ofIntegrable _ _

private theorem star_realScaledCoefficient_creation (y : V) (f : G → ℝ) (hf : Continuous f) (hK : HasCompactSupport f) :
    ∃ v : Lp V 1 μ, E.haarLinkingCoefficients μ v = star (E.realScaledCoefficient μ f hf hK (star (E.linkingCreationCompact y))) := by
  let b := E.realScaledCoefficient μ f hf hK (star (E.linkingCreationCompact y))
  let sb : HaarCrossedProduct λ₀ μ := star b
  let sbLp : Lp L 1 μ := sb
  let v := E.linkingCompressionVector.compLp sbLp
  refine ⟨v, HaarCrossedProduct.ext ?_⟩
  have hstar := (HaarCrossedProduct.coe_star λ₀ μ b).trans
    (starRepresentative_congr λ₀ μ (E.realScaledCoefficient_ae μ f hf hK (star (E.linkingCreationCompact y))))
  have hv : (v : G → V) =ᵐ[μ] fun g => E.linkingCompressionVector (sb g) :=
    E.linkingCompressionVector.coeFn_compLp' sbLp
  filter_upwards [E.haarLinkingCoefficients_ae μ v,hv,hstar] with g hg hvg hsg
  let y₀ := (modularCharacter g : ℝ) • (f g⁻¹ • E.act g y)
  have hsg' : sb g = E.linkingCreationCompact y₀ := by
    rw [hsg]
    change (modularCharacter g : ℝ) • (λ₀) g (star (f g⁻¹ • star (E.linkingCreationCompact y))) =
      E.linkingCreationCompact y₀
    rw [star_smul, star_trivial, star_star]
    have hs (r : ℝ) (T : L) : (λ₀) g (r • T) = r • (λ₀) g T :=
      LinearMapClass.map_smul_of_tower ((λ₀).toContinuousLinearMap g) r T
    rw [hs, E.linkingCreationCompact_equivariant, show y₀ = (modularCharacter g : ℝ) • (f g⁻¹ • E.act g y) from rfl]
    simp only [E.linkingCreationCompact_real_smul]
  rw [hg,hvg,hsg',E.linkingCompressionVector_creation]

theorem exists_haarLinkingRankOne_close (x y : V) {f : G → ℝ} (hf : Continuous f) (hK : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : Lp V 1 μ,
      ‖E.haarLinkingCoefficients μ u * star (E.haarLinkingCoefficients μ v) -
        E.realScaledCoefficient μ f hf hK (E.linkingCreationCompact x * star (E.linkingCreationCompact y))‖ ≤ ε := by
  let C := E.linkingCreationCompactCLM
  let F (z : G × G) := f (z.1⁻¹*z.2) • (C x * star (C (E.act z.1 y)))
  have hF : Continuous F := ((hf.comp (continuous_fst.inv.mul continuous_snd))).smul
    (continuous_const.mul ((C.continuous.comp ((StronglyContinuous.continuous_orbit (E := E) y).comp continuous_fst)).star))
  have hF1 (t : G) : F (1,t) = f t • (E.linkingCreationCompact x * star (E.linkingCreationCompact y)) := by
    change f ((1:G)⁻¹*t) • (C x * star (C (E.act 1 y))) = _
    rw [E.act_one,inv_one,one_mul]
    rfl
  obtain ⟨K,hK',hKn⟩ := exists_compact_mem_nhds (1 : G)
  have hS (g : G) (hg : g ∈ K) (t : G) (ht : t ∉ K*tsupport f) : F (g,t) = 0 := by
    have hzero : f (g⁻¹*t) = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht ⟨g,hg,g⁻¹*t,h,mul_inv_cancel_left g t⟩)
    change f (g⁻¹*t) • _ = 0
    rw [hzero,zero_smul]
  obtain ⟨p,hp,_,_,_,hclose⟩ := exists_haarAverage_close μ F hF hK' hKn (hK'.mul hK) hS hε
  let a' (g : G) := p g • x
  have ha : Integrable a' μ := (p.continuous.smul continuous_const).integrable_of_hasCompactSupport
    (hp.smul_right (f' := fun _ => x))
  let u := (memLp_one_iff_integrable.mpr ha).toLp a'
  obtain ⟨v,hv⟩ := E.star_realScaledCoefficient_creation μ y f hf hK
  let a := E.haarLinkingCoefficients μ u
  let b := E.realScaledCoefficient μ f hf hK (star (E.linkingCreationCompact y))
  let q := E.realScaledCoefficient μ f hf hK (E.linkingCreationCompact x * star (E.linkingCreationCompact y))
  have ha' : (a : G → L) =ᵐ[μ] fun g => p g • E.linkingCreationCompact x :=
    (E.haarLinkingCoefficients_ae μ u).trans (((MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr ha)).fun_comp
      E.linkingCreationCompact).trans (ae_of_all _ fun g => E.linkingCreationCompact_real_smul (p g) x))
  have hab : (a*b : HaarCrossedProduct λ₀ μ) =ᵐ[μ] fun t => ∫ g, p g • F (g,t) ∂μ := by
    refine (HaarCrossedProduct.coe_mul _ _).trans ((twistedConvolution_congr λ₀ μ ha'
      (E.realScaledCoefficient_ae μ f hf hK (star (E.linkingCreationCompact y)))).trans ?_)
    apply ae_of_all
    intro t
    apply integral_congr_ae
    exact ae_of_all _ fun g => by
      have hs (r : ℝ) (T : L) : (λ₀) g (r • T) = r • (λ₀) g T :=
        LinearMapClass.map_smul_of_tower ((λ₀).toContinuousLinearMap g) r T
      change (p g • E.linkingCreationCompact x) * (λ₀) g (f (g⁻¹*t) • star (E.linkingCreationCompact y)) =
        p g • (f (g⁻¹*t) • (E.linkingCreationCompact x * star (E.linkingCreationCompact (E.act g y))))
      rw [smul_mul_assoc, hs, mul_smul_comm, IsometricAction.PreservesStar.map_star, E.linkingCreationCompact_equivariant]
  refine ⟨u,v,?_⟩
  change ‖a * star (E.haarLinkingCoefficients μ v) - q‖ ≤ ε
  rw [hv,star_star]
  change ‖a*b-q‖ ≤ ε
  rw [HaarCrossedProduct.norm_eq]
  have hn : (∫ t, ‖(a*b-q : HaarCrossedProduct λ₀ μ) t‖ ∂μ) =
      ∫ t, ‖(∫ g, p g • F (g,t) ∂μ) - F (1,t)‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (show Lp L 1 μ from a*b) (show Lp L 1 μ from q),hab,
      E.realScaledCoefficient_ae μ f hf hK (E.linkingCreationCompact x * star (E.linkingCreationCompact y))] with t ht ht' hq
    exact congrArg norm (ht.trans (congrArg₂ (·-·) ht' (hq.trans (hF1 t).symm)))
  rw [hn]
  exact hclose

end Bost.Analytic.EquivariantHilbertModule
