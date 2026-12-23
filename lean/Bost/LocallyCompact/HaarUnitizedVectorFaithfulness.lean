module

public import Bost.LocallyCompact.HaarVectorTestFaithfulness
public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Bost.Analytic WithLp
open scoped BoundedContinuousFunction

namespace Bost.LocallyCompact.HaarWords

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G) [SigmaFinite μ]
  [IsHaarMeasure μ] [μ.InnerRegularCompactLTTop] [HasOuterApproxClosed G]

local notation "A₁" => BanachUnitization 𝕜 A
local notation "β" => unitizationAction α
local notation "P" => pathRegularCovariant β μ
local notation "V" => Lp A₁ 1 μ
local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)

local instance : NormedAlgebra ℝ A₁ :=
  { (inferInstance : Algebra ℝ A₁) with norm_smul_le := fun r a => norm_smul_le r a }

omit [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [CompleteSpace A] in
theorem continuous_include : Continuous (includeIdeal 𝕜 (I := A)) :=
  (AddMonoidHomClass.isometry_of_norm (includeIdeal 𝕜 (I := A)) (includeIdeal_norm 𝕜)).continuous

def coefficientIdeal : HaarCrossedProduct α μ →ₙₐ[𝕜] HaarCrossedProduct β μ :=
  HaarCrossedProduct.mapCoefficients (includeIdeal 𝕜) (continuous_include (A := A))
    (fun g a => (unitizationAction_include α g a).symm)

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegularCompactLTTop] [HasOuterApproxClosed G] in
private theorem coefficientIdeal_ae (f : HaarCrossedProduct α μ) :
    (coefficientIdeal α μ f : G → A₁) =ᵐ[μ] fun g => includeIdeal 𝕜 (f g) := by
  unfold coefficientIdeal
  exact HaarCrossedProduct.coe_mapCoefficients
    (includeIdeal 𝕜 (I := A)) (continuous_include (A := A))
    (fun g a => (unitizationAction_include α g a).symm) f

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegularCompactLTTop] [HasOuterApproxClosed G] in
private theorem coefficientIdeal_injective : Function.Injective (coefficientIdeal α μ) := by
  intro f h he
  apply HaarCrossedProduct.ext
  filter_upwards [coefficientIdeal_ae α μ f, coefficientIdeal_ae α μ h] with g hf hh
  exact (includeIdeal_second 𝕜 (f g)).symm.trans
    ((congrArg (fun a : A₁ => (ofLp a).snd) (hf.symm.trans ((congrArg (fun k : HaarCrossedProduct β μ => k g) he).trans hh))).trans
      (includeIdeal_second 𝕜 (h g)))

omit [T2Space G] [HasOuterApproxClosed G] in
theorem integrated_coefficientIdeal (f : HaarCrossedProduct α μ) :
    (restrictUnitizedCovariant α P).integratedHaarAlgHom μ f =
      (CovariantRepresentation.integratedHaarAlgHom P μ) (coefficientIdeal α μ f) := by
  apply ContinuousLinearMap.ext
  intro x
  change (restrictUnitizedCovariant α P).integratedHaar μ (show Lp A 1 μ from f) x =
    (CovariantRepresentation.integratedHaar P μ) (show Lp A₁ 1 μ from coefficientIdeal α μ f) x
  rw [CovariantRepresentation.integratedHaar_apply,CovariantRepresentation.integratedHaar_apply]
  apply integral_congr_ae
  filter_upwards [coefficientIdeal_ae α μ f] with g hg
  change CovariantRepresentation.homogeneous P g (includeIdeal 𝕜 (f g)) x = CovariantRepresentation.homogeneous P g ((coefficientIdeal α μ f) g) x
  rw [hg]

omit [LocallyCompactSpace G] [T2Space G] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [SigmaFinite μ]
  [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] [HasOuterApproxClosed G] in
private theorem pathRegularTest_one_scalar (q : G → ℝ) (hq : Integrable q μ) (hq₁ : (∫ t, q t ∂μ) = 1) :
    pathRegularTest β μ (1 : G →ᵇ ℝ) (pathRegularScalarVector (A := A₁) μ q hq) = 1 := by
  change (∫ g, (1:ℝ) • β g ((pathRegularScalarVector (A := A₁) μ q hq) g) ∂μ) = 1
  have he : (fun g => (1:ℝ) • β g ((pathRegularScalarVector (A := A₁) μ q hq) g)) =ᵐ[μ]
      fun g => q g • (1:A₁) := by
    filter_upwards [pathRegularScalarVector_ae (A := A₁) μ q hq] with g hg
    have h₁ : β g (q g • (1:A₁)) = q g • (1:A₁) :=
      ((((IsometricAction.toContinuousLinearMap β g)).restrictScalars ℝ).map_smul (q g) 1).trans
        (congrArg (q g • ·) (map_one (β g)))
    rw [hg,one_smul]
    exact h₁
  rw [integral_congr_ae he,integral_smul_const,hq₁,one_smul]

theorem integratedTagged_pathRegular_injective : Function.Injective
    (integratedTagged α P : B →ₐ[𝕜] (V →L[𝕜] V)) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  let f := (ofLp p).snd
  let k := coefficientIdeal α μ f
  have he := integratedTagged_eq α P p
  rw [integrated_coefficientIdeal α μ] at he
  change integratedTagged α P p = scalarQuotient 𝕜 p • (1 : V →L[𝕜] V) +
    (CovariantRepresentation.integratedHaarAlgHom P μ) k at he
  obtain ⟨q,hqK,_,_,hq₁⟩ := exists_haarProbabilityDensity μ isOpen_univ (mem_univ (1:G))
  have hq : Integrable q μ := q.continuous.integrable_of_hasCompactSupport hqK
  let x := pathRegularScalarVector (A := A₁) μ q hq
  let L := pathRegularTest β μ (1 : G →ᵇ ℝ)
  have ht : scalarQuotient 𝕜 p • (1 : A₁) + (∫ g, k g ∂μ) = 0 := by
    have h := congrArg (fun T : V →L[𝕜] V => L (T x)) (he.symm.trans hp)
    change L (scalarQuotient 𝕜 p • x + ((CovariantRepresentation.integratedHaarAlgHom P μ) k) x) = L 0 at h
    rw [map_add,map_smul,map_zero] at h
    have hL : L x = 1 := pathRegularTest_one_scalar α μ q hq hq₁
    rw [hL] at h
    have htest := pathRegularTest_integrated_scalar β μ (1 : G →ᵇ ℝ) k q hq (fun g => map_one (β g))
    have hone : (∫ g, (∫ h, ((1 : G →ᵇ ℝ) (g*h) : ℝ)*q h ∂μ) • k g ∂μ) = ∫ g, k g ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      have e : (∫ h, ((1 : G →ᵇ ℝ) (g*h) : ℝ)*q h ∂μ) = 1 := by
        refine (integral_congr_ae (ae_of_all _ fun h => ?_)).trans hq₁
        exact one_mul (q h)
      exact (congrArg (fun c : ℝ => c • k g) e).trans (one_smul _ _)
    exact (congrArg (fun z => scalarQuotient 𝕜 p • (1 : A₁) + z) (htest.trans hone).symm).trans h
  let Q := (scalarQuotient 𝕜 (I := A)).toContinuousLinearMap.restrictScalars ℝ
  have hker : Q (∫ g, k g ∂μ) = 0 := by
    rw [← Q.integral_comp_comm k.integrable]
    calc
      (∫ g, Q (k g) ∂μ) = ∫ g, (0:𝕜) ∂μ := by
        apply integral_congr_ae
        filter_upwards [coefficientIdeal_ae α μ f] with g hg
        change scalarQuotient 𝕜 (k g) = _
        rw [hg,scalarQuotient_includeIdeal]
      _ = 0 := integral_zero _ _
  have hs : scalarQuotient 𝕜 p = 0 := by
    have h := congrArg (scalarQuotient 𝕜 (I := A)) ht
    change scalarQuotient 𝕜 ((scalarQuotient 𝕜 p) • (1 : A₁)) + Q (∫ g, k g ∂μ) = (0:𝕜) at h
    simpa only [hker,add_zero,map_smul,map_one,smul_eq_mul,mul_one] using h
  have hk : (CovariantRepresentation.integratedHaarAlgHom P μ) k = 0 := by
    have h := he.symm.trans hp
    rw [hs] at h
    exact ((congrArg (· + (CovariantRepresentation.integratedHaarAlgHom P μ) k)
      (zero_smul 𝕜 (1 : V →L[𝕜] V))).trans (zero_add _)).symm.trans h
  have hf : f = 0 := by
    apply coefficientIdeal_injective α μ
    rw [map_zero]
    exact pathRegularCovariant_integrated_injective β μ (fun g => map_one (β g)) (hk.trans (map_zero _).symm)
  apply ofLp_injective 1
  exact Unitization.ext hs hf

end Bost.LocallyCompact.HaarWords
