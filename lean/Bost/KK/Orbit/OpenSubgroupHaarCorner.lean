module

public import Bost.KK.Orbit.InductionData
public import Bost.Criterion.Haar.Functor
public import Bost.LocallyCompact.HaarSubgroupAlgebra
public import Bost.LocallyCompact.HaarCorner

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal
open CategoryTheory MeasureTheory MeasureTheory.Measure Set Filter Topology

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] Obj.res Obj.pullback StarObj

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [SigmaFinite μ] [μ.InnerRegular]
  (U : OpenSubgroup G) (X : Obj.{u} 𝕜 U)

local notation "A" => X.alg.carrier
local notation "D" => GAlgebra.carrier (Obj.alg (indObj U X))
local notation "ν" => openSubgroupMeasure μ U
local notation "BA" => indAction U X
local notation "L" => GAlgebra.Crossed ν X.alg
local notation "R" => GAlgebra.Crossed μ (Obj.alg (indObj U X))
local notation "o" => origin U
local notation "s" => representatives U

abbrev baseHaar : L →ₙₐ[𝕜] R := by
  let e : subgroupCrossedProduct U BA (μ := μ) →ₙₐ[𝕜] R := openSubgroupEmbedding U BA
  let h : L →ₙₐ[𝕜] subgroupCrossedProduct U BA (μ := μ) :=
    Criterion.Haar.crossed (G := U) (B := (indObj U X).res U.toSubgroup) ν (baseInclude U X)
  exact e.comp h

omit [μ.InnerRegular] in
theorem baseHaar_coe (a : L) : baseHaar μ U X a =ᵐ[μ]
    extendSubgroupFun U (fun k => HilbertModule.singletonSection o (a k)) := by
  exact (openSubgroupEmbedding_coe U BA _).trans
    (extendSubgroupFun_congr U (coe_mapCoefficients (α := X.alg.action)
      (β := openSubgroupAction U BA) (μ := ν) (baseInclude U X).toHom.toNonUnitalAlgHom
      (Criterion.Haar.continuous (baseInclude U X)) (baseInclude U X).equivariant a))

def cornerEntry (i j : Cosets U) : L →L[𝕜] R :=
  (changeFrameEquiv BA μ (s i) (s j)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (HaarCrossedProduct.linearCoefficient (baseHaar μ U X)
      ((openSubgroupEmbedding_isometry U BA).continuous.comp
        (Criterion.Haar.continuous_crossed ν (baseInclude U X))))

theorem cornerEntry_coe (i j : Cosets U) (a : L) : cornerEntry μ U X i j a =ᵐ[μ]
    cornerDensity BA (s i) (s j)
      (extendSubgroupFun U (fun k => HilbertModule.singletonSection o (a k))) :=
  (coe_changeFrame BA μ (s i) (s j) _).trans (cornerDensity_congr BA μ _ _ (baseHaar_coe μ U X a))

theorem cornerEntry_mul (i j k : Cosets U) (a b : L) :
    cornerEntry μ U X i j a * cornerEntry μ U X j k b = cornerEntry μ U X i k (a*b) := by
  change changeFrame BA μ (s i) (s j) (baseHaar μ U X a) *
    changeFrame BA μ (s j) (s k) (baseHaar μ U X b) =
    changeFrame BA μ (s i) (s k) (baseHaar μ U X (a*b))
  rw [changeFrame_mul,map_mul]

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem singleton_indAction (g : G) (a : A) (i : Cosets U) :
    BA g (HilbertModule.singletonSection i a) =
      HilbertModule.singletonSection (g • i) (X.alg.action
        (stabilizerOriginEquiv U (inducedCocycle o s (representatives_smul U) g (g • i))) a) := by
  ext j
  rw [indAction_apply]
  change X.alg.action _ (if g⁻¹ • j=i then a else 0)=
    if j=g • i then X.alg.action _ a else 0
  by_cases hj : j=g • i
  · subst j; simp only [inv_smul_smul,ite_true]
  · have hk : g⁻¹ • j ≠ i := fun h => hj (by rw [← h,smul_inv_smul])
    rw [ite_eq_right hk,ite_eq_right hj,map_zero]

abbrev cornerFunction (i j : Cosets U) (a : L) : G → D :=
  cornerDensity BA (s i) (s j)
    (extendSubgroupFun U (fun k => HilbertModule.singletonSection o (a k)))

omit [μ.InnerRegular] in
theorem cornerFunction_support (i j : Cosets U) (a : L) (g : G) :
    (g • j ≠ i → cornerFunction μ U X i j a g = 0) ∧
    ∀ k : Cosets U, k ≠ i → cornerFunction μ U X i j a g k = 0 := by
  let h := (cornerTranslate (s i) (s j)).symm g
  by_cases hh : h ∈ U
  · have he : g • j=i := by
      have hz := fixes_origin U h hh
      dsimp only [h] at hz
      rw [cornerTranslate_symm_apply] at hz
      rw [mul_smul,mul_smul,representatives_smul] at hz
      have ht := congrArg (s i • ·) hz
      simpa only [smul_inv_smul,representatives_smul] using ht
    constructor
    · exact fun h' => (h' he).elim
    · intro k hk
      change ((modularCharacter (s j)⁻¹ : ℝ) • (BA (s i))
        (extendSubgroupFun U (fun l => HilbertModule.singletonSection o (a l)) h)) k = 0
      rw [← show ((⟨h,hh⟩ : U):G)=h from rfl,extendSubgroupFun_coe,singleton_indAction,
        representatives_smul]
      change (modularCharacter (s j)⁻¹ : ℝ) • (if k=i then _ else 0 : A)=0
      rw [ite_eq_right hk,smul_zero]
  · have hz : cornerFunction μ U X i j a g = 0 := by
      change _ • BA (s i) (extendSubgroupFun U _ h)=0
      rw [extendSubgroupFun_off U _ hh,map_zero,smul_zero]
    rw [hz]
    exact ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem cornerEntry_support (i j : Cosets U) (a : L) : ∀ᵐ g ∂μ,
    (g • j ≠ i → cornerEntry μ U X i j a g = 0) ∧
    ∀ k : Cosets U, k ≠ i → cornerEntry μ U X i j a g k = 0 := by
  filter_upwards [cornerEntry_coe μ U X i j a] with g hg
  rw [hg]
  exact cornerFunction_support μ U X i j a g

theorem cornerEntry_orthogonal (i j k l : Cosets U) (a b : L) (hjk : j ≠ k) :
    cornerEntry μ U X i j a * cornerEntry μ U X k l b = 0 := by
  apply HaarCrossedProduct.ext
  refine ((coe_mul _ _).trans (twistedConvolution_congr BA μ
    (cornerEntry_coe μ U X i j a) (cornerEntry_coe μ U X k l b))).trans ?_
  refine (show twistedConvolution BA μ (cornerFunction μ U X i j a) (cornerFunction μ U X k l b) =ᵐ[μ]
      (0 : G → D) from ae_of_all _ fun g => ?_).trans
    (HaarCrossedProduct.coe_zero (α := BA) (μ := μ)).symm
  change (∫ t, cornerFunction μ U X i j a t *
    BA t (cornerFunction μ U X k l b (t⁻¹*g)) ∂μ) = 0
  rw [← integral_zero G D]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  by_cases ht : t • j = i
  · apply ZeroAtInftyContinuousMap.ext
    intro z
    by_cases hz : z = i
    · subst z
      change cornerFunction μ U X i j a t i * BA t (cornerFunction μ U X k l b (t⁻¹*g)) i = 0
      rw [indAction_apply]
      have he : t⁻¹ • i ≠ k := by rw [← ht,inv_smul_smul]; exact hjk
      rw [(cornerFunction_support μ U X k l b (t⁻¹*g)).2 _ he,map_zero,mul_zero]
    · change cornerFunction μ U X i j a t z * BA t (cornerFunction μ U X k l b (t⁻¹*g)) z = 0
      rw [(cornerFunction_support μ U X i j a t).2 _ hz,zero_mul]
  · change cornerFunction μ U X i j a t * BA t (cornerFunction μ U X k l b (t⁻¹*g))=0
    rw [(cornerFunction_support μ U X i j a t).1 ht,zero_mul]

end Bost.KK.Orbit
