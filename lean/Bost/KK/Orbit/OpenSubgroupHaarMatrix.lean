module

public import Bost.KK.Orbit.OpenSubgroupHaarExtraction
public import Bost.Criterion.Haar.MatrixFamily
public import Bost.Criterion.Haar.Pointwise
public import Bost.KK.Orbit.ProductFiberData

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

def OrbitSupported (i j : Cosets U) (a : R) : Prop :=
  ∀ᵐ g ∂μ, (g • j ≠ i → a g = 0) ∧ ∀ k : Cosets U, k ≠ i → a g k = 0

theorem frame_back_support (i j k l : Cosets U) {a : R} (ha : OrbitSupported μ U X k l a) :
    OrbitSupported μ U X ((s i)⁻¹ • k) ((s j)⁻¹ • l)
      (changeFrame BA μ (s i)⁻¹ (s j)⁻¹ a) := by
  filter_upwards [coe_changeFrame BA μ (s i)⁻¹ (s j)⁻¹ a,
    (quasiMeasurePreserving_cornerTranslate_symm μ (s i)⁻¹ (s j)⁻¹).ae ha] with g hg ht
  let h := (cornerTranslate (s i)⁻¹ (s j)⁻¹).symm g
  have he : h = s i * g * (s j)⁻¹ := by dsimp only [h]; rw [cornerTranslate_symm_apply,inv_inv]
  constructor
  · intro hne
    have hn : h • l ≠ k := by
      intro hz
      apply hne
      rw [he,mul_smul,mul_smul] at hz
      rw [← hz,inv_smul_smul]
    rw [hg]
    change _ • BA (s i)⁻¹ (a h)=0
    rw [ht.1 hn,map_zero,smul_zero]
  · intro m hm
    have hn : s i • m ≠ k := fun e => hm (by rw [← e,inv_smul_smul])
    rw [hg]
    change (modularCharacter ((s j)⁻¹)⁻¹ : ℝ) • BA (s i)⁻¹ (a h) m = 0
    rw [indAction_apply]
    simp only [inv_inv]
    have heval : a h (s i • m)=0 := ht.2 _ hn
    rw [heval,map_zero,smul_zero]

theorem cornerExtract_other (i j k l : Cosets U) (a : L) (hne : (i,j) ≠ (k,l)) :
    cornerExtract μ U X i j (cornerEntry μ U X k l a) = 0 := by
  let b := changeFrame BA μ (s i)⁻¹ (s j)⁻¹ (cornerEntry μ U X k l a)
  have hs := frame_back_support μ U X i j k l (cornerEntry_support μ U X k l a)
  apply HaarCrossedProduct.ext
  change baseExtractRaw μ U X b =ᵐ[ν] (0 : L)
  filter_upwards [coe_baseExtractRaw μ U X b,restrict_ae μ U hs,
    HaarCrossedProduct.coe_zero (α := X.alg.action) (μ := ν)] with g hg ht hz
  rw [hg,hz]
  change b g o = 0
  by_cases hik : i=k
  · subst k
    have hjl : j≠l := fun he => hne (by rw [he])
    have hneq : (g : G) • ((s j)⁻¹ • l) ≠ (s i)⁻¹ • i := by
      rw [show (s i)⁻¹ • i = o from (inv_smul_eq_iff).mpr (representatives_smul U i).symm]
      intro h
      have h' := congrArg ((g : G)⁻¹ • ·) h
      rw [inv_smul_smul,fixes_origin U _ (U.inv_mem g.property)] at h'
      apply hjl
      exact (representatives_smul U j).symm.trans (by rw [← h',smul_inv_smul])
    rw [ht.1 hneq]
    rfl
  · have ho : o ≠ (s i)⁻¹ • k := by
      intro h
      apply hik
      exact (representatives_smul U i).symm.trans (by rw [h,smul_inv_smul])
    exact ht.2 o ho

def haarMatrixFamily : Criterion.Haar.MatrixFamily 𝕜 L R (Cosets U) where
  includeEntry := cornerEntry μ U X
  extract := cornerExtract μ U X
  mul := cornerEntry_mul μ U X
  orthogonal := cornerEntry_orthogonal μ U X
  extract_entry := cornerExtract_entry μ U X
  extract_other := cornerExtract_other μ U X

omit [μ.InnerRegular] in
theorem baseHaar_extract_of_support (a : R) (ha : OrbitSupported μ U X o o a) :
    baseHaar μ U X (baseExtract μ U X a) = a := by
  apply HaarCrossedProduct.ext
  have hc : baseHaar μ U X (baseExtract μ U X a) =ᵐ[μ]
      extendSubgroupFun U (fun k => HilbertModule.singletonSection o (a k o)) :=
    (baseHaar_coe μ U X _).trans (extendSubgroupFun_congr U
      ((coe_baseExtractRaw μ U X a).fun_comp (HilbertModule.singletonSection o)))
  filter_upwards [hc,ha] with g hg ht
  rw [hg]
  by_cases h : g ∈ U
  · rw [← show ((⟨g,h⟩ : U):G)=g from rfl,extendSubgroupFun_coe]
    apply ZeroAtInftyContinuousMap.ext
    intro k
    change (if k=o then a g o else 0)=a g k
    by_cases hk : k=o
    · subst k; rw [ite_eq_left rfl]
    · rw [ite_eq_right hk,ht.2 k hk]
  · rw [extendSubgroupFun_off U _ h]
    exact (ht.1 (fun he => h ((stabilizer_origin_iff U g).mp he))).symm

theorem cornerEntry_extract_of_support (i j : Cosets U) (a : R)
    (ha : OrbitSupported μ U X i j a) :
    cornerEntry μ U X i j (cornerExtract μ U X i j a) = a := by
  let b := changeFrame BA μ (s i)⁻¹ (s j)⁻¹ a
  have hb : OrbitSupported μ U X o o b := by
    have hc := frame_back_support μ U X i j i j ha
    have he (k : Cosets U) : (s k)⁻¹ • k = o := (inv_smul_eq_iff).mpr (representatives_smul U k).symm
    rw [he i,he j] at hc
    exact hc
  change changeFrame BA μ (s i) (s j) (baseHaar μ U X (baseExtract μ U X b)) = a
  rw [baseHaar_extract_of_support μ U X b hb]
  dsimp only [b]
  rw [changeFrame_comp,mul_inv_cancel,mul_inv_cancel,changeFrame_one]

end Bost.KK.Orbit
