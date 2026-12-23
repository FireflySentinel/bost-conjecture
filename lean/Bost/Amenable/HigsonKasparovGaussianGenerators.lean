module

public import Bost.Amenable.HigsonKasparovGaussianOddSymbols
public import Bost.Amenable.HigsonKasparovCenterDensity
public import Bost.Amenable.HigsonKasparovTwoPoint
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public noncomputable section

open Set Topology ContinuousLinearMap
open scoped CStarAlgebra ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

def gaussianEvenGenerator : C₀(ℝ,ℂ) := gaussianC0 1 zero_lt_one

def gaussianOddGenerator : C₀(ℝ,ℂ) :=
  linearGaussianC0 (ContinuousLinearMap.id ℝ ℝ) 1 zero_lt_one

theorem gaussianEvenGenerator_ne_zero (x : ℝ) : gaussianEvenGenerator x≠0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

theorem gaussianOddGenerator_apply (x : ℝ) : gaussianOddGenerator x=(x:ℂ)*gaussianEvenGenerator x := by
  rw [gaussianOddGenerator,linearGaussianC0_apply]
  exact Complex.ofReal_mul _ _

theorem gaussianGenerators_separate {x y : ℝ} (hxy : x≠y) :
    ∃ f ∈ ({gaussianEvenGenerator,gaussianOddGenerator} : Set C₀(ℝ,ℂ)), f x≠f y := by
  by_cases he : gaussianEvenGenerator x=gaussianEvenGenerator y
  · refine ⟨gaussianOddGenerator,by simp,fun h => hxy ?_⟩
    rw [gaussianOddGenerator_apply,gaussianOddGenerator_apply,he] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ (gaussianEvenGenerator_ne_zero y) h)
  · exact ⟨gaussianEvenGenerator,by simp,he⟩

theorem dense_gaussianGenerators :
    Dense (↑(NonUnitalStarAlgebra.adjoin ℂ ({gaussianEvenGenerator,gaussianOddGenerator} : Set C₀(ℝ,ℂ))) :
      Set C₀(ℝ,ℂ)) := by
  apply dense_nonunitalStarSubalgebra
  · intro x y hxy
    obtain ⟨f,hf,hsep⟩ := gaussianGenerators_separate hxy
    exact ⟨f,NonUnitalStarAlgebra.subset_adjoin ℂ _ hf,hsep⟩
  · intro x
    exact ⟨gaussianEvenGenerator,NonUnitalStarAlgebra.subset_adjoin ℂ _ (mem_insert _ _),
      gaussianEvenGenerator_ne_zero x⟩

theorem gaussianFunctionalCalculus_mem {B : Type*} [NonUnitalCStarAlgebra B]
    (φ : C₀(ℝ,ℂ) →⋆ₙₐ[ℂ] B) (S : NonUnitalStarSubalgebra ℂ B) (hS : IsClosed (S : Set B))
    (he : φ gaussianEvenGenerator ∈ S) (ho : φ gaussianOddGenerator ∈ S) (f : C₀(ℝ,ℂ)) : φ f ∈ S := by
  let T := S.comap φ
  have hT : IsClosed (T : Set C₀(ℝ,ℂ)) := hS.preimage (map_continuous φ)
  have hs : NonUnitalStarAlgebra.adjoin ℂ ({gaussianEvenGenerator,gaussianOddGenerator} : Set C₀(ℝ,ℂ)) ≤ T := by
    apply NonUnitalStarAlgebra.adjoin_le
    intro f hf
    rcases mem_insert_iff.mp hf with e | hf
    · subst f
      exact he
    · have e := mem_singleton_iff.mp hf
      subst f
      exact ho
  exact closure_minimal hs hT (dense_gaussianGenerators f)

theorem spectralPair_scalar_coordinate {B : Type*} [CStarAlgebra B] (r : ℝ) (T : B)
    (hT : IsSelfAdjoint T) (hSq : T*T=r^2 • (1 : B)) :
    spectralPair (StarAlgHom.ofId ℂ B) r T hT hSq (fun z => show Commute T (StarAlgHom.ofId ℂ B z) from (Algebra.commutes z T).symm)
      ((r:ℂ),(-r:ℝ)) = T := by
  rw [spectralPair_apply]
  split_ifs with hr
  · have h : ‖T‖^2=0 := by
      rw [pow_two,← CStarRing.norm_star_mul_self,hT.star_eq,hSq,hr]
      simp
    have h₀ : T=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg T])
    rw [hr,h₀]
    simp
  · let P := positiveSpectralPart r T
    change P*algebraMap ℂ B (r:ℂ)+(1-P)*algebraMap ℂ B ((-r:ℝ):ℂ) = T
    rw [Complex.ofReal_neg,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      mul_smul_comm,mul_smul_comm,mul_one,mul_one,neg_smul,← sub_eq_add_neg,← smul_sub,
      Complex.coe_smul]
    have he : P-(1-P)=r⁻¹ • T := by
      unfold P positiveSpectralPart
      module
    rw [he,smul_smul,mul_inv_cancel₀ hr,one_smul]

theorem spectralPair_gaussianEvenGenerator {B : Type*} [CStarAlgebra B] (r : ℝ) (T : B)
    (hT : IsSelfAdjoint T) (hSq : T*T=r^2 • (1 : B)) :
    spectralPair (StarAlgHom.ofId ℂ B) r T hT hSq (fun z => show Commute T (StarAlgHom.ofId ℂ B z) from (Algebra.commutes z T).symm)
      (gaussianEvenGenerator r,gaussianEvenGenerator (-r)) =
      (Real.exp (-r^2) : ℂ) • (1 : B) := by
  have hp : gaussianEvenGenerator r=(Real.exp (-r^2):ℂ) := by
    change (Real.exp (-(1*‖r‖^2)):ℂ)=_
    rw [one_mul,Real.norm_eq_abs,sq_abs]
  have hn : gaussianEvenGenerator (-r)=(Real.exp (-r^2):ℂ) := by
    change (Real.exp (-(1*‖-r‖^2)):ℂ)=_
    rw [one_mul,norm_neg,Real.norm_eq_abs,sq_abs]
  rw [hp,hn,spectralPair_diagonal]
  exact Algebra.algebraMap_eq_smul_one _

theorem spectralPair_gaussianOddGenerator {B : Type*} [CStarAlgebra B] (r : ℝ) (T : B)
    (hT : IsSelfAdjoint T) (hSq : T*T=r^2 • (1 : B)) :
    spectralPair (StarAlgHom.ofId ℂ B) r T hT hSq (fun z => show Commute T (StarAlgHom.ofId ℂ B z) from (Algebra.commutes z T).symm)
      (gaussianOddGenerator r,gaussianOddGenerator (-r)) =
      (Real.exp (-r^2) : ℂ) • T := by
  have hp (x : ℝ) : gaussianEvenGenerator x=(Real.exp (-x^2):ℂ) := by
    change (Real.exp (-(1*‖x‖^2)):ℂ)=_
    rw [one_mul,Real.norm_eq_abs,sq_abs]
  rw [gaussianOddGenerator_apply,gaussianOddGenerator_apply,hp,hp,neg_sq]
  have he : ((r:ℂ)*(Real.exp (-r^2):ℂ),((-r:ℝ):ℂ)*(Real.exp (-r^2):ℂ))=
      (Real.exp (-r^2):ℂ) • ((r:ℂ),((-r:ℝ):ℂ)) :=
    Prod.ext (mul_comm _ _) (mul_comm _ _)
  rw [he,map_smul,spectralPair_scalar_coordinate]

end Bost.Amenable.HigsonKasparov
