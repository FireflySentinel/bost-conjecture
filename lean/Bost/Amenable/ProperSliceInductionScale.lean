module

public import Bost.Amenable.ProperSliceInductionInjective

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty CStarAlgebra BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.SliceData

open Bost.KK Bost.Statement Bost.Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {P : ProperSupportedObject.{max u v,v} G} {K : Subgroup G}
  [IsClosed (K : Set G)] (D : SliceData P K)

local notation "A" => P.obj.alg.carrier
local notation "α₀" => P.obj.alg.action
local notation "X" => P.space
local notation "Y" => G ⧸ K
local notation "q" => D.ideal.fiberHom
local notation "B" => D.ideal.Fiber
local notation "β₀" => D.fiberAction
local notation "Ind" => Induced K β₀

def baseScale (φ : C(Y,ℝ)) (hφ : ∀ y, φ y∈Icc 0 1) (F : Ind) : Ind :=
  ⟨cutoffFun K β₀ φ hφ F,cutoffFun_mem K β₀ φ hφ F⟩

omit [IsTopologicalGroup G] [T2Space G] [IsClosed (K : Set G)] in
theorem baseScale_apply (φ : C(Y,ℝ)) (hφ : ∀ y, φ y∈Icc 0 1) (F : Ind) (g : G) :
    (D.baseScale φ hφ F : G →ᵇ B) g=(φ (g:Y):ℂ) • (F : G →ᵇ B) g := rfl

omit [IsTopologicalGroup G] [T2Space G] [IsClosed (K : Set G)] in
theorem baseScale_dist_le (φ : C(Y,ℝ)) (hφ : ∀ y, φ y∈Icc 0 1) (F H : Ind) :
    dist (D.baseScale φ hφ F) (D.baseScale φ hφ H)≤dist F H := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg (F-H))).mpr
  intro g
  change ‖(D.baseScale φ hφ F : G →ᵇ B) g-(D.baseScale φ hφ H : G →ᵇ B) g‖≤‖F-H‖
  rw [D.baseScale_apply,D.baseScale_apply,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hφ _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _).2).trans
    (Induced.norm_apply_le (F-H) g)

omit [IsTopologicalGroup G] [T2Space G] [IsClosed (K : Set G)] in
theorem baseScale_continuous (φ : C(Y,ℝ)) (hφ : ∀ y, φ y∈Icc 0 1) :
    Continuous (D.baseScale φ hφ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one,one_mul] using D.baseScale_dist_le φ hφ x y

theorem sectionHom_baseScale_central (φ : C(Y,ℝ)) (hφ : ∀ y, φ y∈Icc 0 1)
    (f : C₀(X,ℂ)) (a : A) :
    ∃ b, D.sectionHom b = D.baseScale φ hφ (D.sectionHom (P.centerHom f*a)) := by
  have hφb : ∀ x : X, |φ (D.map x)|≤1 := fun x => by
    rw [abs_of_nonneg (hφ _).1]
    exact (hφ _).2
  let f' := boundedC0RealMul (fun x => φ (D.map x)) (φ.continuous.comp D.continuous_map) 1 hφb f
  refine ⟨P.centerHom f'*a, ?_⟩
  ext g
  rw [D.baseScale_apply,D.sectionHom_apply,D.sectionHom_apply,D.sectionValue_central,D.sectionValue_central]
  have h (x : X) (hx : x∈D.baseFiber) :
      P.centerTranslate g⁻¹ f' x=(φ (g:Y):ℂ) • P.centerTranslate g⁻¹ f x := by
    rw [P.centerTranslate_apply,P.centerTranslate_apply,inv_inv]
    change φ (D.map (g•x)) • f (g•x)=(φ (g:Y):ℂ) • f (g•x)
    rw [show D.map (g•x)=(g:Y) from D.smul_baseFiber g hx]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  let z := P.centerTranslate g⁻¹ f' - (φ (g:Y):ℂ) • P.centerTranslate g⁻¹ f
  have hz : ∀ x∈D.baseFiber,z x=0 := fun x hx => by
    change P.centerTranslate g⁻¹ f' x-(φ (g:Y):ℂ) • P.centerTranslate g⁻¹ f x=0
    rw [h x hx,sub_self]
  have he := P.sliceIdeal_center_zero D.baseFiber z hz
  change q (P.centerHom (P.centerTranslate g⁻¹ f' - (φ (g:Y):ℂ) • P.centerTranslate g⁻¹ f))=0 at he
  rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero] at he
  rw [he,smul_mul_assoc]

theorem baseScale_mem_range (φ : C(Y,ℝ)) (hφ : ∀ y, φ y∈Icc 0 1) (a : A) :
    D.baseScale φ hφ (D.sectionHom a) ∈ range D.sectionHom := by
  have hc : IsClosed {a : A | D.baseScale φ hφ (D.sectionHom a) ∈ range D.sectionHom} :=
    D.sectionHom_closedRange.preimage ((D.baseScale_continuous φ hφ).comp D.sectionHom_isometry.continuous)
  exact closure_minimal (s := {a : A | ∃ f b, P.centerHom f*b=a})
    (t := {a : A | D.baseScale φ hφ (D.sectionHom a) ∈ range D.sectionHom})
    (fun a ha => by obtain ⟨f,b,rfl⟩ := ha; exact D.sectionHom_baseScale_central φ hφ f b)
    hc (P.nondegenerate a)

end Bost.Amenable.HigsonKasparov.SliceData
