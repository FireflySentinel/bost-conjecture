module
public import Bost.KK.BottOscillatorRadial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
@[expose] public section
noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap MeasureTheory
namespace Bost.KK.BottOscillator
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

def realPairLin : SpinSpace 𝕜 →ₗ[ℝ] SpinSpace 𝕜 →ₗ[ℝ] ℝ where
  toFun v := {
    toFun w := RCLike.re ⟪v,w⟫_𝕜
    map_add' w z := by simp [inner_add_right]
    map_smul' r w := by
      change RCLike.re ⟪v,r • w⟫_𝕜 = r*RCLike.re ⟪v,w⟫_𝕜
      rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),inner_smul_right,RCLike.mul_re]
      simp }
  map_add' v w := by
    apply LinearMap.ext
    intro z
    change RCLike.re ⟪v+w,z⟫_𝕜 = RCLike.re ⟪v,z⟫_𝕜 + RCLike.re ⟪w,z⟫_𝕜
    simp [inner_add_left]
  map_smul' r v := by
    apply LinearMap.ext
    intro z
    change RCLike.re ⟪r • v,z⟫_𝕜 = r*RCLike.re ⟪v,z⟫_𝕜
    rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),inner_smul_left,RCLike.conj_ofReal,RCLike.mul_re]
    simp

def realPair : SpinSpace 𝕜 →L[ℝ] SpinSpace 𝕜 →L[ℝ] ℝ :=
  (realPairLin 𝕜).mkContinuous₂ 1 (fun v w => by
    change ‖RCLike.re ⟪v,w⟫_𝕜‖ ≤ 1*‖v‖*‖w‖
    rw [Real.norm_eq_abs,one_mul]
    exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))

theorem realPair_apply (v w : SpinSpace 𝕜) : realPair 𝕜 v w=RCLike.re ⟪v,w⟫_𝕜 := rfl

theorem realPair_abs (v w : SpinSpace 𝕜) : |realPair 𝕜 v w| ≤ ‖v‖*‖w‖ :=
  (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem realPair_comm (v w : SpinSpace 𝕜) : realPair 𝕜 v w=realPair 𝕜 w v := by
  rw [realPair_apply,realPair_apply]
  have he := congrArg (RCLike.re : 𝕜→ℝ) (inner_conj_symm (𝕜:=𝕜) v w)
  simpa only [RCLike.conj_re] using he.symm

theorem realPair_Y (i : Fin 8) (v w : SpinSpace 𝕜) : realPair 𝕜 (Yop 𝕜 i v) w=-realPair 𝕜 v (Yop 𝕜 i w) := by
  rw [realPair_apply,realPair_apply,Yop_inner]
  simp

theorem realPair_radialP (x : Eu 8) (v w : SpinSpace 𝕜) : realPair 𝕜 (radialP 𝕜 x v) w=realPair 𝕜 v (radialP 𝕜 x w) := by
  rw [realPair_apply,realPair_apply,radialP_selfAdjoint]

theorem realPair_YP_comm (x : Eu 8) (i : Fin 8) (v w : SpinSpace 𝕜) :
    realPair 𝕜 v (Yop 𝕜 i (radialP 𝕜 x w))=realPair 𝕜 w (Yop 𝕜 i (radialP 𝕜 x v)) := by
  calc
    _ = realPair 𝕜 (Yop 𝕜 i (radialP 𝕜 x w)) v := realPair_comm 𝕜 _ _
    _ = -realPair 𝕜 (radialP 𝕜 x w) (Yop 𝕜 i v) := realPair_Y 𝕜 i _ _
    _ = -realPair 𝕜 w (radialP 𝕜 x (Yop 𝕜 i v)) := by rw [realPair_radialP]
    _ = _ := by rw [Yop_radialP,map_neg]

theorem integrable_realPair {u v : Eu 8 → SpinSpace 𝕜} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => realPair 𝕜 (u x) (v x)) := by
  apply (hu.norm.integrable_mul hv.norm).mono'
  · exact (realPair 𝕜).aestronglyMeasurable_comp₂ hu.aestronglyMeasurable hv.aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    exact realPair_abs 𝕜 _ _

theorem continuous_radialP_apply {u : Eu 8 → SpinSpace 𝕜} (hu : Continuous u) : Continuous (fun x => radialP 𝕜 x (u x)) := by
  unfold radialP
  exact continuous_finsetSum _ (fun j _ => (continuous_radialCoeff j).smul ((Xop 𝕜 j).continuous.comp hu))

theorem continuous_radialDP_apply {u : Eu 8 → SpinSpace 𝕜} (hu : Continuous u) (i : Fin 8) : Continuous (fun x => radialDP 𝕜 x i (u x)) := by
  unfold radialDP
  exact continuous_finsetSum _ (fun j _ => (continuous_radialDerivative i j).smul ((Xop 𝕜 j).continuous.comp hu))

theorem memLp_radialP {u : Eu 8 → SpinSpace 𝕜} (hu : Continuous u) (hLp : MemLp u 2 volume) :
    MemLp (fun x => radialP 𝕜 x (u x)) 2 volume :=
  (hLp.norm.const_mul 8).mono' (continuous_radialP_apply 𝕜 hu).aestronglyMeasurable (ae_of_all _ fun x => radialP_norm 𝕜 x (u x))

theorem memLp_radialDP {u : Eu 8 → SpinSpace 𝕜} (hu : Continuous u) (hLp : MemLp u 2 volume) (i : Fin 8) :
    MemLp (fun x => radialDP 𝕜 x i (u x)) 2 volume :=
  (hLp.norm.const_mul 16).mono' (continuous_radialDP_apply 𝕜 hu i).aestronglyMeasurable (ae_of_all _ fun x => radialDP_norm 𝕜 x i (u x))

theorem memLp_Yop {u : Eu 8 → SpinSpace 𝕜} (hu : MemLp u 2 volume) (i : Fin 8) :
    MemLp (fun x => Yop 𝕜 i (u x)) 2 volume :=
  hu.congr_norm ((Yop 𝕜 i).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable) (ae_of_all _ fun x => (Yop_norm 𝕜 i (u x)).symm)

set_option backward.isDefEq.respectTransparency false in
theorem hasLineDerivAt_radialP_apply {u du : Eu 8 → SpinSpace 𝕜} (i : Fin 8) (x : Eu 8)
    (hu : HasLineDerivAt ℝ u (du x) x (EuclideanSpace.single i 1)) :
    HasLineDerivAt ℝ (fun x => radialP 𝕜 x (u x))
      (radialDP 𝕜 x i (u x)+radialP 𝕜 x (du x)) x (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt at hu ⊢
  unfold radialP radialDP
  have hs (j : Fin 8) := by
    have hc := hasLineDerivAt_radialCoeff x i j
    unfold HasLineDerivAt at hc
    have hX := ((Xop 𝕜 j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hu
    exact hc.smul hX
  have hsum := HasDerivAt.sum (u:=Finset.univ) (fun j _ => hs j)
  convert hsum using 1
  · funext t
    simp only [Finset.sum_apply,Function.comp_def,ContinuousLinearMap.coe_restrictScalars']
    exact Finset.sum_congr rfl fun _ _ => rfl
  · simp only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',zero_smul,add_zero,Finset.sum_add_distrib,add_comm]


end Bost.KK.BottOscillator

namespace Bost.KK.BottOscillator
open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

theorem derivative_weak {u du : Eu 8 → SpinSpace 𝕜} (i : Fin 8)
    (hu : Continuous u) (hdu : Continuous du) (hLu : MemLp u 2 volume) (hLdu : MemLp du 2 volume)
    (hd : ∀ x, HasLineDerivAt ℝ u (du x) x (EuclideanSpace.single i 1)) :
    2*(∫ x,realPair 𝕜 (Yop 𝕜 i (du x)) (radialP 𝕜 x (u x))) =
      ∫ x,realPair 𝕜 (u x) (Yop 𝕜 i (radialDP 𝕜 x i (u x))) := by
  let g := fun x => Yop 𝕜 i (radialP 𝕜 x (u x))
  let g₁ := fun x => Yop 𝕜 i (radialDP 𝕜 x i (u x))
  let g₂ := fun x => Yop 𝕜 i (radialP 𝕜 x (du x))
  have hLg : MemLp g 2 volume := memLp_Yop 𝕜 (memLp_radialP 𝕜 hu hLu) i
  have hLg₁ : MemLp g₁ 2 volume := memLp_Yop 𝕜 (memLp_radialDP 𝕜 hu hLu i) i
  have hLg₂ : MemLp g₂ 2 volume := memLp_Yop 𝕜 (memLp_radialP 𝕜 hdu hLdu) i
  have hgd (x : Eu 8) : HasLineDerivAt ℝ g (g₁ x+g₂ x) x (EuclideanSpace.single i 1) := by
    have hh := hasLineDerivAt_radialP_apply 𝕜 i x (hd x)
    unfold HasLineDerivAt at hh ⊢
    simpa only [g,g₁,g₂,map_add,Function.comp_def,ContinuousLinearMap.coe_restrictScalars'] using ((Yop 𝕜 i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hh
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=realPair 𝕜) (integrable_realPair 𝕜 hLdu hLg) (integrable_realPair 𝕜 hLu (hLg₁.add hLg₂))
      (integrable_realPair 𝕜 hLu hLg) (fun x _ => hd x) (fun x _ => hgd x)
  change (∫ x,realPair 𝕜 (u x) (g₁ x+g₂ x)) = -(∫ x,realPair 𝕜 (du x) (g x)) at h
  simp only [map_add] at h
  rw [integral_add (integrable_realPair 𝕜 hLu hLg₁) (integrable_realPair 𝕜 hLu hLg₂)] at h
  have h₂ : (∫ x,realPair 𝕜 (u x) (g₂ x)) = ∫ x,realPair 𝕜 (du x) (g x) := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => realPair_YP_comm 𝕜 x i (u x) (du x)
  have h₁ : (∫ x,realPair 𝕜 (Yop 𝕜 i (du x)) (radialP 𝕜 x (u x))) = -(∫ x,realPair 𝕜 (du x) (g x)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => realPair_Y 𝕜 i (du x) (radialP 𝕜 x (u x))
  rw [h₂] at h
  rw [h₁]
  change _ = ∫ x,realPair 𝕜 (u x) (g₁ x)
  linarith

theorem derivative_weak_lower {u du : Eu 8 → SpinSpace 𝕜} (i : Fin 8)
    (hu : Continuous u) (hdu : Continuous du) (hLu : MemLp u 2 volume) (hLdu : MemLp du 2 volume)
    (hd : ∀ x, HasLineDerivAt ℝ u (du x) x (EuclideanSpace.single i 1)) :
    -16*(∫ x,‖u x‖^2) ≤ 2*(∫ x,realPair 𝕜 (Yop 𝕜 i (du x)) (radialP 𝕜 x (u x))) := by
  rw [derivative_weak 𝕜 i hu hdu hLu hLdu hd,← integral_const_mul]
  apply integral_mono
  · exact ((hLu.norm.integrable_mul hLu.norm).const_mul (-16)).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  · exact integrable_realPair 𝕜 hLu (memLp_Yop 𝕜 (memLp_radialDP 𝕜 hu hLu i) i)
  · intro x
    have h := realPair_abs 𝕜 (u x) (Yop 𝕜 i (radialDP 𝕜 x i (u x)))
    have hl : ‖u x‖*‖Yop 𝕜 i (radialDP 𝕜 x i (u x))‖ ≤ 16*‖u x‖^2 := by
      rw [Yop_norm]
      calc
        _ ≤ ‖u x‖*(16*‖u x‖) := mul_le_mul_of_nonneg_left (radialDP_norm 𝕜 x i (u x)) (norm_nonneg _)
        _ = _ := by ring
    change -16*‖u x‖^2 ≤ realPair 𝕜 (u x) (Yop 𝕜 i (radialDP 𝕜 x i (u x)))
    linarith [(abs_le.mp (h.trans hl)).1]

end Bost.KK.BottOscillator
