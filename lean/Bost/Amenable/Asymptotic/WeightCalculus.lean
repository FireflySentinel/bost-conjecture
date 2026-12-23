module

public import Bost.Amenable.Asymptotic.Rho
public import Bost.Amenable.Asymptotic.Extension
public import Bost.Amenable.Asymptotic.ExtendZero
public import Bost.Amenable.Asymptotic.CubeElement
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement

theorem tendsto_of_rhoWeight {F : Type*} [SeminormedAddCommGroup F] (d : openCube 1 → F)
    (h1 : ∀ x, rhoWeight x = 1 → d x = 0)
    (h0 : ∀ ε > 0, ∃ δ > 0, ∀ x, rhoWeight x < δ → ‖d x‖ < ε) :
    Tendsto d (cocompact (openCube 1)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := h0 ε hε
  have hcont : Continuous fun y : Fin 1 → I => (y 0 : ℝ) :=
    continuous_subtype_val.comp (continuous_apply 0)
  let K : Set (Fin 1 → I) := {y | δ / (1 + δ) ≤ (y 0 : ℝ) ∧ (y 0 : ℝ) ≤ 1 / 2}
  have hK : IsCompact K :=
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)).isCompact
  have hsub : K ⊆ openCube 1 := by
    intro y hy
    refine (mem_openCube_one y).mpr ⟨lt_of_lt_of_le (div_pos hδ (by linarith)) hy.1, ?_⟩
    exact lt_of_le_of_lt hy.2 (by norm_num)
  have hc : IsCompact ((Subtype.val : openCube 1 → (Fin 1 → I)) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])
  filter_upwards [hc.compl_mem_cocompact] with x hx
  rw [dist_zero_right]
  have hx1 := (openCube_one_coord x).2
  have hd : 0 < 1 - (x.val 0 : ℝ) := sub_pos.mpr hx1
  rcases lt_or_ge (x.val 0 : ℝ) (δ / (1 + δ)) with hlt | hge
  · refine h x (lt_of_le_of_lt (min_le_right _ _) ?_)
    change (x.val 0 : ℝ) / (1 - x.val 0) < δ
    rw [div_lt_iff₀ hd]
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ)] at hlt
    linarith
  · have hhalf : 1 / 2 < (x.val 0 : ℝ) := by
      by_contra hcon
      exact hx ⟨hge, not_lt.mp hcon⟩
    have hw : rhoWeight x = 1 := by
      refine min_eq_left ?_
      change 1 ≤ (x.val 0 : ℝ) / (1 - x.val 0)
      rw [le_div_iff₀ hd]
      linarith
    rw [h1 x hw, norm_zero]
    exact hε

variable {A : Type*} [CStarAlgebra A]

theorem tendsto_rhoWeight_cfc (u : Set.Ici (1 : ℝ) → A) (hsa : ∀ t, IsSelfAdjoint (u t))
    (hsp : ∀ t, spectrum ℝ (u t) ⊆ Icc 0 1) (g : ℝ → ℝ) (hg : Continuous g) (g0 : g 0 = 0) :
    Tendsto (fun x => (rhoWeight x : ℂ) • cfc g (u (rhoTime x)) -
      cfc g ((rhoWeight x : ℂ) • u (rhoTime x))) (cocompact (openCube 1)) (𝓝 0) := by
  refine tendsto_of_rhoWeight _ (fun x hx => ?_) fun ε hε => ?_
  · rw [hx, Complex.ofReal_one, one_smul, one_smul, sub_self]
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hg.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    obtain ⟨η, hη, hsmall⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) (ε / 4)
      (by positivity)
    have hq : 0 < ε / (4 * (M + 1)) := by positivity
    refine ⟨min (η / 2) (ε / (4 * (M + 1))), lt_min (half_pos hη) hq, fun x hx => ?_⟩
    have hm := rhoWeight_nonneg x
    have hm1 := rhoWeight_le_one x
    have h1 : ‖(rhoWeight x : ℂ) • cfc g (u (rhoTime x))‖ ≤ ε / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hm]
      have h2 : ‖cfc g (u (rhoTime x))‖ ≤ M + 1 :=
        norm_cfc_le (by linarith) fun t ht => (hM t (hsp _ ht)).trans (by linarith)
      refine (mul_le_mul (hx.le.trans (min_le_right _ _)) h2 (norm_nonneg _) hq.le).trans_eq ?_
      field_simp
    have e : (rhoWeight x : ℂ) • u (rhoTime x) =
        cfc (fun t : ℝ => rhoWeight x * t) (u (rhoTime x)) := by
      rw [cfc_const_mul_id (rhoWeight x) (u (rhoTime x)) (hsa _), Complex.coe_smul]
    have h3 : ‖cfc g ((rhoWeight x : ℂ) • u (rhoTime x))‖ ≤ ε / 4 := by
      rw [e, ← cfc_comp' g (fun t : ℝ => rhoWeight x * t) (u (rhoTime x)) hg.continuousOn
        (continuous_const.mul continuous_id).continuousOn (hsa _)]
      refine norm_cfc_le (by positivity) fun t ht => ?_
      have ht' := hsp _ ht
      have h4 : dist (rhoWeight x * t) 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hm ht'.1)]
        have h5 : rhoWeight x * t ≤ rhoWeight x := mul_le_of_le_one_right hm ht'.2
        have h6 := hx.le.trans (min_le_left _ _)
        linarith
      have h7 := hsmall h4
      rw [g0, dist_zero_right] at h7
      exact h7.le
    exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)

theorem cfc_complex_eq_real {a : A} (ha : IsSelfAdjoint a) (hs : spectrum ℝ a ⊆ Icc 0 1)
    (f : ℂ → ℂ) (h : ℝ → ℝ) (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t = h t) :
    cfc f a = cfc h a := by
  rw [cfc_real_eq_complex h ha]
  refine cfc_congr fun z hz => ?_
  have e : z = (z.re : ℂ) := ha.mem_spectrum_eq_re hz
  have hz' : z.re ∈ spectrum ℝ a := by
    refine (spectrum.algebraMap_mem_iff ℂ).mp ?_
    change (z.re : ℂ) ∈ spectrum ℂ a
    rwa [← e]
  change f z = (h z.re : ℂ)
  rw [← hf z.re (hs hz'), ← e]

theorem extendZero_cubeElem (g : C(I, ℂ)) (g0 : g 0 = 0) (g1 : g 1 = 0) (h : ℝ → ℝ)
    (hg : ∀ t : I, g t = h t) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    extendZero cubeCoordinate (cubeElem g g0 g1) t = h t := by
  by_cases hr : t ∈ range cubeCoordinate
  · obtain ⟨x, rfl⟩ := hr
    rw [extendZero_apply cubeCoordinate isOpenEmbedding_cubeCoordinate, cubeElem_apply, hg]
    rfl
  · have e : extendZero cubeCoordinate (cubeElem g g0 g1) t = 0 := by
      change Function.extend cubeCoordinate (cubeElem g g0 g1) 0 (t : ℂ).re = 0
      exact extend_eq_zero cubeCoordinate _ hr
    rw [e]
    rw [range_cubeCoordinate] at hr
    have h01 : t = 0 ∨ t = 1 := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact Or.inl h0.symm
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact Or.inr h1
      exact absurd ⟨h0, h1⟩ hr
    rcases h01 with rfl | rfl
    · have h2 := hg 0
      rw [g0, Set.Icc.coe_zero] at h2
      exact h2
    · have h2 := hg 1
      rw [g1, Set.Icc.coe_one] at h2
      exact h2

end Bost.Asymptotic
