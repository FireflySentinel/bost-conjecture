module

public import Bost.Almost.UntwistedDirac
public import Bost.Lafforgue.Poincare.EquivariantSmoothRegularizer

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory LinearPMap ContinuousLinearMap Bost.Lafforgue
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local instance cliffordCoreCutoffExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordCoreCutoffInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordCoreCutoffComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

local notation "D0" => C.unweightedDirac hs

theorem smoothScalarHilbertOp_unweighted_d_graph (m : C.SmoothRealMultiplier) (x y : L2)
    (h : (x,y) ∈ (C.unweightedExteriorDerivative hs).graph) :
    (C.smoothScalarHilbertOp m 0 x,C.smoothScalarHilbertOp m 0 y+C.smoothWedgeHilbertOp m 0 x) ∈
      (C.unweightedExteriorDerivative hs).graph := by
  have he (a b : L2) : (a,b) ∈ C.twistedEdom 0 ↔ (a,b) ∈ C.unweightedEdom := by
    rw [C.twistedEdom_iff_unweighted]
    simp
  apply (graphPartial_mem _ _).mpr
  exact (he _ _).mp (C.smoothScalarHilbertOp_graph m 0 x y ((he _ _).mpr ((graphPartial_mem _ _).mp h)))

theorem smoothScalarHilbertOp_unweightedDirac (m : C.SmoothRealMultiplier) (x : L2)
    (hx : x ∈ (D0).domain) :
    C.smoothScalarHilbertOp m 0 x ∈ (D0).domain ∧
      tot D0 (C.smoothScalarHilbertOp m 0 x) =
        C.smoothScalarHilbertOp m 0 (tot D0 x) +
          (C.smoothWedgeHilbertOp m 0-star (C.smoothWedgeHilbertOp m 0)) x := by
  let A := C.smoothScalarHilbertOp m 0
  let W := C.smoothWedgeHilbertOp m 0
  have hA : star A=A := C.smoothScalarHilbertOp_selfAdjoint m 0
  have h := addAdjoint_covariant (C.unweightedExteriorDerivative_dense hs) A A W W hA
    (C.smoothScalarHilbertOp_unweighted_d_graph hs m) (C.smoothScalarHilbertOp_unweighted_d_graph hs m) hx
  exact ⟨h.1,(sub_eq_iff_eq_add.mp h.2).trans (add_comm _ _)⟩

def coreCutoffMultiplier (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R)
    (hb : ∀ x : V, ‖fderiv ℝ (GraphCutoff.cut R) x‖ ≤ B*R⁻¹) : C.SmoothRealMultiplier :=
  ⟨GraphCutoff.cut R,GraphCutoff.contDiff_cut R,1,B*R⁻¹,zero_le_one,mul_nonneg hB (inv_nonneg.mpr hR.le),
    fun x => by rw [abs_of_nonneg (GraphCutoff.cut_nonneg R x)]; exact GraphCutoff.cut_le_one R x,
    fun x => (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (C.norm_frame_symm_le x)).trans (hb x))⟩

theorem smoothWedgeHilbertOp_norm_le (m : C.SmoothRealMultiplier) (t : ℝ) :
    ‖C.smoothWedgeHilbertOp m t‖ ≤ Classical.choose C.wedgeField_bound * m.derivativeBound := by
  refine opNorm_le_bound _ (mul_nonneg (Classical.choose_spec C.wedgeField_bound).1 m.derivativeBound_nonneg)
    (fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_)
  filter_upwards [C.smoothWedgeHilbertOp_coe m t u] with x hx
  rw [hx]
  exact ((C.wedgeField (fderiv ℝ m.f) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      (((Classical.choose_spec C.wedgeField_bound).2 (fderiv ℝ m.f) x).trans
        (mul_le_mul_of_nonneg_left (m.bounded_derivative x) (Classical.choose_spec C.wedgeField_bound).1))
      (norm_nonneg _))

variable (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ R : ℝ, 0 < R → ∀ x : V, ‖fderiv ℝ (GraphCutoff.cut R) x‖ ≤ B*R⁻¹)

def coreCutoffSequence (n : ℕ) : C.SmoothRealMultiplier :=
  C.coreCutoffMultiplier B ((n:ℝ)+1) hB (by positivity) (hb _ (by positivity))

local notation "M" => (fun n => C.smoothScalarHilbertOp (C.coreCutoffSequence B hB hb n) 0)
local notation "W" => (fun n => C.smoothWedgeHilbertOp (C.coreCutoffSequence B hB hb n) 0)

theorem coreCutoffSequence_coe (n : ℕ) (u : L2) :
    (M n u : V → H) =ᵐ[C.vol] fun x => (GraphCutoff.cut ((n:ℝ)+1) x : ℂ) • u x :=
  C.smoothScalarHilbertOp_coe _ _ u

theorem coreCutoffSequence_support (n : ℕ) (u : L2) :
    ∀ᵐ x ∂C.vol, 2*((n:ℝ)+1) < ‖x‖ → M n u x = 0 := by
  filter_upwards [C.coreCutoffSequence_coe B hB hb n u] with x hx h
  rw [hx,GraphCutoff.cut_eq_zero (by positivity) h.le,Complex.ofReal_zero,zero_smul]

theorem coreCutoffSequence_tendsto (u : L2) :
    Tendsto (fun n => M n u) atTop (𝓝 u) := by
  have ha : Tendsto (fun n : ℕ => eLpNorm (fun x : V =>
      ((GraphCutoff.cut ((n:ℝ)+1) x : ℂ)-1) • u x) 2 C.vol) atTop (𝓝 0) := by
    apply GraphCutoff.tendsto_eLpNorm_of_dominated (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top (Lp.memLp u)
    · intro n
      exact ((GraphCutoff.continuous_cut _).sub continuous_const).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)
    · intro n x
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (GraphCutoff.norm_cut_sub_one_le _ _)
    · intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [GraphCutoff.eventually_cut_eq_one x] with n hn
      simp [hn]
  have hn (n : ℕ) : ‖M n u-u‖ = (eLpNorm (fun x : V =>
      ((GraphCutoff.cut ((n:ℝ)+1) x : ℂ)-1) • u x) 2 C.vol).toReal := by
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (M n u) u,C.coreCutoffSequence_coe B hB hb n u] with x hx hy
    rw [hx,Pi.sub_apply,hy,sub_smul,one_smul]
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ha
  rw [ENNReal.toReal_zero] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (h.congr fun n => (hn n).symm)

theorem coreCutoffSequence_wedge_tendsto : Tendsto W atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbd (n : ℕ) : ‖W n‖ ≤ Classical.choose C.wedgeField_bound * B * ((n:ℝ)+1)⁻¹ := by
    simpa only [coreCutoffSequence, coreCutoffMultiplier,mul_assoc] using
      C.smoothWedgeHilbertOp_norm_le (C.coreCutoffSequence B hB hb n) 0
  have hlim : Tendsto (fun n : ℕ => Classical.choose C.wedgeField_bound * B * ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp he).const_mul (Classical.choose C.wedgeField_bound * B)
  exact squeeze_zero (fun _ => norm_nonneg _) hbd hlim

private theorem graph_cutoff_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : E →ₗ.[ℂ] E} (A Z : E →L[ℂ] E)
    (h : ∀ x ∈ D.domain, A x ∈ D.domain ∧ tot D (A x) = A (tot D x)+Z x)
    {x y : E} (hp : (x,y) ∈ D.graph) : (A x,A y+Z x) ∈ D.graph := by
  have hd := h x (LinearPMap.mem_domain_of_mem_graph hp)
  have hg := graph_of_mem_domain hd.1
  rw [hd.2,tot_eq_of_graph hp] at hg
  exact hg

include hs in
theorem coreCutoffSequence_graph {x y : L2} (h : (x,y) ∈ (D0).graph) (n : ℕ) :
    (M n x,M n y+(W n-star (W n)) x) ∈ (D0).graph :=
  graph_cutoff_aux (M n) (W n-star (W n))
    (C.smoothScalarHilbertOp_unweightedDirac hs (C.coreCutoffSequence B hB hb n)) h

private theorem star_difference_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (W₀ : ℕ → E →L[ℂ] E) (hW : Tendsto W₀ atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => (W₀ n-star (W₀ n)) x) atTop (𝓝 0) := by
  have hWs : Tendsto (fun n => star (W₀ n)) atTop (𝓝 (0 : E →L[ℂ] E)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_star] using tendsto_zero_iff_norm_tendsto_zero.mp hW
  have h : Tendsto (fun n => W₀ n-star (W₀ n)) atTop (𝓝 (0 : E →L[ℂ] E)) := by
    simpa only [sub_zero] using hW.sub hWs
  let e : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E x
  have he := (e.continuous.tendsto 0).comp h
  rw [_root_.map_zero] at he
  exact he

theorem coreCutoffSequence_graph_tendsto (x y : L2) :
    Tendsto (fun n => (M n x,M n y+(W n-star (W n)) x)) atTop (𝓝 (x,y)) := by
  have hc := star_difference_tendsto W (C.coreCutoffSequence_wedge_tendsto B hB hb) x
  exact (C.coreCutoffSequence_tendsto B hB hb x).prodMk_nhds
    (by simpa only [add_zero] using (C.coreCutoffSequence_tendsto B hB hb y).add hc)

include hs in
theorem unweightedDirac_graph_closure_of_compact (K : Set (L2 × L2))
    (hK : ∀ x y : L2, (x,y) ∈ (D0).graph →
      (∃ R : ℝ, 0 < R ∧ ∀ᵐ z ∂C.vol, R < ‖z‖ → x z = 0) →
      (x,y) ∈ closure K)
    (p : L2 × L2) (hp : p ∈ (D0).graph) : p ∈ closure K := by
  obtain ⟨A,hA,hAb⟩ := GraphCutoff.exists_norm_fderiv_cut_le (V := V)
  let M₀ := fun n => C.smoothScalarHilbertOp (C.coreCutoffSequence A hA hAb n) 0
  let W₀ := fun n => C.smoothWedgeHilbertOp (C.coreCutoffSequence A hA hAb n) 0
  refine isClosed_closure.mem_of_tendsto (C.coreCutoffSequence_graph_tendsto A hA hAb p.1 p.2)
    (Eventually.of_forall fun n => ?_)
  refine hK (M₀ n p.1) (M₀ n p.2+(W₀ n-star (W₀ n)) p.1)
    (C.coreCutoffSequence_graph hs A hA hAb hp n) ?_
  exact ⟨2*((n:ℝ)+1),by positivity,C.coreCutoffSequence_support A hA hAb n p.1⟩

end Bost.Lafforgue.Chart
