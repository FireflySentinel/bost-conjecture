module

public import Bost.Lafforgue.Poincare.EquivariantGraphCompact
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace Bost.Lafforgue

theorem compact_comp_continuousAt_aux {G X Y Z : Type*} [TopologicalSpace G]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (D : X →L[ℂ] Y) (hD : IsCompactOperator D)
    (T : G → Y →L[ℂ] Z) (g₀ : G) (M : ℝ) (hM : ∀ᶠ g in 𝓝 g₀, ‖T g‖ ≤ M)
    (hpoint : ∀ y ∈ closure (D '' Metric.closedBall 0 1), ContinuousAt (fun g => T g y) g₀) :
    ContinuousAt (fun g => (T g).comp D) g₀ := by
  let K := closure (D '' Metric.closedBall 0 1)
  have hK : IsCompact K := hD.isCompact_closure_image_closedBall (f := D.toLinearMap) 1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ := ε/(4*(1+|M|+‖T g₀‖))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : ∀ᶠ g in 𝓝 g₀, ∀ y ∈ K, ‖(T g - T g₀) y‖ < ε/2 := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have h1 : ∀ᶠ g in 𝓝 g₀, ‖(T g - T g₀) y‖ < ε/4 := by
      filter_upwards [Metric.tendsto_nhds.1 (hpoint y hy) (ε/4) (by positivity)] with g hg
      simpa only [dist_eq_norm, sub_apply] using hg
    have h2 := (continuous_snd.tendsto (g₀,y)).eventually (Metric.ball_mem_nhds y hδ)
    filter_upwards [(continuous_fst.tendsto (g₀,y)).eventually hM,
      (continuous_fst.tendsto (g₀,y)).eventually h1,h2] with r hrM hr1 hr2
    have hn : ‖T r.1 - T g₀‖ ≤ |M|+‖T g₀‖ := (norm_sub_le _ _).trans (add_le_add (hrM.trans (le_abs_self _)) le_rfl)
    have hrδ : ‖r.2-y‖ < δ := by simpa only [Metric.mem_ball,dist_eq_norm] using hr2
    have hpart : ‖(T r.1 - T g₀) (r.2-y)‖ ≤ ε/4 := by
      calc _ ≤ ‖T r.1-T g₀‖*‖r.2-y‖ := (T r.1-T g₀).le_opNorm _
        _ ≤ (|M|+‖T g₀‖)*δ := mul_le_mul hn hrδ.le (norm_nonneg _) (by positivity)
        _ ≤ ε/4 := by
          dsimp [δ]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [hε.le]
    have he : (T r.1-T g₀) r.2 = (T r.1-T g₀) (r.2-y) + (T r.1-T g₀) y := by rw [← map_add,sub_add_cancel]
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith)
  filter_upwards [hsmall] with g hg
  rw [dist_eq_norm]
  have hb : ‖(T g).comp D - (T g₀).comp D‖ ≤ ε/2 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le (fun x hx => by
      have hx' : x ∈ Metric.closedBall 0 1 := mem_closedBall_zero_iff.2 hx.le
      have hDx : D x ∈ K := subset_closure ⟨x,hx',rfl⟩
      exact (hg (D x) hDx).le)
  exact hb.trans_lt (half_lt_self hε)

theorem strong_apply_continuousAt_aux {G X Y : Type*} [TopologicalSpace G]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : G → X →L[ℂ] Y) (g₀ : G) (M : ℝ) (hM : ∀ᶠ g in 𝓝 g₀, ‖T g‖ ≤ M)
    (f : G → X) (hf : ContinuousAt f g₀) (hT : ContinuousAt (fun g => T g (f g₀)) g₀) :
    ContinuousAt (fun g => T g (f g)) g₀ := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ := ε/(2*(1+|M|))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hM,Metric.tendsto_nhds.1 hf δ hδ,Metric.tendsto_nhds.1 hT (ε/2) (half_pos hε)] with g hgM hgf hgT
  rw [dist_eq_norm] at hgf hgT ⊢
  have he : T g (f g)-T g₀ (f g₀) = T g (f g-f g₀)+(T g (f g₀)-T g₀ (f g₀)) := by rw [map_sub]; abel
  have h1 : ‖T g (f g-f g₀)‖ ≤ ε/2 := by
    calc _ ≤ ‖T g‖*‖f g-f g₀‖ := (T g).le_opNorm _
      _ ≤ |M| * δ := mul_le_mul (hgM.trans (le_abs_self _)) hgf.le (norm_nonneg _) (abs_nonneg _)
      _ ≤ ε/2 := by dsimp [δ]; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith [hε.le]
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem actBCFOp_le (g : Q) (f : V →ᵇ Lam V) : ‖C.actBCFOp g f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro x
  rw [C.actBCFOp_apply,C.pt_norm_actRaw]
  exact f.norm_coe_le_norm _

omit [MeasurableSpace V] [BorelSpace V] in
theorem actBCFOp_inv (g : Q) (f : V →ᵇ Lam V) : C.actBCFOp g (C.actBCFOp g⁻¹ f) = f := by
  apply BoundedContinuousFunction.ext
  intro x
  exact congrFun (C.actRaw_inv_cancel g f) x

omit [MeasurableSpace V] [BorelSpace V] in
theorem actBCFOp_support (g : Q) (f : V →ᵇ Lam V) (R : ℝ)
    (hR : tsupport (f : V → Lam V) ⊆ Metric.closedBall 0 R) :
    tsupport ((C.actBCFOp g f : V →ᵇ Lam V) : V → Lam V) ⊆ Metric.closedBall 0 (‖g • (0 : V)‖+R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have h := C.pt_actRaw_eq_zero hR g x (lt_of_not_ge (fun h => hn (mem_closedBall_zero_iff.2 h)))
  exact hx (show C.actBCFOp g f x = 0 from h)

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuousAt_actBCFOp_of_support (g₀ : Q) (f : V →ᵇ Lam V) (R : ℝ)
    (hR : tsupport (f : V → Lam V) ⊆ Metric.closedBall 0 R) : ContinuousAt (fun g => C.actBCFOp g f) g₀ := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let K := Metric.closedBall (0 : V) (‖g₀ • (0 : V)‖+1+R)
  have hcont : Continuous fun g : Q => ‖g • (0 : V)‖ := (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
  have hK : IsCompact K := isCompact_closedBall _ _
  have hu := pt_unif_of_continuous (C.pt_continuous_actRaw f.continuous) g₀ hK (half_pos hε)
  filter_upwards [(hcont.tendsto g₀).eventually_lt_const (lt_add_one _),hu] with g hg hgu
  rw [dist_eq_norm]
  have hbound : ‖C.actBCFOp g f - C.actBCFOp g₀ f‖ ≤ ε/2 := (BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun x => by
    rw [BoundedContinuousFunction.sub_apply,C.actBCFOp_apply,C.actBCFOp_apply]
    by_cases hx : x ∈ K
    · exact (hgu x hx).le
    · have hx' : ‖g₀ • (0 : V)‖+1+R < ‖x‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.2 h))
      rw [C.pt_actRaw_eq_zero hR g x (by linarith),C.pt_actRaw_eq_zero hR g₀ x (by linarith),sub_self,norm_zero]
      exact (half_pos hε).le
  exact hbound.trans_lt (half_lt_self hε)

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuousAt_actBCFOp_inv_of_support (g₀ : Q) (f : V →ᵇ Lam V) (R : ℝ)
    (hR : tsupport (f : V → Lam V) ⊆ Metric.closedBall 0 R) : ContinuousAt (fun g => C.actBCFOp g⁻¹ f) g₀ := by
  let v := C.actBCFOp g₀⁻¹ f
  have h := C.continuousAt_actBCFOp_of_support g₀ v _ (C.actBCFOp_support g₀⁻¹ f R hR)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with g hg
  rw [dist_eq_norm] at hg ⊢
  have h₀ : C.actBCFOp g₀ v = f := C.actBCFOp_inv g₀ f
  rw [h₀,norm_sub_rev] at hg
  change ‖C.actBCFOp g⁻¹ f-v‖ < ε
  have h' : C.actBCFOp g⁻¹ (C.actBCFOp g v) = v := by simpa only [inv_inv] using C.actBCFOp_inv g⁻¹ v
  rw [← h',← map_sub]
  exact (C.actBCFOp_le g⁻¹ _).trans_lt hg

theorem actOp_norm_bound {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) (g : Q) :
    ‖C.actOp s p hs g‖ ≤ Real.exp (s*‖g • (0 : V)‖) :=
  (C.actOp s p hs g).opNorm_le_bound (Real.exp_pos _).le (C.norm_actLin_le s p hs g)

theorem actOp_norm_bound_local {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) (g₀ : Q) :
    ∀ᶠ g in 𝓝 g₀, ‖C.actOp s p hs g‖ ≤ Real.exp (s*(‖g₀ • (0 : V)‖+1)) := by
  have hcont : Continuous fun g : Q => ‖g • (0 : V)‖ := (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
  filter_upwards [(hcont.tendsto g₀).eventually_lt_const (lt_add_one _)] with g hg
  exact (C.actOp_norm_bound hs g).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hg.le hs))

theorem radialDiffOp_continuousAt_apply {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g₀ : Q)
    (f : V →ᵇ Lam V) (R : ℝ) (hR : tsupport (f : V → Lam V) ⊆ Metric.closedBall 0 R) :
    ContinuousAt (fun g => C.radialDiffOp hz g f) g₀ := by
  let F := fun g : Q => C.IBCFOp hz (C.actBCFOp g⁻¹ f)
  have hF : ContinuousAt F g₀ := (C.IBCFOp hz).continuous.continuousAt.comp (C.continuousAt_actBCFOp_inv_of_support g₀ f R hR)
  have hT := strong_apply_continuousAt_aux (C.actOp s p hz.2.2.1.le) g₀
    (Real.exp (s*(‖g₀ • (0 : V)‖+1))) (C.actOp_norm_bound_local hz.2.2.1.le g₀) F hF
    ((C.continuous_actOp s p hz.2.2.1.le hz.2.1 (F g₀)).continuousAt)
  exact hT.sub continuousAt_const

omit [MeasurableSpace V] [BorelSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem actBCFOp_norm_bound (g : Q) : ‖C.actBCFOp g‖ ≤ 1 := by
  let : NormedSpace ℂ (V →ᵇ Lam V) := BoundedContinuousFunction.instNormedSpace
  exact (C.actBCFOp g).opNorm_le_bound zero_le_one fun f => by rw [one_mul]; exact C.actBCFOp_le g f

set_option backward.isDefEq.respectTransparency false in
theorem radialDiffOp_norm_bound_local {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g₀ : Q) :
    ∀ᶠ g in 𝓝 g₀, ‖C.radialDiffOp hz g‖ ≤
      Real.exp (s*(‖g₀ • (0 : V)‖+1))*‖C.IBCFOp hz‖ + ‖C.IBCFOp hz‖ := by
  filter_upwards [C.actOp_norm_bound_local (s := s) (p := p) hz.2.2.1.le g₀] with g hg
  let A := C.actOp s p hz.2.2.1.le g
  let B := C.IBCFOp hz
  let D := C.actBCFOp g⁻¹
  let : NormedSpace ℂ (V →ᵇ Lam V) := BoundedContinuousFunction.instNormedSpace
  have hBD : ‖B.comp D‖ ≤ ‖B‖ := (B.opNorm_comp_le D).trans (mul_le_of_le_one_right (norm_nonneg _) (C.actBCFOp_norm_bound _))
  change ‖A.comp (B.comp D)-B‖ ≤ _
  exact (norm_sub_le _ _).trans (add_le_add ((A.opNorm_comp_le _).trans (mul_le_mul hg hBD (norm_nonneg _) (Real.exp_pos _).le)) le_rfl)

theorem localEcutOp_support_closedBall {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (R : ℝ) (hR : 0 < R) (f : V →ᵇ Lam V)
    (hf : f ∈ closure (C.localEcutOp hz R hR '' Metric.closedBall 0 1)) :
      tsupport (f : V → Lam V) ⊆ Metric.closedBall 0 R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have hxr : R < ‖x‖ := lt_of_not_ge fun h => hn (mem_closedBall_zero_iff.2 h)
  let A : Set (V →ᵇ Lam V) := {u | u x = 0}
  have hA : IsClosed A := isClosed_eq (continuous_eval_const x) continuous_const
  have hin : C.localEcutOp hz R hR '' Metric.closedBall 0 1 ⊆ A := by
    rintro _ ⟨u,hu,rfl⟩
    change ballExtendOp R hR (C.localEop hz R u) x = 0
    rw [ballExtendOp_apply,ballCut_eq_zero hxr.le,Complex.ofReal_zero,zero_smul]
  exact hx (closure_minimal hin hA hf)

set_option backward.isDefEq.respectTransparency false in
theorem nearRadialDiffOp_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (R : ℝ) (hR : 0 < R) (g₀ : Q) : ContinuousAt (fun g => C.nearRadialDiffOp hz g R hR) g₀ := by
  let : NormedSpace ℂ (V →ᵇ Lam V) := BoundedContinuousFunction.instNormedSpace
  exact compact_comp_continuousAt_aux (C.localEcutOp hz R hR) (C.localEcutOp_compact hz R hR)
    (C.radialDiffOp hz) g₀ _ (C.radialDiffOp_norm_bound_local hz g₀)
    (fun f hf => C.radialDiffOp_continuousAt_apply hz g₀ f R (C.localEcutOp_support_closedBall hz R hR f hf))

private theorem continuousAt_of_norm_approx {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
    {T : X → E} {x : X}
    (h : ∀ δ > 0, ∃ S : X → E, ContinuousAt S x ∧ ∀ᶠ y in 𝓝 x, ‖T y-S y‖≤δ) : ContinuousAt T x := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S,hS,hnear⟩ := h δ hδ
  have hx := mem_of_mem_nhds hnear
  filter_upwards [hnear,Metric.tendsto_nhds.1 hS δ hδ] with y hy hxy
  rw [dist_eq_norm] at hxy ⊢
  calc
    ‖T y-T x‖ ≤ ‖T y-S y‖+‖S y-T x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖T y-S y‖+(‖S y-S x‖+‖T x-S x‖) := by
      have h : ‖S y-T x‖ ≤ ‖S y-S x‖+‖T x-S x‖ := by
        rw [norm_sub_rev (T x) (S x)]
        exact norm_sub_le_norm_sub_add_norm_sub (S y) (S x) (T x)
      exact add_le_add le_rfl h
    _ < ε := by dsimp [δ] at *; linarith

private theorem cutoff_sub_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T R : E →L[ℂ] E) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ f, ‖T (f-R f)‖ ≤ δ*‖f‖) :
    ‖T-T.comp R‖ ≤ δ :=
  (T-T.comp R).opNorm_le_bound hδ fun f => by simpa only [map_sub,sub_apply,ContinuousLinearMap.comp_apply] using h f

private theorem JresidualOp_restrict_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hz : C.region s p) (g₀ : Q) (R : ℝ) :
    ContinuousAt (fun g => (C.JresidualOp hz g).comp (C.restrictWOp R)) g₀ := by
  obtain ⟨T,hT,hEq⟩ := C.JresidualOp_restrict_eq hz R
  have hC : ContinuousAt (fun g => (C.nearRadialDiffOp hz g T hT).comp (C.restrictWOp R)) g₀ :=
    (C.nearRadialDiffOp_continuousAt hz T hT g₀).clm_comp continuousAt_const
  exact hC.congr (.of_forall fun g => (hEq g).symm)

private theorem JresidualOp_norm_local_approx {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hz : C.region s p) (g₀ : Q) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Q → C.wLp s p →L[ℂ] C.wLp s p, ContinuousAt S g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ‖C.JresidualOp hz g-S g‖≤δ := by
  let ρ := ‖g₀ • (0 : V)‖+1
  obtain ⟨R,hR⟩ := C.JresidualOp_compl_small_uniform hz ρ δ hδ
  have hcont : Continuous fun g : Q => ‖g • (0 : V)‖ := (C.continuous_smul.comp (continuous_id.prodMk continuous_const)).norm
  have hu : ∀ᶠ g in 𝓝 g₀, ‖g • (0 : V)‖ ≤ ρ := (hcont.tendsto g₀).eventually (Iic_mem_nhds (lt_add_one _))
  exact ⟨fun g => (C.JresidualOp hz g).comp (C.restrictWOp R),C.JresidualOp_restrict_continuousAt hz g₀ R,
    hu.mono fun g hg => cutoff_sub_norm_le (C.JresidualOp hz g) (C.restrictWOp R) hδ.le (hR g hg)⟩

theorem JresidualOp_continuousAt {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g₀ : Q) :
    ContinuousAt (C.JresidualOp hz) g₀ :=
  continuousAt_of_norm_approx (C.JresidualOp_norm_local_approx hz g₀)

end Chart

end Bost.Lafforgue
