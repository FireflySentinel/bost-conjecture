module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology ContinuousLinearMap

namespace Bost.Lafforgue

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

noncomputable def compactDualMap (A : X →L[ℂ] Y) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X :=
  (ContinuousLinearMap.compL ℂ X Y ℂ).flip A

theorem compactDualMap_apply (A : X →L[ℂ] Y) (f : StrongDual ℂ Y) (x : X) :
    compactDualMap A f x = f (A x) := rfl

theorem norm_compactDualMap (A : X →L[ℂ] Y) : ‖compactDualMap A‖ = ‖A‖ := by
  apply le_antisymm
  · exact opNorm_le_bound _ (norm_nonneg _) fun f => by
      rw [mul_comm]
      exact opNorm_comp_le f A
  · apply opNorm_le_bound A (norm_nonneg (compactDualMap A))
    intro x
    apply NormedSpace.norm_le_dual_bound ℂ _ (by positivity)
    intro f
    rw [← compactDualMap_apply A f x]
    calc _ ≤ ‖compactDualMap A f‖*‖x‖ := (compactDualMap A f).le_opNorm x
      _ ≤ (‖compactDualMap A‖*‖f‖)*‖x‖ := mul_le_mul_of_nonneg_right ((compactDualMap A).le_opNorm f) (norm_nonneg _)
      _ = _ := by ring

theorem compactDualMap_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : X →L[ℂ] Y) (B : Y →L[ℂ] Z) :
    compactDualMap (B.comp A) = (compactDualMap A).comp (compactDualMap B) := by
  ext f x
  rfl

theorem isCompactOperator_compactDualMap (A : X →L[ℂ] Y) (hA : IsCompactOperator A) :
    IsCompactOperator (compactDualMap A) := by
  let K := closure (A '' Metric.closedBall 0 1)
  have hK : IsCompact K := hA.isCompact_closure_image_closedBall (f := A.toLinearMap) 1
  let U : Set (WeakDual ℂ Y) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ Y) 1
  have hU : IsCompact U := WeakDual.isCompact_closedBall _ _
  let : CompactSpace U := isCompact_iff_compactSpace.1 hU
  let F : U → StrongDual ℂ X := fun b => compactDualMap A b.1.toStrongDual
  have hb (b : U) : ‖b.1.toStrongDual‖ ≤ 1 := mem_closedBall_zero_iff.1 b.2
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.2
    intro b
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hu : ∀ᶠ b' in 𝓝 b, ∀ y ∈ K, ‖b'.1.toStrongDual y-b.1.toStrongDual y‖ < ε/2 := by
      refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
      have h1 : ∀ᶠ b' in 𝓝 b, ‖b'.1.toStrongDual y-b.1.toStrongDual y‖ < ε/4 := by
        have hc : Continuous fun f : U => f.1.toStrongDual y :=
          (WeakDual.eval_continuous y).comp continuous_subtype_val
        filter_upwards [(Metric.tendsto_nhds.1 (hc.tendsto b)) (ε/4) (by positivity)] with b' hb'
        simpa only [dist_eq_norm] using hb'
      have h2 := (continuous_snd.tendsto (b,y)).eventually (Metric.ball_mem_nhds y (show 0 < ε/8 by positivity))
      filter_upwards [(continuous_fst.tendsto (b,y)).eventually h1,h2] with z hz hyz
      have hδ : ‖z.2-y‖ < ε/8 := by simpa only [Metric.mem_ball,dist_eq_norm] using hyz
      let H := z.1.1.toStrongDual-b.1.toStrongDual
      have hH : ‖H‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hb z.1,hb b])
      have hpart : ‖H (z.2-y)‖ ≤ 2*‖z.2-y‖ := (H.le_opNorm _).trans (by gcongr)
      have he : H z.2 = H (z.2-y)+H y := by rw [← map_add,sub_add_cancel]
      change ‖H z.2‖ < _
      rw [he]
      exact (norm_add_le _ _).trans_lt (by
        change ‖H y‖ < _ at hz
        linarith)
    filter_upwards [hu] with b' hb'
    rw [dist_eq_norm]
    refine (opNorm_le_of_unit_norm (half_pos hε).le fun x hx => ?_).trans_lt (half_lt_self hε)
    change ‖b'.1.toStrongDual (A x)-b.1.toStrongDual (A x)‖ ≤ _
    exact (hb' (A x) (subset_closure ⟨x,mem_closedBall_zero_iff.2 hx.le,rfl⟩)).le
  refine ⟨Set.range F,isCompact_range hF,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : StrongDual ℂ Y) one_pos] with b hb'
  exact ⟨⟨b.toWeakDual,hb'⟩,rfl⟩

theorem compact_strong_left {ι : Type*} {l : Filter ι} (S : X →L[ℂ] Y) (hS : IsCompactOperator S)
    (T : ι → Y →L[ℂ] Y) {M : ℝ} (hM : ∀ᶠ i in l, ‖T i‖ ≤ M)
    (hT : ∀ y, Tendsto (fun i => T i y) l (𝓝 0)) :
    Tendsto (fun i => (T i).comp S) l (𝓝 0) := by
  let K := closure (S '' Metric.closedBall 0 1)
  have hK : IsCompact K := hS.isCompact_closure_image_closedBall (f := S.toLinearMap) 1
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(4*(|M|+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨D,_,hD,hcover⟩ := hK.finite_cover_balls hδ
  have hU : ∀ᶠ i in l, ∀ y ∈ K, ‖T i y‖ < ε/2 := by
    have h1 : ∀ᶠ i in l, ∀ y ∈ D, ‖T i y‖ < ε/4 := hD.eventually_all.2 fun y _ => by
      simpa only [dist_zero_right] using (Metric.tendsto_nhds.1 (hT y) (ε/4) (by positivity))
    filter_upwards [hM,h1] with i hiM hi y hy
    obtain ⟨y',hy',hyy'⟩ := mem_iUnion₂.1 (hcover hy)
    have hdist : ‖y-y'‖ < δ := by simpa only [Metric.mem_ball,dist_eq_norm] using hyy'
    have hpart : ‖T i (y-y')‖ ≤ ε/4 := by
      calc _ ≤ ‖T i‖*‖y-y'‖ := (T i).le_opNorm _
        _ ≤ (|M|+1)*δ := mul_le_mul (hiM.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) hdist.le (norm_nonneg _) (by positivity)
        _ = ε/4 := by dsimp [δ]; field_simp
    have he : T i y = T i (y-y')+T i y' := by rw [← map_add,sub_add_cancel]
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith [hi y' hy'])
  filter_upwards [hU] with i hi
  rw [dist_zero_right]
  exact (opNorm_le_of_unit_norm (half_pos hε).le fun x hx =>
    (hi (S x) (subset_closure ⟨x,mem_closedBall_zero_iff.2 hx.le,rfl⟩)).le).trans_lt (half_lt_self hε)

theorem compact_strong_right {ι : Type*} {l : Filter ι} (S : X →L[ℂ] Y) (hS : IsCompactOperator S)
    (T : ι → X →L[ℂ] X) {M : ℝ} (hM : ∀ᶠ i in l, ‖T i‖ ≤ M)
    (hT : ∀ y, Tendsto (fun i => compactDualMap (T i) y) l (𝓝 0)) :
    Tendsto (fun i => S.comp (T i)) l (𝓝 0) := by
  have h := compact_strong_left (compactDualMap S) (isCompactOperator_compactDualMap S hS)
    (fun i => compactDualMap (T i)) (hM.mono fun i hi => (norm_compactDualMap _).trans_le hi) hT
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi
  simpa only [dist_zero_right,← compactDualMap_comp,norm_compactDualMap] using hi

theorem compact_sandwich_tendsto {ι : Type*} {l : Filter ι} (S : X →L[ℂ] X) (hS : IsCompactOperator S)
    (P : ι → X →L[ℂ] X) {M : ℝ} (hM : ∀ᶠ i in l, ‖P i‖ ≤ M)
    (hP : ∀ x, Tendsto (fun i => P i x) l (𝓝 x))
    (hD : ∀ y, Tendsto (fun i => compactDualMap (P i) y) l (𝓝 y)) :
    Tendsto (fun i => (P i).comp (S.comp (P i))) l (𝓝 S) := by
  let I := ContinuousLinearMap.id ℂ X
  let T := fun i => P i-I
  have hT : ∀ᶠ i in l, ‖T i‖ ≤ M+‖I‖ := hM.mono fun i hi => (norm_sub_le _ _).trans (add_le_add hi le_rfl)
  have hl := compact_strong_left S hS T hT (fun x => by
    simpa only [T,I,sub_apply,id_apply,sub_self] using (hP x).sub_const x)
  have hd : ∀ y, Tendsto (fun i => compactDualMap (T i) y) l (𝓝 0) := by
    intro y
    have he (i : ι) : compactDualMap (T i) y = compactDualMap (P i) y-y := by
      ext x
      simp only [T,I,compactDualMap_apply,sub_apply,id_apply,map_sub]
    simpa only [he,sub_self] using (hD y).sub_const y
  have hr := compact_strong_right S hS T hT hd
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(2*(|M|+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hM,Metric.tendsto_nhds.1 hl δ hδ,Metric.tendsto_nhds.1 hr (ε/2) (half_pos hε)] with i hi hil hir
  rw [dist_zero_right] at hil hir
  rw [dist_eq_norm]
  have he : (P i).comp (S.comp (P i))-S = ((T i).comp S).comp (P i) + S.comp (T i) := by
    ext x
    simp only [T,I,comp_apply,sub_apply,id_apply,add_apply,map_sub]
    abel
  rw [he]
  have hpart : ‖((T i).comp S).comp (P i)‖ ≤ ε/2 := by
    calc _ ≤ ‖(T i).comp S‖*‖P i‖ := opNorm_comp_le _ _
      _ ≤ δ*(|M|+1) := mul_le_mul hil.le (hi.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) hδ.le
      _ = ε/2 := by dsimp [δ]; field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem strong_approximation_of_dense {ι : Type*} {l : Filter ι} {D : Set X} (hD : Dense D)
    (P : ι → X →L[ℂ] X) {M : ℝ} (hM : ∀ᶠ i in l, ‖P i‖ ≤ M)
    (hP : ∀ x ∈ D, Tendsto (fun i => P i x) l (𝓝 x)) (x : X) :
    Tendsto (fun i => P i x) l (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(2*(|M|+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.1 (hD x) δ hδ
  have hyx' : ‖x-y‖ < δ := by simpa only [dist_eq_norm] using hyx
  filter_upwards [hM,Metric.tendsto_nhds.1 (hP y hy) (ε/2) (half_pos hε)] with i hi hip
  rw [dist_eq_norm] at hip ⊢
  have he : P i x-x = (P i (x-y)-(x-y))+(P i y-y) := by rw [map_sub]; abel
  rw [he]
  have hpart : ‖P i (x-y)-(x-y)‖ ≤ ε/2 := by
    calc _ ≤ ‖P i (x-y)‖+‖x-y‖ := norm_sub_le _ _
      _ ≤ (|M|+1)*‖x-y‖ := by
        rw [add_mul,one_mul]
        exact add_le_add ((P i).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hi.trans (le_abs_self _)) (norm_nonneg _))) le_rfl
      _ ≤ (|M|+1)*δ := mul_le_mul_of_nonneg_left hyx'.le (by positivity)
      _ = _ := by dsimp [δ]; field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

end Bost.Lafforgue
