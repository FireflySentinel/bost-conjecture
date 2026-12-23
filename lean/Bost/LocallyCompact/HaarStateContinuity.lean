module

public import Bost.LocallyCompact.HaarStateAdvance
public import Bost.LocallyCompact.CosetHistoryContinuity
public import Bost.An.Rows.RestartFace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops Bost.An.Rows Gr Kernel

universe uState
variable {G : Type uState} {A : Type*} [Group G] [TopologicalSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def ContinuousPathState (F : State G A) : Prop :=
  ∀ {T : Type uState} [TopologicalSpace T] [FirstCountableTopology T] (x : T → History G) (c : T → G) (v : T → ℤ → ℝ)
      (s : Finset ℤ),
    (∀ t i, (x t).b i ≠ (x t).b (i+1) → i ∈ s) →
    (∀ i, Continuous fun t => (x t).b i) → Continuous c → (∀ i, Continuous fun t => v t i) →
    ∀ I, Continuous fun t => F (x t) (c t) (v t) I

variable {F : State G A}

omit [TopologicalSpace G] [CompleteSpace A] in
theorem segment_eq_of_agree (hF : Supported F) (C : Conn G) (x : History G) (g : G)
    {v w : ℤ → ℝ} (h : ∀ i ∈ x.cuts, v i = w i) (B : ℝ) (I : Finset ℤ) :
    F.segment C B x g v I = F.segment C B x g w I := by
  simp only [State.segment,segInt,fiber,Gr.mk_apply,h 0 (by simp),hF.transport C g h]

namespace ContinuousPathState

omit [CompleteSpace A] in
private theorem continuous_partial_fixed {T : Type uState} [TopologicalSpace T]
    {F : T → (ℤ → ℝ) → A} (hf : SmoothFamily F) (hF : ∀ v, Continuous fun t => F t v)
    (v : ℤ → ℝ) (j : ℤ) :
    Continuous fun t => pd j (F t) v := by
  obtain ⟨f,hf,h⟩ := hf.run (update v j) fun i => by
    by_cases e : i = j
    · subst i
      rw [show (fun r : ℝ => update v j r j) = id by ext r; exact update_self j r v]
      exact contDiff_id
    · rw [show (fun r : ℝ => update v j r i) = fun _ => v i by ext r; simp [update_of_ne e]]
      exact contDiff_const
  have hd := ((hf.differentiable (by simp)) (v j)).hasDerivAt
  have he (t : T) : atLabel t (deriv f (v j)) = pd j (F t) v := by
    have ht := ((atLabel (A := A) t).hasFDerivAt.comp_hasDerivAt (v j) hd).deriv
    simpa only [Function.comp_def,h,pd] using ht.symm
  have hlim : TendstoUniformly
      (fun r t => r⁻¹ • (F t (update v j (v j+r))-F t v)) (fun t => pd j (F t) v) (𝓝[≠] (0:ℝ)) := by
    have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hd.tendsto_slope_zero
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with r hr t
    have hrt : dist (atLabel t (deriv f (v j))) (atLabel t (r⁻¹ • (f (v j+r)-f (v j)))) < ε :=
      hr (WithTopology.toTopology ⊥ t)
    simpa only [he,map_smul,map_sub,h,update_eq_self] using hrt
  exact hlim.continuous (Eventually.of_forall fun r =>
    ((hF (update v j (v j+r))).sub (hF v)).const_smul r⁻¹).frequently

omit [CompleteSpace A] in
private theorem continuous_smooth_fixedCoordinates {T : Type uState} [TopologicalSpace T]
    {F : T → (ℤ → ℝ) → A} (hf : SmoothFamily F) (hF : ∀ v, Continuous fun t => F t v)
    (s : Finset ℤ) (hS : ∀ t v w, (∀ i ∈ s, v i = w i) → F t v = F t w)
    (v : T → ℤ → ℝ) (hv : ∀ i, Continuous fun t => v t i) :
    Continuous fun t => F t (v t) := by
  let V (t : T) (i : s) := v t i.val
  have hV : Continuous V := continuous_pi fun i => hv i.val
  obtain ⟨f,hf,h⟩ := hf.run (updateFinset (fun _ => 0) s) (contDiff_updateFinset_apply s _)
  have hf₀ : Continuous fun t => f (V t) := hf.continuous.comp hV
  have he (t : T) : F t (v t) = atLabel t (f (V t)) := by
    rw [h]
    apply hS
    intro i hi
    simp only [updateFinset,hi,dite_true,V]
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro t₀
  let a := f (V t₀)
  have hc : Continuous fun t => atLabel t a := by
    simp only [a,h]
    exact hF _
  change Tendsto (fun t => atLabel t (f (V t))) (𝓝 t₀) (𝓝 (atLabel t₀ (f (V t₀))))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hf₀.continuousAt (x := t₀)) (ε/2) (by positivity),
    Metric.tendsto_nhds.mp (hc.continuousAt (x := t₀)) (ε/2) (by positivity)] with t h₁ h₂
  have hb : dist (atLabel t (f (V t))) (atLabel t a) < ε/2 :=
    BoundedContinuousFunction.dist_coe_le_dist (WithTopology.toTopology ⊥ t) |>.trans_lt h₁
  exact (dist_triangle _ (atLabel t a) _).trans_lt (by dsimp only [a] at h₂; linarith)

variable {X : Type*} {T : Type uState} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace T] [FirstCountableTopology T] {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o)

omit [CompleteSpace A] in
include hC in
theorem segment (hF : ContinuousPathState F) (x : T → History G) (c : T → G) (v : T → ℤ → ℝ)
    (s : Finset ℤ) (hJ : ∀ t i, (x t).b i ≠ (x t).b (i+1) → i ∈ s)
    (hx : ∀ i, Continuous fun t => (x t).b i) (hc : Continuous c)
    (hv : ∀ i, Continuous fun t => v t i) (L : ℝ) (I : Finset ℤ) :
    Continuous fun t => F.segment C L (x t) (c t) (v t) I := by
  let b (t : T × ℝ) := (x t.1).extend (c t.1)
  let u (t : T × ℝ) := update (v t.1) 1 t.2
  have hb (i : ℤ) : Continuous fun t => b t i := by
    by_cases hi : i ≤ 0
    · have h : Continuous (fun t : T × ℝ => (x t.1).b i) := (hx i).comp continuous_fst
      simpa only [b,History.extend,hi,ite_true] using h
    · have h : Continuous (fun t : T × ℝ => c t.1) := hc.comp continuous_fst
      simpa only [b,History.extend,hi,ite_false] using h
  have hu (i : ℤ) : Continuous fun t => u t i := by
    by_cases hi : i = 1
    · subst i; simpa only [u,update_self] using (continuous_snd : Continuous (Prod.snd : T × ℝ → ℝ))
    · have h : Continuous (fun t : T × ℝ => v t.1 i) := (hv i).comp continuous_fst
      simpa only [u,update_of_ne hi] using h
  have hJ' (t : T × ℝ) (i : ℤ) (hi : b t i ≠ b t (i+1)) : i ∈ insert 0 s :=
    SmoothState.extend_jumps hJ c t.1 i hi
  let y (t : T × ℝ) := (x t.1).next (c t.1)
  have hy (i : ℤ) : Continuous fun t => (y t).b i := hb (i+1)
  have hY (t : T × ℝ) (i : ℤ) (hi : (y t).b i ≠ (y t).b (i+1)) :
      i ∈ (insert 0 s).image (·-1) := Finset.mem_image.mpr ⟨i+1,hJ' t (i+1) hi,by omega⟩
  let J := (insert 1 I).image (·-1)
  have hA : Continuous fun t : T × ℝ => F (y t) (c t.1) (u t ∘ Reidx.shift 1) J :=
    hF y (c ∘ Prod.fst) (fun t => u t ∘ Reidx.shift 1) _ hY hy (hc.comp continuous_fst) (fun i => hu (i+1)) J
  have hz : Continuous fun t : T × ℝ => C.z (b t) 0 1 (u t) :=
    continuous_cosetTransport_on_fixedJumps hC b u _ hJ' hb hu 0 1
  let f (t : T) (r : ℝ) := C.z (b (t,r)) 0 1 (u (t,r)) • F (y (t,r)) (c t) (u (t,r) ∘ Reidx.shift 1) J
  have hf : Continuous f.uncurry := hz.smul hA
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := L) hf (hv 0)
  have hneg : Continuous fun t => ∫ r in v t 0..L, f t r := by
    have he (t : T) : (∫ r in v t 0..L, f t r) = -(∫ r in L..v t 0, f t r) :=
      intervalIntegral.integral_symm _ _
    have hneg' : Continuous (fun t => -(∫ r in L..v t 0, f t r)) := hI.neg
    simpa only [← he] using hneg'
  simpa only [State.segment,segInt,fiber,Gr.mk_apply,State.transport,Conn.along,State.front,pull,
    Gr.smul_apply,push_shift_apply,f,b,u,y,J] using (show Continuous (fun t => ((-1:ℤ)^I.card) • (∫ r in v t 0..L, f t r)) from hneg.fun_const_smul _)

variable {κ : Type uState} [MeasurableSpace κ] {μ : Measure κ} {M : ℝ}
  {g : G → κ → G} {w : HaarFamilyWeight (ι := G) (A := A) μ M}

include hC in
theorem haarAdvance [FirstCountableTopology G] (hF : ContinuousPathState F) (hs : SmoothState F)
    (hS : Supported F) (hpatterns : C.FinitePatterns)
    (hg : ∀ t, Continuous fun c => g c t) (hgm : ∀ c, StronglyMeasurable (g c))
    (hw : ∀ t, Continuous fun q : G × A => w.act q.1 t q.2)
    (B : κ → ℝ) (hB : Integrable B μ) (hb : ∀ c t, ‖w.act c t‖ ≤ B t) (L : ℝ) :
    ContinuousPathState (LocallyCompact.haarAdvance C g w F L) := by
  intro T _ _ x c v s hJ hx hc hv I
  by_cases hi : 1 ∈ I
  · simpa only [LocallyCompact.haarAdvance,Gr.mk_apply,ite_eq_left hi] using
      (continuous_const : Continuous (fun _ : T => (0:A)))
  simp only [LocallyCompact.haarAdvance,Gr.mk_apply,ite_eq_right hi]
  have hm (u : T) : StronglyMeasurable (fun t => F.segment C L (x u) (g (c u) t) (v u) I) := by
    have h := hF.segment hC (fun _ : G => x u) id (fun _ => v u) (x u).tame.toFinset
      (fun _ j hj => (x u).tame.mem_toFinset.mpr hj) (fun _ => continuous_const) continuous_id
      (fun _ => continuous_const) L I
    exact h.comp_stronglyMeasurable (hgm (c u))
  rw [continuous_iff_continuousAt]
  intro t₀
  let J := insert (0:ℤ) s
  let V (t : T) (j : J) := v t j.val
  have hV : Continuous V := continuous_pi fun j => hv j.val
  have hSm : SmoothFamily (fun (q : T × κ) y => F.segment C L (x q.1) (g (c q.1) q.2) y I) :=
    hs.segment hpatterns (fun q => hJ q.1) (fun q : T × κ => g (c q.1) q.2) L I
  obtain ⟨f,hf,hf'⟩ := hSm.run (updateFinset (fun _ => 0) J) (contDiff_updateFinset_apply J _)
  let E := ‖f (V t₀)‖+1
  have hE : ∀ᶠ t in 𝓝 t₀, ‖f (V t)‖ ≤ E :=
    ((hf.continuous.comp hV).norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖f (V t₀)‖))).mono fun _ ht => ht.le
  have hbound : ∀ᶠ u in 𝓝 t₀, ∀ᵐ t ∂μ,
      ‖w.act (c u) t (F.segment C L (x u) (g (c u) t) (v u) I)‖ ≤ B t*E := by
    filter_upwards [hE] with u hu
    refine ae_of_all _ fun t => ?_
    have he (i : ℤ) (hi : i ∈ (x u).cuts) : updateFinset (fun _ => (0:ℝ)) J (V u) i = v u i := by
      have hj : i ∈ J := Finset.mem_insert.mpr ((History.mem_cuts.mp hi).imp_right (hJ u i))
      simp only [updateFinset,hj,dite_true,V]
    have hseg : ‖F.segment C L (x u) (g (c u) t) (v u) I‖ ≤ E := by
      rw [← segment_eq_of_agree hS C (x u) (g (c u) t) he L I,← hf' (V u) (u,t)]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans hu
    exact ((w.act (c u) t).le_opNorm _).trans
      (mul_le_mul (hb (c u) t) hseg (norm_nonneg _) ((norm_nonneg (w.act (c u) t)).trans (hb (c u) t)))
  apply continuousAt_of_dominated (bound := fun t => B t*E)
    (Eventually.of_forall fun u => (w.stronglyMeasurable_apply (hm u) (c u)).aestronglyMeasurable) hbound
    (hB.mul_const E)
  refine ae_of_all _ fun t => ?_
  exact ((hw t).comp (hc.prodMk (hF.segment hC x (fun u => g (c u) t) v s hJ hx
    ((hg t).comp hc) hv L I))).continuousAt

omit [CompleteSpace A] in
include hC in
theorem segment_stronglyMeasurable [FirstCountableTopology G] (hF : ContinuousPathState F)
    (hg : ∀ c, StronglyMeasurable (g c)) (x : History G) (c : G) (v : ℤ → ℝ) (I : Finset ℤ) (L : ℝ) :
    StronglyMeasurable fun t => F.segment C L x (g c t) v I := by
  have h := hF.segment hC (fun _ : G => x) id (fun _ => v) x.tame.toFinset
    (fun _ j hj => x.tame.mem_toFinset.mpr hj) (fun _ => continuous_const) continuous_id
    (fun _ => continuous_const) L I
  exact h.comp_stronglyMeasurable (hg c)

omit [Group G] [CompleteSpace A] in
theorem restart (hF : ContinuousPathState F) (hS : Supported F) : ContinuousPathState F.restart := by
  intro T _ _ x c v s hJ hx hc hv I
  let S := insert (0:ℤ) s
  have he (t : T) : (x t).cuts ⊆ S := fun i hi =>
    Finset.mem_insert.mpr ((History.mem_cuts.mp hi).imp_right (hJ t i))
  simp_rw [hS.restart_eq _ _ _ (he _),pack]
  have hcut : Continuous fun t => cut (v t 0) := cut_smooth.continuous.comp (hv 0)
  refine hcut.smul (continuous_finsetSum _ fun J _ => ?_)
  exact (hF x c (fun t => centreTime (v t)) s hJ hx hc (fun i => (hv i).sub (hv 0)) J).const_smul _

omit [CompleteSpace A] in
omit [Group G] in
theorem partial_on_chart (hF : ContinuousPathState F) (hS : Supported F) (hs : SmoothState F)
    (x : T → History G) (c : T → G) (v : T → ℤ → ℝ) (s : Finset ℤ)
    (hJ : ∀ t i, (x t).b i ≠ (x t).b (i+1) → i ∈ s)
    (hx : ∀ i, Continuous fun t => (x t).b i) (hc : Continuous c)
    (hv : ∀ i, Continuous fun t => v t i) (I : Finset ℤ) (i : ℤ) :
    Continuous fun t => pd i (fun z => F (x t) (c t) z I) (v t) := by
  let J := insert (0:ℤ) s
  have hcuts (t : T) : (x t).cuts ⊆ J := fun i hi =>
    Finset.mem_insert.mpr ((History.mem_cuts.mp hi).imp_right (hJ t i))
  let f (t : T) (z : ℤ → ℝ) := F (x t) (c t) z I
  have hf : SmoothFamily f := hs.family x c s hJ _
  refine continuous_smooth_fixedCoordinates (hf.pd i) ?_ J ?_ v hv
  · intro z
    exact continuous_partial_fixed hf (fun w => hF x c (fun _ => w) s hJ hx hc (fun _ => continuous_const) _) z i
  · intro t z u hzu
    by_cases hj : i ∈ J
    · have he : (fun r => f t (update z i r)) = (fun r => f t (update u i r)) := by
        funext r
        apply congrArg (fun a : Gr A => a I)
        apply (hS (x t) (c t)).eq
        intro l hl
        by_cases h : l = i
        · subst l; simp [update_self]
        · simp only [update_of_ne h,hzu l (hcuts t hl)]
      simp only [pd,he,hzu i hj]
    · have hz (w : ℤ → ℝ) : (fun r => f t (update w i r)) = (fun _ => f t w) := by
        funext r
        apply congrArg (fun a : Gr A => a I)
        apply (hS (x t) (c t)).eq
        intro l hl
        exact update_of_ne (show l ≠ i from fun e => hj (by rw [← e]; exact hcuts t hl)) r w
      simp only [pd,hz,deriv_const]

omit [CompleteSpace A] in
omit [Group G] in
theorem exterior (hF : ContinuousPathState F) (hS : Supported F) (hs : SmoothState F) :
    ContinuousPathState (fun x c => d (F x c)) := by
  intro T _ _ x c v s hJ hx hc hv I
  simp only [d_apply]
  exact continuous_finsetSum I fun i _ =>
    (hF.partial_on_chart hS hs x c v s hJ hx hc hv (I.erase i) i).const_smul ((-1:ℤ)^(I.filter (· < i)).card)

omit [CompleteSpace A] in
include hC in
theorem diff (hF : ContinuousPathState F) (hS : Supported F) (hs : SmoothState F) :
    ContinuousPathState (F.diff C) := by
  intro T _ _ x c v s hJ hx hc hv I
  have hpd (i : ℤ) := hF.partial_on_chart hS hs x c v s hJ hx hc hv (I.erase i) i
  have hθ (i : ℤ) : Continuous fun t => C.endpoint (x t).b (v t) 0 i :=
    continuous_cosetEndpoint_on_fixedJumps hC (fun t => (x t).b) v s hJ hx hv 0 i
  simp only [State.diff,cov,Gr.add_apply,d_apply,Conn.liftForm,Conn.form,mapHom_oneForm,
    oneForm_mul_apply,← Algebra.smul_def]
  let ε (i : ℤ) := (-1:ℤ)^(I.filter (· < i)).card
  refine (continuous_finsetSum I fun i _ => (hpd i).const_smul (ε i)).add
    (continuous_finsetSum I fun i _ => ?_)
  exact ((hθ i).smul (hF x c v s hJ hx hc hv (I.erase i))).const_smul (ε i)

end ContinuousPathState

end Bost.LocallyCompact
