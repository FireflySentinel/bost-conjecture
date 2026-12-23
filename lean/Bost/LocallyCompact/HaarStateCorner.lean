module

public import Bost.LocallyCompact.HaarStateAdvance
public import Bost.An.Rows.RestartFace

@[expose] public section

noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops Bost.An.Rows Gr Kernel

variable {H κ : Type} {A : Type*} [Group H] [MeasurableSpace κ]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {μ : Measure κ} {M : ℝ}
  {g : H → κ → H} {w : HaarFamilyWeight (ι := H) (A := A) μ M} {F : State H A}

def HaarCorner (g : H → κ → H) (w : HaarFamilyWeight (ι := H) (A := A) μ M) (F : State H A) : Prop :=
  ∀ x c v I, Integrable (fun t => w.act c t (F x (g c t) v I)) μ ∧
    (∫ t, w.act c t (F x (g c t) v I) ∂μ) = F x c v I

namespace HaarCorner

omit [Group H] [CompleteSpace A] in
theorem cutDerivative (h : HaarCorner g w F) (hf : SmoothState F)
    (x : History H) (c : H) (v : ℤ → ℝ) (I : Finset ℤ) (i : ℤ) :
    Integrable (fun t => w.act c t (pd i (fun z => F x (g c t) z I) v)) μ ∧
    (∫ t, w.act c t (pd i (fun z => F x (g c t) z I) v) ∂μ) = pd i (fun z => F x c z I) v := by
  let f (s : ℝ) (t : κ) := w.act c t (F x (g c t) (update v i s) I)
  let d (s : ℝ) (t : κ) := w.act c t (pd i (fun z => F x (g c t) z I) (update v i s))
  have hd (t : κ) (s : ℝ) : HasDerivAt (fun r => f r t) (d s t) s :=
    (w.act c t).hasFDerivAt.comp_hasDerivAt s (((hf.fixed x I).cd (g c t)).hasDerivAt_update (by simp) i v s)
  obtain ⟨K,hK⟩ := ((hf.fixed x I).pd i).local_bound v i
  let U := {s : ℝ | ∀ r : H, ‖pd i (fun z => F x r z I) (update v i s)‖ ≤ K}
  let k (t : κ) := w.bound c t*K
  have hU : U ∈ 𝓝 (v i) := hK
  have hk : Integrable k μ := (w.integrable c).mul_const K
  have hB : ∀ᵐ t ∂μ, ∀ s ∈ U, ‖d s t‖ ≤ k t := ae_of_all _ fun t s hs =>
    ((w.act c t).le_opNorm _).trans (mul_le_mul (w.op_norm_le c t) (hs (g c t))
      (norm_nonneg _) ((norm_nonneg _).trans (w.op_norm_le c t)))
  have hmeas (s : ℝ) : AEStronglyMeasurable (f s) μ := (h x c (update v i s) I).1.aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (d (v i)) μ := by
    let u (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
    have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
    have hu : Tendsto u atTop (𝓝[≠] (0:ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u (tendsto_inv_atTop_zero.comp htop) ?_
      exact Eventually.of_forall fun n => by change u n ≠ 0; dsimp [u]; positivity
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((hmeas (v i+u n)).sub (hmeas (v i))).const_smul (u n)⁻¹)
      (ae_of_all _ fun t => (hd t (v i)).tendsto_slope_zero.comp hu)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := d) hU
    (Eventually.of_forall hmeas) (h x c (update v i (v i)) I).1 hmeas' hB hk
    (ae_of_all _ fun t s _ => hd t s)
  have hder := (he.2.congr_of_eventuallyEq (Eventually.of_forall fun s => (h x c (update v i s) I).2.symm)).deriv
  exact ⟨by simpa only [d,update_eq_self] using he.1, by simpa only [d,pd,update_eq_self] using hder.symm⟩

omit [CompleteSpace A] in
theorem diff (h : HaarCorner g w F) (hf : SmoothState F) (C : Conn H) : HaarCorner g w (F.diff C) := by
  intro x c v I
  let ε := fun i => ((-1:ℤ)^(I.filter (· < i)).card : ℤ)
  let a := fun i => C.endpoint x.b v 0 i
  let u := fun i t => w.act c t (pd i (fun z => F x (g c t) z (I.erase i)) v)
  let b := fun i t => w.act c t (F x (g c t) v (I.erase i))
  have hrow (t : κ) : w.act c t (F.diff C x (g c t) v I) =
      (∑ i ∈ I, (ε i : ℝ) • u i t) + ∑ i ∈ I, (ε i : ℝ) • (a i • b i t) := by
    simp only [State.diff,cov,Gr.add_apply,d_apply,Conn.liftForm,Conn.form,mapHom_oneForm,
      oneForm_mul_apply,map_add,map_sum,map_zsmul,← Algebra.smul_def,map_smul,a,b,u,ε,
      Int.cast_smul_eq_zsmul]
  have htarget : F.diff C x c v I =
      (∑ i ∈ I, (ε i : ℝ) • pd i (fun z => F x c z (I.erase i)) v) +
        ∑ i ∈ I, (ε i : ℝ) • (a i • F x c v (I.erase i)) := by
    simp only [State.diff,cov,Gr.add_apply,d_apply,Conn.liftForm,Conn.form,mapHom_oneForm,
      oneForm_mul_apply,← Algebra.smul_def,a,ε,Int.cast_smul_eq_zsmul]
  have hu (i : ℤ) (_ : i ∈ I) : Integrable (fun t => (ε i : ℝ) • u i t) μ :=
    (cutDerivative h hf x c v (I.erase i) i).1.smul (ε i : ℝ)
  have hc (i : ℤ) (_ : i ∈ I) : Integrable (fun t => (ε i : ℝ) • (a i • b i t)) μ :=
    ((h x c v (I.erase i)).1.smul (a i)).smul (ε i : ℝ)
  simp_rw [hrow]
  refine ⟨(integrable_finsetSum I hu).add (integrable_finsetSum I hc),?_⟩
  rw [integral_add (integrable_finsetSum I hu) (integrable_finsetSum I hc),
    integral_finsetSum I hu,integral_finsetSum I hc,htarget]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul,(cutDerivative h hf x c v (I.erase i) i).2]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul,integral_smul,(h x c v (I.erase i)).2]

omit [Group H] [CompleteSpace A] in
theorem restart (h : HaarCorner g w F) : HaarCorner g w F.restart := by
  intro x c v I
  let S := (x.cuts.erase 0).powerset
  let a := fun J t => terminal 0 J I • w.act c t (F x (g c t) (centreTime v) J)
  have ha (J : Finset ℤ) (_ : J ∈ S) : Integrable (a J) μ :=
    (h x c (centreTime v) J).1.smul (terminal 0 J I)
  have hrow (t : κ) : w.act c t (F.restart x (g c t) v I) = cut (v 0) • ∑ J ∈ S, a J t := by
    simp only [State.restart,Gr.mk_apply,pack,S,a,map_smul,map_sum]
  simp_rw [hrow]
  refine ⟨(integrable_finsetSum S ha).smul (cut (v 0)),?_⟩
  rw [integral_smul,integral_finsetSum S ha]
  simp only [State.restart,Gr.mk_apply,pack,S,a,integral_smul,(h _ _ _ _).2]

end HaarCorner
end Bost.LocallyCompact
