module

public import Bost.LocallyCompact.HaarSmoothFamily
public import Bost.LocallyCompact.HaarPathTest
public import Bost.An.Rows.FaceIntegral

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace Bost.LocallyCompact

open Bost.An Bost.An.Ops Bost.An.Rows Gr

universe uState
variable {H κ : Type uState} {A : Type*} [Group H] [MeasurableSpace κ]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {μ : Measure κ} {M : ℝ}
  (C : Conn H) (g : H → κ → H) (w : HaarFamilyWeight (ι := H) (A := A) μ M)
  (F : State H A) (L : ℝ)

def haarAdvance : State H A := fun x c v => ⟨fun I =>
  if 1 ∈ I then 0 else ∫ t, w.act c t (F.segment C L x (g c t) v I) ∂μ⟩

variable {C g w F L}

theorem smooth_haarAdvance (hF : SmoothState F) (hC : C.FinitePatterns)
    (hm : ∀ x c v I, StronglyMeasurable fun t => F.segment C L x (g c t) v I) :
    SmoothState (haarAdvance C g w F L) := by
  constructor
  intro ι x c s hx I
  by_cases hi : 1 ∈ I
  · simpa only [haarAdvance,Gr.mk_apply,ite_eq_left hi] using (SmoothFamily.zero (ι := ι) (A := A))
  · have hS : SmoothFamily fun (z : ι × κ) v => F.segment C L (x z.1) (g (c z.1) z.2) v I :=
      hF.segment hC (fun a => hx a.1) (fun z : ι × κ => g (c z.1) z.2) L I
    simpa only [haarAdvance,Gr.mk_apply,ite_eq_right hi,HaarFamilyWeight.reindex] using
      (w.reindex c).smooth hS (fun v i => hm (x i) (c i) v I)

omit [CompleteSpace A] in
theorem TopCut.haarAdvance (hL : TopCut F L) : TopCut (haarAdvance C g w F L) L := by
  intro x c v hv
  ext I
  simp only [LocallyCompact.haarAdvance,Gr.mk_apply,hL.segment_zero C x _ v hv,map_zero,integral_zero,ite_self,Gr.zero_apply]

private theorem integrable_haarAdvance_density (hF : SmoothState F) (hC : C.FinitePatterns)
    (x : History H) (c : H) (v : ℤ → ℝ) (B : ℝ) (I : Finset ℤ)
    (hm : StronglyMeasurable fun t => F.segment C B x (g c t) v I) :
    Integrable (fun t => w.act c t (F.segment C B x (g c t) v I)) μ := by
  obtain ⟨K,hK⟩ := (hF.fixed_segment hC x B I).bound v
  let f : BFamily (H × κ) A := bf (fun z => F.segment C B x (g c z.2) v I) K (fun z => hK (g c z.2))
  have hf : f ∈ (stronglyMeasurableSlices : Submodule ℝ (BFamily (H × κ) A)) := fun _ => hm
  exact w.integrable_apply ⟨f,hf⟩ c

theorem haarAdvance_integral (hF : SmoothState F) (hC : C.FinitePatterns) (hL : TopCut F L)
    (hm : ∀ x c v I, StronglyMeasurable fun t => F.segment C L x (g c t) v I)
    (j : Row H) (B : ℝ) (hB : L ≤ B) :
    Integrable (fun t => w.act j.c t (F.segment C B j.x (g j.c t) j.v j.I)) μ ∧
      (∫ t, w.act j.c t (F.segment C B j.x (g j.c t) j.v j.I) ∂μ) = (haarAdvance C g w F L).read j := by
  have hn : 1 ∉ j.I := fun e => (by decide : ¬(1:ℤ) ≤ 0) (j.old _ e)
  simp only [State.read,haarAdvance,Gr.mk_apply,ite_eq_right hn,hL.segment_eq hF C _ _ _ _ hB]
  exact ⟨integrable_haarAdvance_density hF hC j.x j.c j.v L j.I (hm _ _ _ _),trivial⟩

omit [CompleteSpace A] in
theorem supported_haarAdvance (h : Supported F) : Supported (haarAdvance C g w F L) := by
  intro x c
  constructor
  · intro v v' he
    ext I
    simp only [haarAdvance,State.segment,segInt,fiber,mk_apply,he 0 (by simp),h.transport C _ he]
  · intro v I i hi hn
    by_cases e : i = 1
    · subst i; simp [haarAdvance,hi]
    simp only [haarAdvance,mk_apply]
    split
    · rfl
    · apply integral_eq_zero_of_ae
      refine ae_of_all _ fun t => ?_
      let h₀ := g c t
      have hj : i-1 ∉ (x.next h₀).cuts := by
        intro hk
        rcases x.next_mem h₀ hk with he|he
        · omega
        exact hn (by simpa using he)
      have hz (s : ℝ) := (h (x.next h₀) h₀).zero (update v 1 s ∘ Reidx.shift 1)
        ((insert 1 I).image (·-1)) (i-1)
        (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hi)) hj
      change w.act c t (F.segment C L x h₀ v I) = 0
      simp only [State.segment,segInt,fiber,mk_apply,State.transport,Conn.along,Gr.smul_apply,
        State.front,pull,push_shift_apply,hz,smul_zero,intervalIntegral.integral_zero,map_zero]

theorem faces_haarAdvance (h : Faces F) (hF : SmoothState F) (hC : C.FinitePatterns) (hL : TopCut F L)
    (hm : ∀ x c v I, StronglyMeasurable fun t => F.segment C L x (g c t) v I) :
    Faces (haarAdvance C g w F L) := by
  intro x y k hx c v hv I hi
  let T := (collapse k).lifts I
  let a (J : Finset ℤ) (t : κ) := w.act c t (F.segment C L y (g c t) (v ∘ collapse k) J)
  have hI₁ : 1 ∉ I := fun e => (by decide : ¬(1:ℤ) ≤ 0) (hi _ e)
  have hJ₁ (J : Finset ℤ) (hJ : J ∈ T) : 1 ∉ J :=
    fun e => (by decide : ¬(1:ℤ) ≤ 0) (collapse_old hx.old hi hJ _ e)
  have hJ (J : Finset ℤ) (hJ : J ∈ T) : haarAdvance C g w F L y c (v ∘ collapse k) J = ∫ t, a J t ∂μ := by
    simp only [haarAdvance,mk_apply,ite_eq_right (hJ₁ J hJ),a]
  have ha (J : Finset ℤ) (_ : J ∈ T) : Integrable (a J) μ :=
    integrable_haarAdvance_density hF hC y c (v ∘ collapse k) L J (hm _ _ _ _)
  rw [pull,push_apply,Finset.sum_congr rfl hJ,← integral_finsetSum _ ha]
  simp only [haarAdvance,mk_apply,ite_eq_right hI₁]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [a,← map_sum]
  exact congrArg (w.act c t) (h.segment hx hv hi hF hL C (g c t))

theorem stronglyMeasurable_cutDerivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → κ → E) (d : κ → E) (s : ℝ)
    (hf : ∀ u, StronglyMeasurable (f u)) (hd : ∀ t, HasDerivAt (fun u => f u t) (d t) s) :
    StronglyMeasurable d := by
  let u (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u (tendsto_inv_atTop_zero.comp htop) ?_
    exact Eventually.of_forall fun n => by change u n ≠ 0; dsimp [u]; positivity
  let F (n : ℕ) (t : κ) := (u n)⁻¹ • (f (s+u n) t-f s t)
  refine stronglyMeasurable_of_tendsto (f := F) atTop (fun n => ((hf _).sub (hf _)).const_smul _) ?_
  exact tendsto_pi_nhds.mpr fun t => (hd t).tendsto_slope_zero.comp hu

theorem haarPathTest_of_smoothState (hF : SmoothState F) (hS : Supported F) (hC : C.FinitePatterns) (hL : TopCut F L)
    (hFmeas : ∀ x c v I, StronglyMeasurable fun t => F.segment C L x (g c t) v I)
    (hcorner : ∀ j : Row H, Integrable (fun t => w.act j.c t (F j.x (g j.c t) j.v j.I)) μ ∧
      (∫ t, w.act j.c t (F j.x (g j.c t) j.v j.I) ∂μ) = F.read j)
    (hface : ∀ (j : Row H) t, seam (F.front j.x (g j.c t)) j.v j.I = F j.x (g j.c t) j.v j.I) :
    HaarPathTest C μ g w.act F L F.read (F.diff C).read (haarAdvance C g w F L).read where
  read _ := rfl
  smooth x c := (hF.gcd x c).of_le (by simp)
  supported := hS
  top := hL
  face := hface
  corner := hcorner
  diff _ := rfl
  integral j B hB _ := haarAdvance_integral hF hC hL hFmeas j B hB
  derivative j B hl hb i hi := by
    let f (s : ℝ) (t : κ) := w.act j.c t (F.segment C B j.x (g j.c t) (update j.v i s) (j.I.erase i))
    have hf (s : ℝ) : StronglyMeasurable (f s) := by
      have h := w.stronglyMeasurable_apply (hFmeas j.x j.c (update j.v i s) (j.I.erase i)) j.c
      simpa only [f,hL.segment_eq hF C _ _ _ _ hl] using h
    refine (stronglyMeasurable_cutDerivative f _ (j.v i) hf (fun t => ?_)).aestronglyMeasurable
    have ht : GCD 1 (F.transport C j.x (g j.c t)) :=
      C.along_cd (j.x.tame_extend (g j.c t)) (((hF.gcd _ _).of_le (by simp)).pull _)
    exact (w.act j.c t).hasFDerivAt.comp_hasDerivAt (j.v i) (segInt_deriv ht j.v hb.le (j.I.erase i) (j.old i hi))
  dominated j B _ _ i _ := by
    obtain ⟨K,hK⟩ := ((hF.fixed_segment hC j.x B (j.I.erase i)).pd i).local_bound j.v i
    refine ⟨fun t => w.bound j.c t*K,(w.integrable j.c).mul_const K,?_⟩
    filter_upwards [hK] with s hs t
    exact ((w.act j.c t).le_opNorm _).trans (mul_le_mul (w.op_norm_le j.c t) (hs (g j.c t))
      (norm_nonneg _) ((norm_nonneg _).trans (w.op_norm_le j.c t)))

end Bost.LocallyCompact
