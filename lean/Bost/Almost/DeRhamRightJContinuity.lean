module

public import Bost.Almost.DeRhamWeightedSection
public import Bost.Almost.DeRhamContraction

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaRaw_addParameter (a b : ℝ) (f : V → Lam V) : thetaRaw a (thetaRaw b f) = thetaRaw (a+b) f := by
  funext x
  simp only [thetaRaw,smul_smul,← Complex.ofReal_mul,← Real.exp_add]
  congr 3
  ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem thetaRaw_sub (a : ℝ) (f g : V → Lam V) :
    thetaRaw a (f-g) = thetaRaw a f-thetaRaw a g := by
  funext x
  exact smul_sub _ _ _

theorem thetaRaw_memLp_shift {s a : ℝ} {p : ℝ≥0∞} {f : V → Lam V}
    (hf : MemLp (fun x => wt s x • f x) p C.vol) :
    MemLp (fun x => wt (s-a) x • thetaRaw a f x) p C.vol :=
  (C.thetaRaw_memLp_norm (α := a) hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

theorem JAraw_memLp_region {t a : ℝ} {p : ℝ≥0∞} (hz : C.region (t+a) p) (c : ℂ)
    {f : V → Lam V} (hf : MemLp (fun x => wt t x • f x) p C.vol) :
    MemLp (fun x => wt t x • (C.JAraw a (c,f)).2 x) p C.vol := by
  have h := C.thetaRaw_memLp_shift (a := -a) hf
  rw [sub_neg_eq_add] at h
  have hJ := C.p336_memLp_Jraw hz c h
  have h' := C.thetaRaw_memLp_shift (a := a) hJ
  rw [add_sub_cancel_right] at h'
  exact h'

theorem thetaRaw_memLp_test (a t : ℝ) (p : ℝ≥0∞) (ω : TForm V) (hω : ω.IsTest) :
    MemLp (fun x => wt t x • thetaRaw a (C.frmT ω) x) p C.vol := by
  have h := C.thetaRaw_memLp_shift (a := a) (C.pt_test_memLp ω hω (t+a) p)
  rwa [add_sub_cancel_right] at h

theorem JAraw_test_memLp_open (a : ℝ) (c : ℂ) (ω : TForm V) (hω : ω.IsTest) :
    ∀ w ∈ C.thetaRawMomentRegion a, 0 < w.2 →
      MemLp (fun x => wt (w.1/w.2) x • (C.JAraw a (c,C.frmT ω)).2 x) (ENNReal.ofReal w.2) C.vol :=
  fun w hw _ => C.JAraw_memLp_region (C.thetaRawMomentRegion_region (b := w) hw) c
    (C.pt_test_memLp ω hω _ _)

theorem Jraw_sub {s : ℝ} {p : ℝ≥0∞} (hz : C.region s p) {f g : V → Lam V}
    (hf : MemLp (fun x => wt s x • f x) p C.vol) (hg : MemLp (fun x => wt s x • g x) p C.vol) :
    (C.Jraw (0,f-g)).1 = (C.Jraw (0,f)).1-(C.Jraw (0,g)).1 ∧
      (C.Jraw (0,f-g)).2 =ᵐ[C.vol] (C.Jraw (0,f)).2-(C.Jraw (0,g)).2 := by
  have h : MemLp (fun x => wt s x • (f-g) x) p C.vol := by
    convert hf.sub hg using 1
    funext x
    exact smul_sub _ _ _
  have ha := C.Jraw_add hz 0 0 h hg
  rw [zero_add,sub_add_cancel] at ha
  refine ⟨eq_sub_of_add_eq ha.1.symm,ha.2.mono fun x hx => ?_⟩
  exact eq_sub_of_add_eq hx.symm

theorem weightedRawNorm_add_le {s : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : V → Lam V}
    (hf : MemLp (fun x => wt s x • f x) p C.vol) (hg : MemLp (fun x => wt s x • g x) p C.vol) :
    (eLpNorm (fun x => wt s x • (f+g) x) p C.vol).toReal ≤
      (eLpNorm (fun x => wt s x • f x) p C.vol).toReal+(eLpNorm (fun x => wt s x • g x) p C.vol).toReal := by
  have h := eLpNorm_add_le (μ := C.vol) (f := fun x => wt s x • f x) (g := fun x => wt s x • g x) hp
  have he : (fun x => wt s x • (f+g) x) = (fun x => wt s x • f x)+(fun x => wt s x • g x) := funext fun _ => smul_add _ _ _
  rw [he]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩) h).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

omit [MeasurableSpace V] [BorelSpace V] in
theorem Jraw_test_moment_region (a : ℝ) (b : ℝ × Ioi (0 : ℝ))
    (hb : C.region (b.1+a) (ENNReal.ofReal b.2.val)) : (b.1*b.2.val,b.2.val) ∈ C.thetaRawMomentRegion a := by
  have h := hb.2.2.2
  rw [ENNReal.toReal_ofReal b.2.property.le,add_mul] at h
  exact ⟨ENNReal.one_lt_ofReal.mp hb.1,by rw [← add_mul]; exact mul_pos hb.2.2.1 b.2.property,h⟩

theorem JAraw_test_theta_diff_tendsto (a : ℝ) (c : ℂ) (b : ℝ × Ioi (0:ℝ))
    (hb : C.region (b.1+a) (ENNReal.ofReal b.2.val)) (ω : TForm V) (hω : ω.IsTest) :
    Tendsto (fun z : ℝ × (ℝ × Ioi (0:ℝ)) =>
      C.testWeightedNorm (thetaRaw z.1 (C.JAraw a (c,C.frmT ω)).2-(C.JAraw a (c,C.frmT ω)).2) z.2)
      (𝓝 (0,b)) (𝓝 0) := by
  have hM := C.JAraw_memLp_region hb c (C.pt_test_memLp ω hω _ _)
  exact C.tendsto_thetaRaw_sub_weightedNorm_open (C.aesm_of_memLp_wt hM) (C.isOpen_thetaRawMomentRegion a) b
    (C.Jraw_test_moment_region a b hb) (C.JAraw_test_memLp_open a c ω hω)

theorem thetaRaw_weightedNorm_shift {s a : ℝ} {p : ℝ≥0∞} {f : V → Lam V}
    (hf : MemLp (fun x => wt s x • f x) p C.vol) :
    (eLpNorm (fun x => wt (s-a) x • thetaRaw a f x) p C.vol).toReal ≤
      Real.exp |a| *(eLpNorm (fun x => wt s x • f x) p C.vol).toReal := by
  have h := C.thetaRaw_memLp_norm (α := a) hf
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le])

theorem JAraw_test_diff_bound {t a b M : ℝ} {p : ℝ≥0∞}
    (hz : C.region (t+a) p) (hb : C.region (t+b) p) (ω : TForm V) (hω : ω.IsTest)
    (hM : ∀ f : V → Lam V, MemLp (fun x => wt (t+a) x • f x) p C.vol →
      (eLpNorm (fun x => wt (t+a) x • (C.Jraw (0,f)).2 x) p C.vol).toReal ≤
        M*(eLpNorm (fun x => wt (t+a) x • f x) p C.vol).toReal) :
    (eLpNorm (fun x => wt t x • ((C.JAraw a (0,C.frmT ω)).2 x-(C.JAraw b (0,C.frmT ω)).2 x)) p C.vol).toReal ≤
      Real.exp |a| *M*(eLpNorm (fun x => wt (t+a) x • (thetaRaw (-a) (C.frmT ω) x-thetaRaw (-b) (C.frmT ω) x)) p C.vol).toReal+
      (eLpNorm (fun x => wt t x • (thetaRaw (a-b) (C.JAraw b (0,C.frmT ω)).2 x-(C.JAraw b (0,C.frmT ω)).2 x)) p C.vol).toReal := by
  let u := thetaRaw (-a) (C.frmT ω)
  let v := thetaRaw (-b) (C.frmT ω)
  let ja := (C.JAraw a (0,C.frmT ω)).2
  let jb := (C.JAraw b (0,C.frmT ω)).2
  have hu := C.thetaRaw_memLp_test (-a) (t+a) p ω hω
  have hv := C.thetaRaw_memLp_test (-b) (t+a) p ω hω
  have huv : MemLp (fun x => wt (t+a) x • (u-v) x) p C.vol := by
    convert hu.sub hv using 1
    funext x
    exact smul_sub _ _ _
  let R := (C.Jraw (0,u-v)).2
  let B := (C.Jraw (0,v)).2
  have hR := C.p336_memLp_Jraw hz 0 huv
  have hB := C.p336_memLp_Jraw hz 0 hv
  have he := C.Jraw_sub hz hu hv
  have h₁ := C.thetaRaw_memLp_shift (a := a) hR
  have h₂ := C.thetaRaw_memLp_shift (a := a) hB
  rw [add_sub_cancel_right] at h₁ h₂
  have hjb := C.JAraw_memLp_region hb 0 (C.pt_test_memLp ω hω t p)
  have hθ : thetaRaw (a-b) jb = thetaRaw a B := by
    change thetaRaw (a-b) (thetaRaw b B) = _
    rw [thetaRaw_addParameter,sub_add_cancel]
  let Q := thetaRaw (a-b) jb-jb
  have hQ : MemLp (fun x => wt t x • Q x) p C.vol := by
    change MemLp (fun x => wt t x • (thetaRaw (a-b) jb-jb) x) p C.vol
    rw [hθ]
    convert h₂.sub hjb using 1
    funext x
    exact smul_sub _ _ _
  have hsum : ja-jb =ᵐ[C.vol] thetaRaw a R+Q := by
    filter_upwards [C.thetaRaw_congr_ae a he.2] with x hx
    rw [thetaRaw_sub] at hx
    change ja x-jb x = thetaRaw a R x+Q x
    have hQx : Q x = thetaRaw a B x-jb x := congrFun (congrArg (·-jb) hθ) x
    rw [hQx,hx]
    change _ = ja x-thetaRaw a B x+(thetaRaw a B x-jb x)
    abel
  have hN := C.thetaRaw_weightedNorm_shift (a := a) hR
  rw [add_sub_cancel_right] at hN
  have hR' := hM (u-v) huv
  calc
    _ = (eLpNorm (fun x => wt t x • (thetaRaw a R+Q) x) p C.vol).toReal :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae (hsum.mono fun x hx => congrArg (wt t x • ·) hx))
    _ ≤ (eLpNorm (fun x => wt t x • thetaRaw a R x) p C.vol).toReal+
        (eLpNorm (fun x => wt t x • Q x) p C.vol).toReal := C.weightedRawNorm_add_le hz.1.le h₁ hQ
    _ ≤ _ := add_le_add ((hN.trans (mul_le_mul_of_nonneg_left hR' (Real.exp_pos _).le)).trans_eq (mul_assoc _ _ _).symm) le_rfl

section ContinuousFamily

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
  (ρ : Z → ℝ × Ioi (0:ℝ)) (α : Z → ℝ) (hρ : Continuous ρ) (hα : Continuous α)
  (hreg : ∀ z, C.region ((ρ z).1+α z) (ENNReal.ofReal (ρ z).2.val))

include hρ hα hreg in
theorem JAraw_test_diff_tendsto (ω : TForm V) (hω : ω.IsTest) (z₀ : Z) :
    Tendsto (fun z => C.testWeightedNorm ((C.JAraw (α z) (0,C.frmT ω)).2-
      (C.JAraw (α z₀) (0,C.frmT ω)).2) (ρ z)) (𝓝 z₀) (𝓝 0) := by
  let b := α z₀
  let ρ' (z : Z) : ℝ × Ioi (0:ℝ) := ((ρ z).1+α z,(ρ z).2)
  have hρ' : Continuous ρ' := ((continuous_fst.comp hρ).add hα).prodMk (continuous_snd.comp hρ)
  let ν (z : Z) : ℝ × ℝ≥0∞ := ((ρ' z).1,ENNReal.ofReal (ρ' z).2.val)
  have hν : Continuous ν := (continuous_fst.comp hρ').prodMk
    (ENNReal.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_snd.comp hρ')))
  obtain ⟨M,hM⟩ := C.Jraw_bound (Set.range ν) (isCompact_range hν)
    (by rintro _ ⟨z,rfl⟩; exact hreg z)
  have hN (z : Z) (f : V → Lam V) (hf : MemLp (fun x => wt (ρ' z).1 x • f x) (ν z).2 C.vol) :=
    (hM (ν z) ⟨z,rfl⟩ 0 f hf).2.2
  let v := thetaRaw (-b) (C.frmT ω)
  have hv : AEStronglyMeasurable v C.vol := C.th_aesm_thetaRaw _ (C.pt_isTest_continuous ω hω).aestronglyMeasurable
  have hvt := C.tendsto_thetaRaw_sub_weightedNorm_open hv (U := univ) isOpen_univ (ρ' z₀) (mem_univ _)
    (fun w _ _ => C.thetaRaw_memLp_test (-b) (w.1/w.2) (ENNReal.ofReal w.2) ω hω)
  have hcon : Continuous (fun z => (b-α z,ρ' z)) := (continuous_const.sub hα).prodMk hρ'
  have hstart : (b-α z₀,ρ' z₀) = (0,ρ' z₀) := Prod.ext (sub_self _) rfl
  have hlim : Tendsto (fun z => C.testWeightedNorm (thetaRaw (-α z) (C.frmT ω)-v) (ρ' z)) (𝓝 z₀) (𝓝 0) := by
    have ht := hvt.comp (hstart ▸ hcon.tendsto z₀)
    refine ht.congr' (Eventually.of_forall fun z => ?_)
    change C.testWeightedNorm (thetaRaw (b-α z) v-v) (ρ' z) = _
    rw [thetaRaw_addParameter,show b-α z+ -b = -α z by ring]
  have hout := C.JAraw_test_theta_diff_tendsto b 0 (ρ z₀) (hreg z₀) ω hω
  have hδ : Continuous (fun z => (α z-b,ρ z)) := (hα.sub continuous_const).prodMk hρ
  have hstart' : (α z₀-b,ρ z₀) = (0,ρ z₀) := Prod.ext (sub_self _) rfl
  have hout' := hout.comp (hstart' ▸ hδ.tendsto z₀)
  have hreg' : ∀ᶠ z in 𝓝 z₀, C.region ((ρ z).1+b) (ENNReal.ofReal (ρ z).2.val) := by
    let ψ (z : Z) : ℝ × ℝ := ((ρ z).1*(ρ z).2.val,(ρ z).2.val)
    have hψ : Continuous ψ := ((continuous_fst.comp hρ).mul (continuous_subtype_val.comp (continuous_snd.comp hρ))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp hρ))
    have hev : ∀ᶠ z in 𝓝 z₀, ψ z ∈ C.thetaRawMomentRegion b :=
      hψ.tendsto z₀ ((C.isOpen_thetaRawMomentRegion b).mem_nhds (C.Jraw_test_moment_region b (ρ z₀) (hreg z₀)))
    filter_upwards [hev] with z hz
    have hh := C.thetaRawMomentRegion_region hz
    rw [show (ψ z).1/(ψ z).2 = (ρ z).1 from mul_div_cancel_right₀ _ (ρ z).2.property.ne'] at hh
    exact hh
  have hcoef : Tendsto (fun z => Real.exp |α z| * M) (𝓝 z₀) (𝓝 (Real.exp |α z₀| * M)) :=
    ((Real.continuous_exp.comp hα.abs).mul continuous_const).tendsto z₀
  have htotal := (hcoef.mul hlim).add hout'
  rw [mul_zero,add_zero] at htotal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_
  filter_upwards [hreg'] with z hz
  exact C.JAraw_test_diff_bound (hreg z) hz ω hω (hN z)

end ContinuousFamily

end Bost.Lafforgue.Chart
