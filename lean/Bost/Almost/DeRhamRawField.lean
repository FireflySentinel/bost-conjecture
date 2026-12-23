module

public import Bost.Almost.DeRhamRightJContinuity
public import Bost.Lafforgue.Poincare.EquivariantMultiplier

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

def OpenWeightedMem (f : V → Lam V) (b : ℝ × Ioi (0:ℝ)) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (b.1*b.2.val,b.2.val) ∈ U ∧
    ∀ w ∈ U, 0 < w.2 → MemLp (fun x => wt (w.1/w.2) x • f x) (ENNReal.ofReal w.2) C.vol

namespace OpenWeightedMem

variable {C} {f g : V → Lam V} {b : ℝ × Ioi (0:ℝ)}

theorem mem_at (hf : C.OpenWeightedMem f b) :
    MemLp (fun x => wt b.1 x • f x) (ENNReal.ofReal b.2.val) C.vol := by
  obtain ⟨U,hU,hb,h⟩ := hf
  have he := h _ hb b.2.property
  rwa [mul_div_cancel_right₀ _ b.2.property.ne'] at he

theorem continuousAt_norm (hf : C.OpenWeightedMem f b) :
    ContinuousAt (C.testWeightedNorm f) b := by
  have hm := hf.mem_at
  obtain ⟨U,hU,hb,h⟩ := hf
  exact C.continuousAt_testWeightedNorm_open (C.aesm_of_memLp_wt hm) hU b hb h

theorem eventually_mem (hf : C.OpenWeightedMem f b) :
    ∀ᶠ d in 𝓝 b, MemLp (fun x => wt d.1 x • f x) (ENNReal.ofReal d.2.val) C.vol := by
  obtain ⟨U,hU,hb,h⟩ := hf
  let ψ (d : ℝ × Ioi (0:ℝ)) : ℝ × ℝ := (d.1*d.2.val,d.2.val)
  have hψ : Continuous ψ := (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).prodMk
    (continuous_subtype_val.comp continuous_snd)
  filter_upwards [hψ.tendsto b (hU.mem_nhds hb)] with d hd
  have hh := h (ψ d) hd d.2.property
  change MemLp (fun x => wt (d.1*d.2.val/d.2.val) x • f x) (ENNReal.ofReal d.2.val) C.vol at hh
  rwa [mul_div_cancel_right₀ _ d.2.property.ne'] at hh

theorem add (hf : C.OpenWeightedMem f b) (hg : C.OpenWeightedMem g b) : C.OpenWeightedMem (f+g) b := by
  obtain ⟨U,hU,hUb,hUf⟩ := hf
  obtain ⟨W,hW,hWb,hWg⟩ := hg
  refine ⟨U∩W,hU.inter hW,⟨hUb,hWb⟩,fun w hw hp => ?_⟩
  have he : (fun x => wt (w.1/w.2) x • (f+g) x) = (fun x => wt (w.1/w.2) x • f x)+(fun x => wt (w.1/w.2) x • g x) := funext fun x => smul_add _ _ _
  rw [he]
  exact (hUf w hw.1 hp).add (hWg w hw.2 hp)

theorem neg (hf : C.OpenWeightedMem f b) : C.OpenWeightedMem (-f) b := by
  obtain ⟨U,hU,hUb,hUf⟩ := hf
  refine ⟨U,hU,hUb,fun w hw hp => ?_⟩
  convert (hUf w hw hp).neg using 1
  funext x
  exact smul_neg _ _

theorem sub (hf : C.OpenWeightedMem f b) (hg : C.OpenWeightedMem g b) : C.OpenWeightedMem (f-g) b := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul (hf : C.OpenWeightedMem f b) (c : ℂ) : C.OpenWeightedMem (c • f) b := by
  obtain ⟨U,hU,hUb,hUf⟩ := hf
  refine ⟨U,hU,hUb,fun w hw hp => ?_⟩
  have he : (fun x => wt (w.1/w.2) x • (c • f) x) = c • (fun x => wt (w.1/w.2) x • f x) := funext fun x => smul_comm (wt (w.1/w.2) x) c (f x)
  rw [he]
  exact (hUf w hw hp).const_smul c

end OpenWeightedMem

variable {Z : Type*} [TopologicalSpace Z] (ρ : Z → ℝ × Ioi (0:ℝ))

structure WeightedRawSection where
  raw : Z → V → Lam V
  frozen : ∀ z, C.OpenWeightedMem (raw z) (ρ z)
  diff : ∀ z₀, Tendsto (fun z => C.testWeightedNorm (raw z-raw z₀) (ρ z)) (𝓝 z₀) (𝓝 0)

namespace WeightedRawSection

variable {C ρ}

theorem mem (F : C.WeightedRawSection ρ) (z : Z) :
    MemLp (fun x => wt (ρ z).1 x • F.raw z x) (ENNReal.ofReal (ρ z).2.val) C.vol :=
  (F.frozen z).mem_at

theorem eventually_frozen (F : C.WeightedRawSection ρ) (hρ : Continuous ρ) (z₀ : Z) :
    ∀ᶠ z in 𝓝 z₀, MemLp (fun x => wt (ρ z).1 x • F.raw z₀ x) (ENNReal.ofReal (ρ z).2.val) C.vol :=
  hρ.tendsto z₀ (F.frozen z₀).eventually_mem

def const (f : V → Lam V) (hf : ∀ z, C.OpenWeightedMem f (ρ z)) : C.WeightedRawSection ρ where
  raw _ := f
  frozen := hf
  diff z := by
    have h : (fun w : Z => C.testWeightedNorm (f-f) (ρ w)) = fun _ => (0:ℝ) := by
      funext w
      simp only [sub_self,testWeightedNorm,Pi.zero_apply,smul_zero]
      change (eLpNorm (0 : V → Lam V) _ C.vol).toReal = 0
      have h0 : eLpNorm (0 : V → Lam V) (ENNReal.ofReal (ρ w).2.val) C.vol = 0 := eLpNorm_zero
      exact congrArg ENNReal.toReal h0
    rw [h]
    exact tendsto_const_nhds

theorem weightedMem_sub {f g : V → Lam V} {b : ℝ × Ioi (0:ℝ)}
  (hf : MemLp (fun x => wt b.1 x • f x) (ENNReal.ofReal b.2.val) C.vol)
  (hg : MemLp (fun x => wt b.1 x • g x) (ENNReal.ofReal b.2.val) C.vol) :
    MemLp (fun x => wt b.1 x • (f-g) x) (ENNReal.ofReal b.2.val) C.vol := by
  convert hf.sub hg using 1
  funext x
  exact smul_sub _ _ _

def add (F G : C.WeightedRawSection ρ) (hρ : Continuous ρ) (hp : ∀ z, 1 ≤ (ρ z).2.val) :
    C.WeightedRawSection ρ where
  raw z := F.raw z+G.raw z
  frozen z := (F.frozen z).add (G.frozen z)
  diff z₀ := by
    have h := (F.diff z₀).add (G.diff z₀)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [F.eventually_frozen hρ z₀,G.eventually_frozen hρ z₀] with z hf hg
    rw [show F.raw z+G.raw z-(F.raw z₀+G.raw z₀) = (F.raw z-F.raw z₀)+(G.raw z-G.raw z₀) by abel]
    exact C.weightedRawNorm_add_le (ENNReal.one_le_ofReal.mpr (hp z)) (weightedMem_sub (F.mem z) hf) (weightedMem_sub (G.mem z) hg)

def neg (F : C.WeightedRawSection ρ) : C.WeightedRawSection ρ where
  raw z := -F.raw z
  frozen z := (F.frozen z).neg
  diff z₀ := (F.diff z₀).congr' (Eventually.of_forall fun z => by
    change C.testWeightedNorm (F.raw z-F.raw z₀) (ρ z) = C.testWeightedNorm (-F.raw z- -F.raw z₀) (ρ z)
    unfold testWeightedNorm
    rw [show -F.raw z- -F.raw z₀ = -(F.raw z-F.raw z₀) by abel]
    congr 1
    have he : (fun x => wt (ρ z).1 x • (-(F.raw z-F.raw z₀)) x) = -(fun x => wt (ρ z).1 x • (F.raw z-F.raw z₀) x) := funext fun x => smul_neg _ _
    rw [he,eLpNorm_neg])

def sub (F G : C.WeightedRawSection ρ) (hρ : Continuous ρ) (hp : ∀ z, 1 ≤ (ρ z).2.val) : C.WeightedRawSection ρ :=
  F.add G.neg hρ hp

theorem norm_tendsto (F : C.WeightedRawSection ρ) (hρ : Continuous ρ) (hp : ∀ z, 1 ≤ (ρ z).2.val) (z₀ : Z) :
    Tendsto (fun z => C.testWeightedNorm (F.raw z) (ρ z)) (𝓝 z₀) (𝓝 (C.testWeightedNorm (F.raw z₀) (ρ z₀))) := by
  have hF := (F.frozen z₀).continuousAt_norm
  have hf := hF.tendsto.comp (hρ.tendsto z₀)
  have hd := F.diff z₀
  have hhi := hf.add hd
  have hlo := hf.sub hd
  rw [add_zero] at hhi
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [F.eventually_frozen hρ z₀] with z hz
    apply sub_le_iff_le_add.mpr
    have he : F.raw z₀ = F.raw z+ -(F.raw z-F.raw z₀) := by abel
    have hn : C.testWeightedNorm (-(F.raw z-F.raw z₀)) (ρ z) = C.testWeightedNorm (F.raw z-F.raw z₀) (ρ z) := by
      unfold testWeightedNorm
      congr 1
      have h : (fun x => wt (ρ z).1 x • (-(F.raw z-F.raw z₀)) x) = -(fun x => wt (ρ z).1 x • (F.raw z-F.raw z₀) x) := funext fun x => smul_neg _ _
      rw [h,eLpNorm_neg]
    calc
      _ = C.testWeightedNorm (F.raw z+ -(F.raw z-F.raw z₀)) (ρ z) := congrArg (fun f => C.testWeightedNorm f (ρ z)) he
      _ ≤ _ := (C.weightedRawNorm_add_le (ENNReal.one_le_ofReal.mpr (hp z)) (F.mem z)
        (by convert (weightedMem_sub (F.mem z) hz).neg using 1; funext x; exact smul_neg _ _)).trans_eq (congrArg (_+·) hn)
  · filter_upwards [F.eventually_frozen hρ z₀] with z hz
    have he : F.raw z = F.raw z₀+(F.raw z-F.raw z₀) := by abel
    calc
      _ = C.testWeightedNorm (F.raw z₀+(F.raw z-F.raw z₀)) (ρ z) := congrArg (fun f => C.testWeightedNorm f (ρ z)) he
      _ ≤ _ := C.weightedRawNorm_add_le (ENNReal.one_le_ofReal.mpr (hp z)) hz (weightedMem_sub (F.mem z) hz)

theorem weightedNorm_smul (c : ℂ) (f : V → Lam V) (b : ℝ × Ioi (0:ℝ)) :
    C.testWeightedNorm (c • f) b = ‖c‖*C.testWeightedNorm f b := by
  unfold testWeightedNorm
  have he : (fun x => wt b.1 x • (c • f) x) = c • (fun x => wt b.1 x • f x) :=
    funext fun x => smul_comm (wt b.1 x) c (f x)
  rw [he]
  exact (congrArg ENNReal.toReal (eLpNorm_const_smul c (fun x : V => wt b.1 x • f x) (ENNReal.ofReal b.2.val) C.vol)).trans
    (by rw [ENNReal.toReal_mul,toReal_enorm])

def smul (F : C.WeightedRawSection ρ) (c : Z → ℂ) (hc : Continuous c) (hρ : Continuous ρ)
    (hp : ∀ z, 1 ≤ (ρ z).2.val) : C.WeightedRawSection ρ where
  raw z := c z • F.raw z
  frozen z := (F.frozen z).smul (c z)
  diff z₀ := by
    have h₁ := (hc.norm.tendsto z₀).mul (F.diff z₀)
    have h₂ := (((hc.sub (continuous_const : Continuous fun _ : Z => c z₀)).norm.tendsto z₀).mul ((F.frozen z₀).continuousAt_norm.tendsto.comp (hρ.tendsto z₀)))
    change Tendsto (fun z => ‖c z-c z₀‖*C.testWeightedNorm (F.raw z₀) (ρ z)) (𝓝 z₀)
      (𝓝 (‖c z₀-c z₀‖*C.testWeightedNorm (F.raw z₀) (ρ z₀))) at h₂
    rw [mul_zero] at h₁
    rw [sub_self,norm_zero,zero_mul] at h₂
    have h := h₁.add h₂
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [F.eventually_frozen hρ z₀] with z hf
    let d := F.raw z-F.raw z₀
    let u := c z • d
    let v := (c z-c z₀) • F.raw z₀
    have he : c z • F.raw z-c z₀ • F.raw z₀ = u+v := by dsimp [u,v,d]; rw [smul_sub,sub_smul]; abel
    have hu : MemLp (fun x => wt (ρ z).1 x • u x) (ENNReal.ofReal (ρ z).2.val) C.vol := by
      have hd := weightedMem_sub (F.mem z) hf
      have h : (fun x => wt (ρ z).1 x • u x) = c z • (fun x => wt (ρ z).1 x • d x) :=
        funext fun x => smul_comm (wt (ρ z).1 x) (c z) (d x)
      rw [h]
      exact hd.const_smul _
    have hv : MemLp (fun x => wt (ρ z).1 x • v x) (ENNReal.ofReal (ρ z).2.val) C.vol := by
      have h : (fun x => wt (ρ z).1 x • v x) = (c z-c z₀) • (fun x => wt (ρ z).1 x • F.raw z₀ x) :=
        funext fun x => smul_comm (wt (ρ z).1 x) (c z-c z₀) (F.raw z₀ x)
      rw [h]
      exact hf.const_smul _
    change C.testWeightedNorm (c z • F.raw z-c z₀ • F.raw z₀) (ρ z) ≤ _
    rw [he]
    exact (C.weightedRawNorm_add_le (ENNReal.one_le_ofReal.mpr (hp z)) hu hv).trans_eq
      (congrArg₂ (·+·) (weightedNorm_smul (c z) d (ρ z)) (weightedNorm_smul (c z-c z₀) (F.raw z₀) (ρ z)))

theorem pointFieldRaw_weightedNorm_le (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) {b : ℝ × Ioi (0:ℝ)} {f : V → Lam V}
    (hf : MemLp (fun x => wt b.1 x • f x) (ENNReal.ofReal b.2.val) C.vol) :
    C.testWeightedNorm (pointFieldRaw P f) b ≤ B*C.testWeightedNorm f b := by
  have hm := C.pointField_memLp hP hB hPb hf
  have hb : ∀ᵐ x ∂C.vol, ‖wt b.1 x • pointFieldRaw P f x‖ ≤ B*‖wt b.1 x • f x‖ :=
    Eventually.of_forall fun x => by
      change ‖wt b.1 x • P x (f x)‖ ≤ _
      rw [norm_smul,norm_smul]
      calc _ ≤ ‖wt b.1 x‖*(B*‖f x‖) := mul_le_mul_of_nonneg_left (((P x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPb x) (norm_nonneg _))) (norm_nonneg _)
           _ = _ := by ring
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.aestronglyMeasurable hb (ENNReal.ofReal b.2.val)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB]; rfl)

def pointMap (F : C.WeightedRawSection ρ) (P : V → Lam V →L[ℂ] Lam V) (hP : Continuous P)
    {B : ℝ} (hB : 0 ≤ B) (hPb : ∀ x, ‖P x‖ ≤ B) (hρ : Continuous ρ) : C.WeightedRawSection ρ where
  raw z := pointFieldRaw P (F.raw z)
  frozen z := by
    obtain ⟨U,hU,hb,hmem⟩ := F.frozen z
    exact ⟨U,hU,hb,fun w hw hp => C.pointField_memLp hP hB hPb (hmem w hw hp)⟩
  diff z₀ := by
    have h := (F.diff z₀).const_mul B
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [F.eventually_frozen hρ z₀] with z hf
    have he : pointFieldRaw P (F.raw z)-pointFieldRaw P (F.raw z₀) = pointFieldRaw P (F.raw z-F.raw z₀) :=
      funext fun x => ((P x).map_sub (F.raw z x) (F.raw z₀ x)).symm
    change C.testWeightedNorm (pointFieldRaw P (F.raw z)-pointFieldRaw P (F.raw z₀)) (ρ z) ≤ _
    rw [he]
    exact pointFieldRaw_weightedNorm_le P hP hB hPb (weightedMem_sub (F.mem z) hf)

end WeightedRawSection

end Bost.Lafforgue.Chart
