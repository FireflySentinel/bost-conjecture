module

public import Bost.Almost.DeRhamTransposeCompatibility
public import Bost.Almost.DeRhamWeightedSection
public import Bost.Almost.DeRhamRightJContinuity

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

def leftJMomentRegion (α : ℝ) : Set (ℝ × ℝ) :=
  {w | 1 < w.2 ∧ 0 < α*w.2-w.1 ∧
    ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv*(w.2-1) < α*w.2-w.1}

omit [MeasurableSpace V] [BorelSpace V] in
theorem isOpen_leftJMomentRegion (α : ℝ) : IsOpen (C.leftJMomentRegion α) := by
  have h : Continuous fun w : ℝ × ℝ => α*w.2-w.1 := (continuous_const.mul continuous_snd).sub continuous_fst
  have h' : Continuous fun w : ℝ × ℝ => ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv*(w.2-1) :=
    continuous_const.mul (continuous_snd.sub continuous_const)
  exact (isOpen_lt continuous_const continuous_snd).inter ((isOpen_lt continuous_const h).inter (isOpen_lt h' h))

omit [MeasurableSpace V] [BorelSpace V] in
theorem leftJMomentRegion_region {α : ℝ} {w : ℝ × ℝ} (hw : w ∈ C.leftJMomentRegion α) :
    C.region (α-w.1/w.2) (ENNReal.ofReal (Real.conjExponent w.2)) := by
  have hp : 0 < w.2 := zero_lt_one.trans hw.1
  have hp' : 1 < Real.conjExponent w.2 := by
    unfold Real.conjExponent
    apply (lt_div_iff₀ (sub_pos.mpr hw.1)).mpr
    linarith
  refine ⟨ENNReal.one_lt_ofReal.mpr hp',ENNReal.ofReal_ne_top,?_,?_⟩
  · apply (mul_pos_iff_of_pos_right hp).mp
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    exact hw.2.1
  · rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp').le,Real.conjExponent]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (sub_pos.mpr hw.1)).mpr
    have h : (α-w.1/w.2)*w.2 = α*w.2-w.1 := by rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    rw [h]
    exact hw.2.2

variable {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

theorem JAtAmb_test_memLp_open (ht : C.regionA t α p) (hq : q ≠ ∞)
    (y : ℂ × (V → Lam V)) (hy : C.IsTestF y.2) :
    ∀ w ∈ C.leftJMomentRegion α, 0 < w.2 →
      MemLp (fun x => wt (w.1/w.2) x • (C.JAtAmb t α p q (C.ambOf' y)).2 x) (ENNReal.ofReal w.2) C.vol := by
  intro w hw hpw
  let r := ENNReal.ofReal (Real.conjExponent w.2)
  let v := ENNReal.ofReal w.2
  let s := α-w.1/w.2
  have hr : C.region s r := C.leftJMomentRegion_region hw
  have hr' : C.regionA s 0 r := ⟨hr.2.2.1.le,le_rfl,by simpa only [add_zero] using hr⟩
  have ht' : C.regionA (t+α) 0 p := ⟨add_nonneg ht.1 ht.2.1,le_rfl,by simpa only [add_zero] using ht.2.2⟩
  let : Fact (1 ≤ r) := ⟨hr.1.le⟩
  let : Fact (1 ≤ v) := ⟨ENNReal.one_le_ofReal.mpr hw.1.le⟩
  let : r.HolderConjugate v := by
    apply ENNReal.HolderConjugate.of_toReal
    have h := (Real.HolderConjugate.conjExponent hw.1).symm
    change (ENNReal.ofReal (Real.conjExponent w.2)).toReal.HolderConjugate (ENNReal.ofReal w.2).toReal
    rw [ENNReal.toReal_ofReal h.pos.le,ENNReal.toReal_ofReal hpw.le]
    exact h
  let Y := C.ambOf' y
  let Z : ℂ × C.Amb := (Y.1,C.thetaAmb α Y.2)
  have hy₀ : Y.2 ∈ C.wLp (-t) q := (C.hatTest (-t) q y hy).2.property
  have hy₁ : Z.2 ∈ C.wLp (-(t+α)) q := by
    have hz := C.thetaAmb_mem α hy₀
    rwa [show -t-α = -(t+α) by ring] at hz
  have hy₂ : Z.2 ∈ C.wLp (-s) v := by
    have hz := C.thetaAmb_mem α (C.hatTest (w.1/w.2) v y hy).2.property
    rwa [show w.1/w.2-α = -s by dsimp [s]; ring] at hz
  have he := C.JAtAmb_independent_of_mem ht' hr' hq ENNReal.ofReal_ne_top Z hy₁ hy₂
  let z : ℂ × C.wLp (-s) v := (Z.1,⟨Z.2,hy₂⟩)
  have hm : (C.JAtAmb s 0 r v Z).2 ∈ C.wLp (-s) v := by
    rw [show C.JAtAmb s 0 r v Z = C.hatEmbed (-s) v (C.JAtop s 0 r v z) from C.JAtAmb_apply z]
    exact (C.JAtop s 0 r v z).2.property
  have hm' := C.thetaAmb_mem (-α) hm
  rw [show -s-(-α) = w.1/w.2 by dsimp [s]; ring] at hm'
  have hθ := congrArg Prod.snd (C.JAtAmb_thetaTransport ht Y hy₀)
  change (C.JAtAmb t α p q Y).2 = C.thetaAmb (-α) (C.JAtAmb (t+α) 0 p q Z).2 at hθ
  rw [he] at hθ
  change (C.JAtAmb t α p q Y).2 ∈ C.wLp (w.1/w.2) v
  rw [hθ]
  exact hm'

omit [MeasurableSpace V] [BorelSpace V] [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
theorem leftJMomentRegion_at (ht : C.regionA t α p) (hq₁ : 1 < q) (hq : q ≠ ∞) :
    ((-t)*q.toReal,q.toReal) ∈ C.leftJMomentRegion α := by
  have hQ : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq).mpr hq₁
  have hR : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal_of_ne_top ht.2.2.2.1 hq
  have he := hR.symm.sub_one_mul_conj
  have hh := ht.2.2.2.2.2
  change 1 < q.toReal ∧ 0 < α*q.toReal-(-t)*q.toReal ∧
    ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv*(q.toReal-1) < α*q.toReal-(-t)*q.toReal
  refine ⟨hQ,?_,?_⟩
  · rw [← sub_mul,sub_neg_eq_add,add_comm]
    exact mul_pos ht.2.2.2.2.1 (zero_lt_one.trans hQ)
  · calc
      _ < ((t+α)*p.toReal)*(q.toReal-1) := mul_lt_mul_of_pos_right hh (sub_pos.mpr hQ)
      _ = (t+α)*q.toReal := by rw [mul_assoc,mul_comm p.toReal,he]
      _ = _ := by ring

theorem tendsto_leftJRawThetaDiff (ht : C.regionA t α p) (hq₁ : 1 < q) (hq : q ≠ ∞)
    (y : ℂ × (V → Lam V)) (hy : C.IsTestF y.2) :
    Tendsto (fun z : ℝ × (ℝ × Ioi (0:ℝ)) =>
      C.testWeightedNorm (thetaRaw z.1 ((C.JAtAmb t α p q (C.ambOf' y)).2 : V → Lam V)-
        ((C.JAtAmb t α p q (C.ambOf' y)).2 : V → Lam V)) z.2)
      (𝓝 (0,(-t,⟨q.toReal,zero_lt_one.trans (by
        rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq).mpr hq₁)⟩))) (𝓝 0) := by
  apply C.tendsto_thetaRaw_sub_weightedNorm_open (C.JAtAmb t α p q (C.ambOf' y)).2.aestronglyMeasurable
    (C.isOpen_leftJMomentRegion α)
  · exact C.leftJMomentRegion_at ht hq₁ hq
  · exact C.JAtAmb_test_memLp_open ht hq y hy

def hatWeightedValue (s : ℝ) (p : ℝ≥0∞) (x : ℂ × C.Amb) : ℝ :=
  max ‖x.1‖ (eLpNorm (fun z => wt s z • x.2 z) p C.vol).toReal

theorem hatWeightedValue_embed (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ℂ × C.wLp s p) :
    C.hatWeightedValue s p (C.hatEmbed s p x) = ‖x‖ := by
  rw [Prod.norm_def, C.norm_wLp]
  rfl

theorem hatWeightedValue_add_le (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : ℂ × C.Amb)
    (hx : x.2 ∈ C.wLp s p) (hy : y.2 ∈ C.wLp s p) :
    C.hatWeightedValue s p (x+y) ≤ C.hatWeightedValue s p x+C.hatWeightedValue s p y := by
  let X : ℂ × C.wLp s p := (x.1,⟨x.2,hx⟩)
  let Y : ℂ × C.wLp s p := (y.1,⟨y.2,hy⟩)
  change C.hatWeightedValue s p (C.hatEmbed s p (X+Y)) ≤
    C.hatWeightedValue s p (C.hatEmbed s p X)+C.hatWeightedValue s p (C.hatEmbed s p Y)
  simp only [C.hatWeightedValue_embed]
  exact norm_add_le _ _

def hatThetaAmb (a : ℝ) (x : ℂ × C.Amb) : ℂ × C.Amb := (x.1,C.thetaAmb a x.2)

theorem hatThetaAmb_add (a : ℝ) (x y : ℂ × C.Amb) : C.hatThetaAmb a (x+y) = C.hatThetaAmb a x+C.hatThetaAmb a y :=
  Prod.ext rfl (C.th_thetaAmb_add a x.2 y.2)

theorem hatThetaAmb_sub (a : ℝ) (x y : ℂ × C.Amb) : C.hatThetaAmb a (x-y) = C.hatThetaAmb a x-C.hatThetaAmb a y := by
  have h := C.hatThetaAmb_add a (x-y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem thetaAmb_addParameter (a b : ℝ) (f : C.Amb) :
    C.thetaAmb a (C.thetaAmb b f) = C.thetaAmb (a+b) f := by
  apply AEEqFun.ext
  filter_upwards [C.th_coe_thetaAmb a (C.thetaAmb b f),C.th_coe_thetaAmb b f,C.th_coe_thetaAmb (a+b) f] with z h₁ h₂ h₃
  rw [h₁,h₃]
  simp only [thetaRaw,h₂,smul_smul,← Complex.ofReal_mul,← Real.exp_add]
  congr 3
  ring

theorem hatThetaAmb_comp (a b : ℝ) (x : ℂ × C.Amb) : C.hatThetaAmb a (C.hatThetaAmb b x) = C.hatThetaAmb (a+b) x :=
  Prod.ext rfl (C.thetaAmb_addParameter a b x.2)

theorem hatWeightedValue_theta_le (s a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ℂ × C.Amb)
    (hx : x.2 ∈ C.wLp s p) :
    C.hatWeightedValue (s-a) p (C.hatThetaAmb a x) ≤ Real.exp |a| * C.hatWeightedValue s p x := by
  let X : ℂ × C.wLp s p := (x.1,⟨x.2,hx⟩)
  let Y := C.hatThetaTransport a (rfl : s-a=s-a) p X
  change C.hatWeightedValue (s-a) p (C.hatEmbed (s-a) p Y) ≤ Real.exp |a| * C.hatWeightedValue s p (C.hatEmbed s p X)
  rw [C.hatWeightedValue_embed,C.hatWeightedValue_embed]
  exact th_norm_pair_le (Real.one_le_exp (abs_nonneg a)) x.1 X.2 Y.2 (C.th_norm_theta_le a rfl X.2 Y.2 rfl)

theorem JAtAmb_test_diff_bound {b M : ℝ}
    (ha : C.regionA t α p) (hb : C.regionA t b p) (hq : q ≠ ∞)
    (y : ℂ × (V → Lam V)) (hy : C.IsTestF y.2)
    (hM : ∀ z : ℂ × C.wLp (-(t+α)) q, ‖C.JAtop (t+α) 0 p q z‖ ≤ M*‖z‖) :
    C.hatWeightedValue (-t) q (C.JAtAmb t α p q (C.ambOf' y)-C.JAtAmb t b p q (C.ambOf' y)) ≤
      Real.exp |α| * M * C.hatWeightedValue (-(t+α)) q (C.hatThetaAmb α (C.ambOf' y)-C.hatThetaAmb b (C.ambOf' y))+
        C.hatWeightedValue (-t) q (C.hatThetaAmb (b-α) (C.JAtAmb t b p q (C.ambOf' y))-
          C.JAtAmb t b p q (C.ambOf' y)) := by
  let Y := C.ambOf' y
  let Ya := C.hatThetaAmb α Y
  let Yb := C.hatThetaAmb b Y
  let s := t+α
  have hra : C.regionA s 0 p := ⟨add_nonneg ha.1 ha.2.1,le_rfl,by simpa only [add_zero] using ha.2.2⟩
  have hrb : C.regionA (t+b) 0 p := ⟨add_nonneg hb.1 hb.2.1,le_rfl,by simpa only [add_zero] using hb.2.2⟩
  have hY : Y.2 ∈ C.wLp (-t) q := (C.hatTest (-t) q y hy).2.property
  have hYa : Ya.2 ∈ C.wLp (-s) q := by
    have h := C.thetaAmb_mem α hY
    rwa [show -t-α = -s by dsimp [s];ring] at h
  have hYb : Yb.2 ∈ C.wLp (-s) q := by
    have h := C.thetaAmb_mem b (C.hatTest (-s+b) q y hy).2.property
    rwa [add_sub_cancel_right] at h
  have hYb' : Yb.2 ∈ C.wLp (-(t+b)) q := by
    have h := C.thetaAmb_mem b hY
    rwa [show -t-b = -(t+b) by ring] at h
  let xa : ℂ × C.wLp (-s) q := (Ya.1,⟨Ya.2,hYa⟩)
  let xb : ℂ × C.wLp (-s) q := (Yb.1,⟨Yb.2,hYb⟩)
  let Fa := C.JAtAmb t α p q Y
  let Fb := C.JAtAmb t b p q Y
  let Ga := C.JAtAmb s 0 p q Ya
  let Gb := C.JAtAmb s 0 p q Yb
  have hGa : Ga = C.hatEmbed (-s) q (C.JAtop s 0 p q xa) := C.JAtAmb_apply xa
  have hGb : Gb = C.hatEmbed (-s) q (C.JAtop s 0 p q xb) := C.JAtAmb_apply xb
  have hFa : Fa = C.hatThetaAmb (-α) Ga := C.JAtAmb_thetaTransport ha Y hY
  have hFb : Fb = C.hatThetaAmb (-b) Gb :=
    (C.JAtAmb_thetaTransport hb Y hY).trans (congrArg (C.hatThetaAmb (-b))
      (C.JAtAmb_independent_of_mem hrb hra hq hq Yb hYb' hYb))
  have hGaGb : Ga-Gb = C.hatEmbed (-s) q (C.JAtop s 0 p q (xa-xb)) := by
    have e₁ := LinearMap.map_sub (C.JAtop s 0 p q).toLinearMap xa xb
    have e₂ := LinearMap.map_sub (C.hatEmbed (-s) q) (C.JAtop s 0 p q xa) (C.JAtop s 0 p q xb)
    exact (congrArg₂ (· - ·) hGa hGb).trans (e₂.symm.trans (congrArg (C.hatEmbed (-s) q) e₁.symm))
  have hGmem : (Ga-Gb).2 ∈ C.wLp (-s) q := by
    rw [hGaGb]
    exact (C.JAtop s 0 p q (xa-xb)).2.property
  have hGbmem : Gb.2 ∈ C.wLp (-s) q := by
    rw [hGb]
    exact (C.JAtop s 0 p q xb).2.property
  have hFbmem : Fb.2 ∈ C.wLp (-t) q := by
    let x : ℂ × C.wLp (-t) q := (Y.1,⟨Y.2,hY⟩)
    rw [show Fb = C.hatEmbed (-t) q (C.JAtop t b p q x) from C.JAtAmb_apply x]
    exact (C.JAtop t b p q x).2.property
  have hθ : C.hatThetaAmb (b-α) Fb = C.hatThetaAmb (-α) Gb := by
    rw [hFb,C.hatThetaAmb_comp,show b-α+ -b = -α by ring]
  let D := C.hatThetaAmb (-α) (Ga-Gb)
  let H := C.hatThetaAmb (b-α) Fb-Fb
  have hD : D.2 ∈ C.wLp (-t) q := by
    have h := C.thetaAmb_mem (-α) hGmem
    rwa [show -s-(-α) = -t by dsimp [s];ring] at h
  have hH : H.2 ∈ C.wLp (-t) q := by
    have h := C.thetaAmb_mem (-α) hGbmem
    rw [show -s-(-α) = -t by dsimp [s];ring] at h
    have hh : (C.hatThetaAmb (b-α) Fb).2 ∈ C.wLp (-t) q := by rw [hθ]; exact h
    exact (C.wLp (-t) q).sub_mem hh hFbmem
  have hsum : Fa-Fb = D+H := by
    change Fa-Fb = C.hatThetaAmb (-α) (Ga-Gb)+(C.hatThetaAmb (b-α) Fb-Fb)
    rw [C.hatThetaAmb_sub,hθ,hFa]
    abel
  have hnorm : C.hatWeightedValue (-s) q (Ga-Gb) ≤ M*C.hatWeightedValue (-s) q (Ya-Yb) := by
    have e₁ := (congrArg (C.hatWeightedValue (-s) q) hGaGb).trans
      (C.hatWeightedValue_embed (-s) q (C.JAtop s 0 p q (xa-xb)))
    have e₂ : C.hatWeightedValue (-s) q (Ya-Yb) = ‖xa-xb‖ := C.hatWeightedValue_embed (-s) q (xa-xb)
    exact e₁.le.trans ((hM (xa-xb)).trans_eq (congrArg (M*·) e₂.symm))
  have hDnorm := C.hatWeightedValue_theta_le (-s) (-α) q (Ga-Gb) hGmem
  rw [show -s-(-α) = -t by dsimp [s];ring, abs_neg] at hDnorm
  change C.hatWeightedValue (-t) q (Fa-Fb) ≤ Real.exp |α| * M * C.hatWeightedValue (-s) q (Ya-Yb)+C.hatWeightedValue (-t) q H
  rw [hsum]
  exact (C.hatWeightedValue_add_le (-t) q D H hD hH).trans
    (add_le_add ((hDnorm.trans (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le)).trans_eq (mul_assoc _ _ _).symm) le_rfl)

theorem hatWeightedValue_form_sub_le (b : ℝ × Ioi (0:ℝ)) (x y : ℂ × C.Amb) :
    C.testWeightedNorm ((x.2 : V → Lam V)-(y.2 : V → Lam V)) b ≤
      C.hatWeightedValue b.1 (ENNReal.ofReal b.2.val) (x-y) := by
  unfold testWeightedNorm hatWeightedValue
  have he : (fun z => wt b.1 z • ((x.2 : V → Lam V)-(y.2 : V → Lam V)) z) =ᵐ[C.vol]
      (fun z => wt b.1 z • ((x-y).2 z)) := by
    filter_upwards [AEEqFun.coeFn_sub x.2 y.2] with z hz
    change wt b.1 z • (x.2 z-y.2 z) = wt b.1 z • (x.2-y.2) z
    rw [hz]
    rfl
  rw [eLpNorm_congr_ae he]
  exact le_max_right _ _

theorem hatWeightedValue_theta_sub_eq (b : ℝ × Ioi (0:ℝ)) (a : ℝ) (x : ℂ × C.Amb) :
    C.hatWeightedValue b.1 (ENNReal.ofReal b.2.val) (C.hatThetaAmb a x-x) =
      C.testWeightedNorm (thetaRaw a (x.2 : V → Lam V)-(x.2 : V → Lam V)) b := by
  unfold hatWeightedValue testWeightedNorm
  have hscalar : (C.hatThetaAmb a x-x).1 = 0 := sub_self _
  rw [hscalar,norm_zero,max_eq_right ENNReal.toReal_nonneg]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [AEEqFun.coeFn_sub (C.thetaAmb a x.2) x.2,C.th_coe_thetaAmb a x.2] with z h₁ h₂
  change wt b.1 z • (C.thetaAmb a x.2-x.2) z = wt b.1 z • (thetaRaw a (x.2 : V → Lam V) z-x.2 z)
  rw [h₁]
  change wt b.1 z • (C.thetaAmb a x.2 z-x.2 z) = _
  rw [h₂]

end Bost.Lafforgue.Chart
