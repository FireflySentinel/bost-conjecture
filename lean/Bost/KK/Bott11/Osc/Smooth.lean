module

public import Bost.KK.Bott11.Osc.Domain

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter Bost.Amenable

namespace Bost.KK.Bott11.Osc

structure CompactC1 where
  toFun : Plane.Euc → ℝ
  smooth : ContDiff ℝ 1 toFun
  support : HasCompactSupport toFun

theorem CompactC1.continuous (g : CompactC1) : Continuous g.toFun := g.smooth.continuous

theorem CompactC1.hasLineDerivAt (g : CompactC1) (j : Fin 2) (x : Plane.Euc) :
    HasLineDerivAt ℝ g.toFun (dF j g.toFun x) x (axis j) :=
  (g.smooth.differentiable one_ne_zero x).lineDifferentiableAt.hasLineDerivAt

theorem CompactC1.continuous_dF (g : CompactC1) (j : Fin 2) : Continuous (dF j g.toFun) := by
  have h : dF j g.toFun = fun x => fderiv ℝ g.toFun x (axis j) :=
    funext fun x => (g.smooth.differentiable one_ne_zero x).lineDeriv_eq_fderiv
  rw [h]
  exact (g.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem CompactC1.support_dF (g : CompactC1) (j : Fin 2) : HasCompactSupport (dF j g.toFun) := by
  have h : dF j g.toFun = fun x => fderiv ℝ g.toFun x (axis j) :=
    funext fun x => (g.smooth.differentiable one_ne_zero x).lineDeriv_eq_fderiv
  rw [h]
  exact g.support.fderiv_apply ℝ (axis j)

theorem integrable_compact_right {f g : Plane.Euc → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : HasCompactSupport g) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport h.mul_left

theorem continuous_mirF {f : Plane.Euc → ℝ} (hf : Continuous f) : Continuous (mirF f) :=
  hf.comp Plane.mirror.continuous

theorem compactSupport_mirF {f : Plane.Euc → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (mirF f) :=
  hf.comp_homeomorph Plane.mirror.toContinuousLinearEquiv.toHomeomorph

theorem continuous_mem {p : Plane.Euc → ℝ} (hp : p ∈ Sp) : Continuous p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨α, rfl⟩ := hp
    exact continuous_hermD α
  | zero => exact continuous_const
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.const_smul c

theorem compact_parts {f : Plane.Euc → ℝ} (hf : f ∈ Sp) (g : CompactC1) (j : Fin 2) :
    ∫ x, f x * dF j g.toFun x = -∫ x, dF j f x * g.toFun x := by
  have df := lineDeriv_mem hf j
  refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := axis j) (f := f) (f' := dF j f) (g := g.toFun)
    (g' := dF j g.toFun) ?_ ?_ ?_ (fun x _ => df.2 x) (fun x _ => g.hasLineDerivAt j x)
  · exact integrable_compact_right (continuous_mem df.1) g.continuous g.support
  · exact integrable_compact_right (continuous_mem hf) (g.continuous_dF j) (g.support_dF j)
  · exact integrable_compact_right (continuous_mem hf) g.continuous g.support

theorem compact_parts_mirror {f : Plane.Euc → ℝ} (hf : f ∈ Sp) (g : CompactC1) :
    ∫ x, f x * mirF (dF 1 g.toFun) x = ∫ x, mirF (dF 1 f) x * g.toFun x := by
  have h1 : ∫ x, f x * mirF (dF 1 g.toFun) x = ∫ x, mirF f x * dF 1 g.toFun x := by
    rw [← integral_mirror fun x => mirF f x * dF 1 g.toFun x]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change f x * dF 1 g.toFun (Plane.mirror x) =
      f (Plane.mirror (Plane.mirror x)) * dF 1 g.toFun (Plane.mirror x)
    rw [Plane.mirror_mirror]
  rw [h1, compact_parts (mirF_mem hf) g 1, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change -(dF 1 (mirF f) x * g.toFun x) = dF 1 f (Plane.mirror x) * g.toFun x
  rw [dF_mirF_one hf]
  ring

theorem compact_reflect (f g : Plane.Euc → ℝ) :
    ∫ x, f x * (x 1 * mirF g x) = -∫ x, (x 1 * mirF f x) * g x := by
  rw [← integral_mirror fun x => f x * (x 1 * mirF g x), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change f (Plane.mirror x) * (Plane.mirror x 1 * g (Plane.mirror (Plane.mirror x))) =
    -(x 1 * f (Plane.mirror x) * g x)
  rw [Plane.mirror_mirror, Plane.mirror_one]
  ring

theorem compact_pair {f : Plane.Euc → ℝ} (hf : f ∈ Sp) (g h k l : CompactC1) (t s₁ s₂ : ℝ) :
    ∫ x, f x * (x 0 * g.toFun x + t * (x 1 * mirF h.toFun x) +
        (s₁ * dF 0 k.toFun x + s₂ * mirF (dF 1 l.toFun) x)) =
      (∫ x, (x 0 * f x) * g.toFun x) - t * (∫ x, (x 1 * mirF f x) * h.toFun x) -
        s₁ * (∫ x, dF 0 f x * k.toFun x) + s₂ * ∫ x, mirF (dF 1 f) x * l.toFun x := by
  have cf := continuous_mem hf
  have c0 : Continuous fun x : Plane.Euc => x 0 := continuous_coord 0
  have c1 : Continuous fun x : Plane.Euc => x 1 := continuous_coord 1
  have i1 : Integrable (fun x => f x * (x 0 * g.toFun x)) :=
    integrable_compact_right cf (c0.mul g.continuous) g.support.mul_left
  have i2 : Integrable (fun x => f x * (x 1 * mirF h.toFun x)) :=
    integrable_compact_right cf (c1.mul (continuous_mirF h.continuous))
      (compactSupport_mirF h.support).mul_left
  have i3 : Integrable (fun x => f x * dF 0 k.toFun x) :=
    integrable_compact_right cf (k.continuous_dF 0) (k.support_dF 0)
  have i4 : Integrable (fun x => f x * mirF (dF 1 l.toFun) x) :=
    integrable_compact_right cf (continuous_mirF (l.continuous_dF 1))
      (compactSupport_mirF (l.support_dF 1))
  have e : (fun x => f x * (x 0 * g.toFun x + t * (x 1 * mirF h.toFun x) +
        (s₁ * dF 0 k.toFun x + s₂ * mirF (dF 1 l.toFun) x))) =
      fun x => f x * (x 0 * g.toFun x) + t * (f x * (x 1 * mirF h.toFun x)) +
        (s₁ * (f x * dF 0 k.toFun x) + s₂ * (f x * mirF (dF 1 l.toFun) x)) :=
    funext fun x => by ring
  have i12 : Integrable (fun x => f x * (x 0 * g.toFun x) +
      t * (f x * (x 1 * mirF h.toFun x))) := i1.add (i2.const_mul t)
  have i34 : Integrable (fun x => s₁ * (f x * dF 0 k.toFun x) +
      s₂ * (f x * mirF (dF 1 l.toFun) x)) := (i3.const_mul s₁).add (i4.const_mul s₂)
  have h1 : ∫ x, f x * (x 0 * g.toFun x) = ∫ x, (x 0 * f x) * g.toFun x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      change f x * (x 0 * g.toFun x) = x 0 * f x * g.toFun x
      ring)
  rw [e, integral_add i12 i34, integral_add i1 (i2.const_mul t),
    integral_add (i3.const_mul s₁) (i4.const_mul s₂), integral_const_mul, integral_const_mul,
    integral_const_mul, h1, compact_reflect, compact_parts hf k 0, compact_parts_mirror hf l]
  ring

theorem compact_expand {f g h k : Plane.Euc → ℝ} (hf : f ∈ Sp) (hg : g ∈ Sp) (hh : h ∈ Sp)
    (hk : k ∈ Sp) (v : CompactC1) (t s₁ s₂ : ℝ) :
    ∫ x, (x 0 * f x + t * (x 1 * mirF g x) + (s₁ * dF 0 h x + s₂ * mirF (dF 1 k) x)) *
        v.toFun x =
      (∫ x, (x 0 * f x) * v.toFun x) + t * (∫ x, (x 1 * mirF g x) * v.toFun x) +
        s₁ * (∫ x, dF 0 h x * v.toFun x) + s₂ * ∫ x, mirF (dF 1 k) x * v.toFun x := by
  have c0 : Continuous fun x : Plane.Euc => x 0 := continuous_coord 0
  have c1 : Continuous fun x : Plane.Euc => x 1 := continuous_coord 1
  have I {a : Plane.Euc → ℝ} (ha : Continuous a) : Integrable (fun x => a x * v.toFun x) :=
    integrable_compact_right ha v.continuous v.support
  have i1 : Integrable (fun x => (x 0 * f x) * v.toFun x) := I (c0.mul (continuous_mem hf))
  have i2 : Integrable (fun x => (x 1 * mirF g x) * v.toFun x) :=
    I (c1.mul (continuous_mirF (continuous_mem hg)))
  have i3 : Integrable (fun x => dF 0 h x * v.toFun x) :=
    I (continuous_mem (lineDeriv_mem hh 0).1)
  have i4 : Integrable (fun x => mirF (dF 1 k) x * v.toFun x) :=
    I (continuous_mirF (continuous_mem (lineDeriv_mem hk 1).1))
  have e : (fun x => (x 0 * f x + t * (x 1 * mirF g x) +
        (s₁ * dF 0 h x + s₂ * mirF (dF 1 k) x)) * v.toFun x) =
      fun x => (x 0 * f x) * v.toFun x + t * ((x 1 * mirF g x) * v.toFun x) +
        (s₁ * (dF 0 h x * v.toFun x) + s₂ * (mirF (dF 1 k) x * v.toFun x)) :=
    funext fun x => by ring
  have i12 : Integrable (fun x => (x 0 * f x) * v.toFun x +
      t * ((x 1 * mirF g x) * v.toFun x)) := i1.add (i2.const_mul t)
  have i34 : Integrable (fun x => s₁ * (dF 0 h x * v.toFun x) +
      s₂ * (mirF (dF 1 k) x * v.toFun x)) := (i3.const_mul s₁).add (i4.const_mul s₂)
  rw [e, integral_add i12 i34, integral_add i1 (i2.const_mul t),
    integral_add (i3.const_mul s₁) (i4.const_mul s₂), integral_const_mul, integral_const_mul,
    integral_const_mul]
  ring

theorem inner_of_ae (f g : Plane.EucL2 ℝ) (U V : Plane.Euc → ℝ) (hf : ⇑f =ᵐ[volume] U)
    (hg : ⇑g =ᵐ[volume] V) : ⟪f, g⟫_ℝ = ∫ x, U x * V x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h h'
  rw [h, h', RCLike.inner_apply, conj_trivial, mul_comm]

theorem mem_closure_of_smooth (v : Fin 2 → Fin 2 → CompactC1) (x y : HZ)
    (hx : Rep x fun a b => (v a b).toFun)
    (hy : Rep y (diracFun (v 0 0).toFun (v 0 1).toFun (v 1 0).toFun (v 1 1).toFun)) :
    (x, y) ∈ closure (coreGraph : Set (HZ × HZ)) := by
  refine mem_closure_of_weak x y fun i => ?_
  obtain ⟨p, hp, q, hq, r, hr, s, hs, h1, h2⟩ := good_basis i
  have hl (a b : Fin 2) (P : Plane.Euc → ℝ) (hP : ⇑(basis i a b) =ᵐ[volume] P) :
      ⟪basis i a b, y a b⟫_ℝ = ∫ z, P z *
        diracFun (v 0 0).toFun (v 0 1).toFun (v 1 0).toFun (v 1 1).toFun a b z :=
    inner_of_ae _ _ _ _ hP (hy a b)
  have hr' (a b : Fin 2) : ⟪diracBasis i a b, x a b⟫_ℝ =
      ∫ z, diracFun p q r s a b z * (v a b).toFun z := inner_of_ae _ _ _ _ (h2 a b) (hx a b)
  have l00 : ⟪basis i 0 0, y 0 0⟫_ℝ = ∫ z, p z * (z 0 * (v 1 0).toFun z +
      1 * (z 1 * mirF (v 1 0).toFun z) +
      ((-1) * dF 0 (v 0 1).toFun z + (-1) * mirF (dF 1 (v 0 1).toFun) z)) := by
    rw [hl 0 0 p (h1 0 0)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change p z * (z 0 * (v 1 0).toFun z + z 1 * mirF (v 1 0).toFun z +
      (-dF 0 (v 0 1).toFun z - mirF (dF 1 (v 0 1).toFun) z)) = _
    ring
  have l01 : ⟪basis i 0 1, y 0 1⟫_ℝ = ∫ z, q z * (z 0 * (v 1 1).toFun z +
      1 * (z 1 * mirF (v 1 1).toFun z) +
      (1 * dF 0 (v 0 0).toFun z + (-1) * mirF (dF 1 (v 0 0).toFun) z)) := by
    rw [hl 0 1 q (h1 0 1)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change q z * (z 0 * (v 1 1).toFun z + z 1 * mirF (v 1 1).toFun z +
      (dF 0 (v 0 0).toFun z - mirF (dF 1 (v 0 0).toFun) z)) = _
    ring
  have l10 : ⟪basis i 1 0, y 1 0⟫_ℝ = ∫ z, r z * (z 0 * (v 0 0).toFun z +
      (-1) * (z 1 * mirF (v 0 0).toFun z) +
      (1 * dF 0 (v 1 1).toFun z + 1 * mirF (dF 1 (v 1 1).toFun) z)) := by
    rw [hl 1 0 r (h1 1 0)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change r z * (z 0 * (v 0 0).toFun z - z 1 * mirF (v 0 0).toFun z +
      (dF 0 (v 1 1).toFun z + mirF (dF 1 (v 1 1).toFun) z)) = _
    ring
  have l11 : ⟪basis i 1 1, y 1 1⟫_ℝ = ∫ z, s z * (z 0 * (v 0 1).toFun z +
      (-1) * (z 1 * mirF (v 0 1).toFun z) +
      ((-1) * dF 0 (v 1 0).toFun z + 1 * mirF (dF 1 (v 1 0).toFun) z)) := by
    rw [hl 1 1 s (h1 1 1)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change s z * (z 0 * (v 0 1).toFun z - z 1 * mirF (v 0 1).toFun z +
      (-dF 0 (v 1 0).toFun z + mirF (dF 1 (v 1 0).toFun) z)) = _
    ring
  have r00 : ⟪diracBasis i 0 0, x 0 0⟫_ℝ = ∫ z, (z 0 * r z + 1 * (z 1 * mirF r z) +
      ((-1) * dF 0 q z + (-1) * mirF (dF 1 q) z)) * (v 0 0).toFun z := by
    rw [hr' 0 0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (z 0 * r z + z 1 * mirF r z + (-dF 0 q z - mirF (dF 1 q) z)) * (v 0 0).toFun z = _
    ring
  have r01 : ⟪diracBasis i 0 1, x 0 1⟫_ℝ = ∫ z, (z 0 * s z + 1 * (z 1 * mirF s z) +
      (1 * dF 0 p z + (-1) * mirF (dF 1 p) z)) * (v 0 1).toFun z := by
    rw [hr' 0 1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (z 0 * s z + z 1 * mirF s z + (dF 0 p z - mirF (dF 1 p) z)) * (v 0 1).toFun z = _
    ring
  have r10 : ⟪diracBasis i 1 0, x 1 0⟫_ℝ = ∫ z, (z 0 * p z + (-1) * (z 1 * mirF p z) +
      (1 * dF 0 s z + 1 * mirF (dF 1 s) z)) * (v 1 0).toFun z := by
    rw [hr' 1 0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (z 0 * p z - z 1 * mirF p z + (dF 0 s z + mirF (dF 1 s) z)) * (v 1 0).toFun z = _
    ring
  have r11 : ⟪diracBasis i 1 1, x 1 1⟫_ℝ = ∫ z, (z 0 * q z + (-1) * (z 1 * mirF q z) +
      ((-1) * dF 0 r z + 1 * mirF (dF 1 r) z)) * (v 1 1).toFun z := by
    rw [hr' 1 1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (z 0 * q z - z 1 * mirF q z + (-dF 0 r z + mirF (dF 1 r) z)) * (v 1 1).toFun z = _
    ring
  rw [inner_HZ, inner_HZ]
  simp only [Fin.sum_univ_two]
  rw [l00, l01, l10, l11, r00, r01, r10, r11, compact_pair hp, compact_pair hq,
    compact_pair hr, compact_pair hs, compact_expand hr hr hq hq, compact_expand hs hs hp hp,
    compact_expand hp hp hs hs, compact_expand hq hq hr hr]
  ring

end Bost.KK.Bott11.Osc
