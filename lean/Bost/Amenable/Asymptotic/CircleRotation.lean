module

public import Bost.Amenable.Asymptotic.CircleAlgebra

@[expose] public section

noncomputable section
open Set Filter Topology OAI.Pureness

namespace Bost.Asymptotic

variable {A : Type*} [CStarAlgebra A]

def rotationProfileCos (s t : ℝ) : ℝ := Real.cos (s * Real.arcsin (Real.sqrt t))

def rotationProfileSin (s t : ℝ) : ℝ := Real.sin (s * Real.arcsin (Real.sqrt t))

theorem continuous_rotationProfileCos (s : ℝ) : Continuous (rotationProfileCos s) :=
  Real.continuous_cos.comp
    (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt))

theorem continuous_rotationProfileSin (s : ℝ) : Continuous (rotationProfileSin s) :=
  Real.continuous_sin.comp
    (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt))

def rotationCos (s : ℝ) (r : A) : A := cfc (rotationProfileCos s) r

def rotationSin (s : ℝ) (r : A) : A := cfc (rotationProfileSin s) r

theorem star_rotationCos (s : ℝ) (r : A) : star (rotationCos s r) = rotationCos s r :=
  IsSelfAdjoint.cfc.star_eq

theorem star_rotationSin (s : ℝ) (r : A) : star (rotationSin s r) = rotationSin s r :=
  IsSelfAdjoint.cfc.star_eq

theorem commute_rotation (s : ℝ) (r : A) : Commute (rotationCos s r) (rotationSin s r) :=
  cfc_commute_cfc _ _ r

theorem rotation_sq_add_sq (s : ℝ) {r : A} (hr : IsSelfAdjoint r) :
    rotationCos s r * rotationCos s r + rotationSin s r * rotationSin s r = 1 := by
  have hc := continuous_rotationProfileCos s
  have hs := continuous_rotationProfileSin s
  rw [rotationCos, rotationSin, ← cfc_mul _ _ r hc.continuousOn hc.continuousOn,
    ← cfc_mul _ _ r hs.continuousOn hs.continuousOn,
    ← cfc_add r (fun t => rotationProfileCos s t * rotationProfileCos s t)
      (fun t => rotationProfileSin s t * rotationProfileSin s t) (hc.mul hc).continuousOn
      (hs.mul hs).continuousOn, ← cfc_const_one ℝ r hr]
  refine cfc_congr fun t _ => ?_
  change Real.cos (s * Real.arcsin (Real.sqrt t)) * Real.cos (s * Real.arcsin (Real.sqrt t)) +
    Real.sin (s * Real.arcsin (Real.sqrt t)) * Real.sin (s * Real.arcsin (Real.sqrt t)) = 1
  rw [← pow_two, ← pow_two, Real.cos_sq_add_sin_sq]

theorem rotationCos_zero {r : A} (hr : IsSelfAdjoint r) : rotationCos 0 r = 1 := by
  rw [rotationCos, ← cfc_const_one ℝ r hr]
  refine cfc_congr fun t _ => ?_
  rw [rotationProfileCos, zero_mul, Real.cos_zero]

theorem rotationSin_zero (r : A) : rotationSin 0 r = 0 := by
  rw [rotationSin, ← cfc_const_zero ℝ r]
  refine cfc_congr fun t _ => ?_
  rw [rotationProfileSin, zero_mul, Real.sin_zero]

theorem sqrt_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -1 ≤ Real.sqrt t ∧ Real.sqrt t ≤ 1 :=
  ⟨(neg_nonpos.mpr zero_le_one).trans (Real.sqrt_nonneg _), Real.sqrt_le_one.mpr ht.2⟩

theorem rotationSin_one_sq {r : A} (hr : IsSelfAdjoint r) (hs : spectrum ℝ r ⊆ Icc 0 1) :
    rotationSin 1 r * rotationSin 1 r = r := by
  have h := continuous_rotationProfileSin 1
  rw [rotationSin, ← cfc_mul _ _ r h.continuousOn h.continuousOn]
  refine (cfc_congr (g := fun t : ℝ => t) fun t ht => ?_).trans (cfc_id' ℝ r hr)
  have hb := sqrt_bounds (hs ht)
  change Real.sin (1 * Real.arcsin (Real.sqrt t)) * Real.sin (1 * Real.arcsin (Real.sqrt t)) = t
  rw [one_mul, Real.sin_arcsin hb.1 hb.2, Real.mul_self_sqrt (hs ht).1]

theorem rotationCos_one_sq {r : A} (hr : IsSelfAdjoint r) (hs : spectrum ℝ r ⊆ Icc 0 1) :
    rotationCos 1 r * rotationCos 1 r = 1 - r := by
  have h := rotation_sq_add_sq 1 hr
  rw [rotationSin_one_sq hr hs] at h
  exact eq_sub_of_add_eq h

theorem rotation_one_mul {r : A} (hs : spectrum ℝ r ⊆ Icc 0 1) :
    rotationCos 1 r * rotationSin 1 r = circleRoot r := by
  have hc := continuous_rotationProfileCos 1
  have hsn := continuous_rotationProfileSin 1
  rw [rotationCos, rotationSin, ← cfc_mul _ _ r hc.continuousOn hsn.continuousOn]
  refine cfc_congr fun t ht => ?_
  have hb := sqrt_bounds (hs ht)
  have h0 := (hs ht).1
  have h1 := (hs ht).2
  change Real.cos (1 * Real.arcsin (Real.sqrt t)) * Real.sin (1 * Real.arcsin (Real.sqrt t)) =
    Real.sqrt (t * (1 - t))
  rw [one_mul, Real.sin_arcsin hb.1 hb.2, Real.cos_arcsin, Real.sq_sqrt h0, mul_comm t,
    Real.sqrt_mul (sub_nonneg.mpr h1)]

theorem rotation_map (τ : A →⋆ₐ[ℂ] A) (hτ : Continuous τ) {r : A} (hr : IsSelfAdjoint r)
    (s : ℝ) : τ (rotationCos s r) = rotationCos s (τ r) ∧
      τ (rotationSin s r) = rotationSin s (τ r) :=
  ⟨τ.map_cfc _ r (hf := (continuous_rotationProfileCos s).continuousOn) (hφ := hτ) (ha := hr)
      (hφa := hr.map τ),
    τ.map_cfc _ r (hf := (continuous_rotationProfileSin s).continuousOn) (hφ := hτ) (ha := hr)
      (hφa := hr.map τ)⟩

theorem continuous_rotation_radius {X : Type*} [TopologicalSpace X] {r : X → A}
    (hc : Continuous r) (hr : ∀ x, IsSelfAdjoint (r x))
    (hsp : ∀ x, spectrum ℝ (r x) ⊆ Icc 0 1) (s : ℝ) :
    Continuous (fun x => rotationCos s (r x)) ∧ Continuous fun x => rotationSin s (r x) :=
  ⟨Continuous.cfc' isCompact_Icc _ hc hsp (continuous_rotationProfileCos s).continuousOn hr,
    Continuous.cfc' isCompact_Icc _ hc hsp (continuous_rotationProfileSin s).continuousOn hr⟩

theorem continuous_rotation_angle {r : A} (hsp : spectrum ℝ r ⊆ Icc 0 1) :
    Continuous (fun s : unitInterval => rotationCos (s : ℝ) r) ∧
      Continuous fun s : unitInterval => rotationSin (s : ℝ) r := by
  have h (f : unitInterval → ℝ → ℝ) (hf : Continuous fun z : unitInterval × ℝ => f z.1 z.2) :
      Continuous fun s => cfc (f s) r := by
    have hfc (s : unitInterval) : Continuous (f s) :=
      hf.comp (continuous_const.prodMk continuous_id)
    refine continuous_iff_continuousAt.mpr fun s₀ => ?_
    refine tendsto_cfc_fun ?_ (Eventually.of_forall fun s => (hfc s).continuousOn)
    have hu : TendstoUniformlyOn f (f s₀) (𝓝 s₀) (Icc 0 1) := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      have h' : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (0 : ℝ) 1, dist (f s₀ t) (f s t) < ε := by
        apply isCompact_Icc.eventually_forall_of_forall_eventually
        intro t _
        have hc : Continuous fun z : unitInterval × ℝ => dist (f s₀ z.2) (f z.1 z.2) :=
          ((hfc s₀).comp continuous_snd).dist hf
        refine hc.continuousAt.eventually_lt continuousAt_const ?_
        rwa [dist_self]
      exact h'
    exact hu.mono hsp
  refine ⟨h (fun s => rotationProfileCos (s : ℝ)) ?_, h (fun s => rotationProfileSin (s : ℝ)) ?_⟩
  · exact Real.continuous_cos.comp ((continuous_subtype_val.comp continuous_fst).mul
      (Real.continuous_arcsin.comp (Real.continuous_sqrt.comp continuous_snd)))
  · exact Real.continuous_sin.comp ((continuous_subtype_val.comp continuous_fst).mul
      (Real.continuous_arcsin.comp (Real.continuous_sqrt.comp continuous_snd)))

namespace CircleData

variable [PartialOrder A] [StarOrderedRing A] {J : ClosedStarIdeal A} {r F : A}
  (h : CircleData J r F)

local instance (J : ClosedStarIdeal A) :
    ContinuousFunctionalCalculus ℝ J.Quotient IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

include h

theorem rotation_commute (s : ℝ) {W : A}
    (hW : Commute (J.quotientStarHom r) (J.quotientStarHom W)) :
    Commute (J.quotientStarHom (rotationCos s r)) (J.quotientStarHom W) ∧
      Commute (J.quotientStarHom (rotationSin s r)) (J.quotientStarHom W) := by
  have hc : J.quotientStarHom (rotationCos s r) =
      cfc (rotationProfileCos s) (J.quotientStarHom r) :=
    J.quotientStarHom.map_cfc _ r (hf := (continuous_rotationProfileCos s).continuousOn)
      (hφ := J.quotientStarHom_continuous) (ha := h.selfAdjoint)
      (hφa := h.selfAdjoint.map J.quotientStarHom)
  have hs : J.quotientStarHom (rotationSin s r) =
      cfc (rotationProfileSin s) (J.quotientStarHom r) :=
    J.quotientStarHom.map_cfc _ r (hf := (continuous_rotationProfileSin s).continuousOn)
      (hφ := J.quotientStarHom_continuous) (ha := h.selfAdjoint)
      (hφa := h.selfAdjoint.map J.quotientStarHom)
  rw [hc, hs]
  exact ⟨hW.cfc_real _, hW.cfc_real _⟩

omit [PartialOrder A] [StarOrderedRing A] in
theorem quotient_parts :
    let q := J.quotientStarHom
    let R := q r
    let b := q (circleRoot r)
    let c := q (rotationCos 1 r)
    let s := q (rotationSin 1 r)
    c * c = 1 - R ∧ s * s = R ∧ c * s = b ∧ s * c = b ∧ b * b = R * (1 - R) := by
  intro q R b c s
  have hcs : c * s = b := by
    rw [← map_mul, rotation_one_mul h.spectrum]
  refine ⟨?_, ?_, hcs, ?_, h.root_sq⟩
  · rw [← map_mul, rotationCos_one_sq h.selfAdjoint h.spectrum, map_sub, map_one]
  · rw [← map_mul, rotationSin_one_sq h.selfAdjoint h.spectrum]
  · rw [← map_mul, (commute_rotation 1 r).eq.symm, map_mul, hcs]

theorem rotated_first :
    (rotationCos 1 r * r - rotationSin 1 r * (circleRoot r * F)) * rotationCos 1 r -
      (rotationCos 1 r * (circleRoot r * star F) - rotationSin 1 r * (1 - r)) *
        rotationSin 1 r -
      -(r * (1 - r) * ((F - 1) + star (F - 1))) ∈ J.ideal := by
  refine mem_of_quotient_eq_zero ?_
  obtain ⟨hcc, hss, hcs, hsc, hbb⟩ := h.quotient_parts
  have hR := h.quotient_commute
  have hRs := h.quotient_commute_star
  have hcF := (h.rotation_commute 1 hR).1
  have hcFs := (h.rotation_commute 1 hRs).1
  have hsF := (h.rotation_commute 1 hR).2
  have hsFs := (h.rotation_commute 1 hRs).2
  have hbF := h.root_commute
  have hbFs := h.root_commute_star
  have hcR := (h.rotation_commute 1 (Commute.refl (J.quotientStarHom r))).1
  have hsR := (h.rotation_commute 1 (Commute.refl (J.quotientStarHom r))).2
  simp only [map_sub, map_add, map_mul, map_neg, map_one, star_sub, star_one]
  set q := J.quotientStarHom
  set R := q r
  set b := q (circleRoot r)
  set c := q (rotationCos 1 r)
  set s := q (rotationSin 1 r)
  set w := q F
  set z := q (star F)
  have e1 : c * R * c = R * (1 - R) := by
    rw [hcR.eq, mul_assoc, hcc]
  have e2 : s * (b * w) * c = R * (1 - R) * w := by
    rw [mul_assoc s, mul_assoc b, ← hcF.eq, ← mul_assoc b, ← mul_assoc s, ← mul_assoc s,
      (show s * b = b * s from by rw [← hcs, ← mul_assoc, ← (show c * s = s * c from
        hcs.trans hsc.symm)]),
      mul_assoc b s c, hsc, hbb]
  have e3 : c * (b * z) * s = R * (1 - R) * z := by
    rw [mul_assoc c, mul_assoc b, ← hsFs.eq, ← mul_assoc b, ← mul_assoc c, ← mul_assoc c,
      (show c * b = b * c from by rw [← hcs, ← mul_assoc, mul_assoc c s c,
        (show s * c = c * s from hsc.trans hcs.symm), ← mul_assoc]),
      mul_assoc b c s, hcs, hbb]
  have e4 : s * (1 - R) * s = R * (1 - R) := by
    rw [mul_sub, mul_one, sub_mul, hsR.eq, mul_assoc, hss, mul_sub, mul_one]
  rw [sub_mul, sub_mul, e1, e2, e3, e4]
  noncomm_ring

theorem rotated_upper :
    (rotationCos 1 r * r - rotationSin 1 r * (circleRoot r * F)) * rotationSin 1 r +
      (rotationCos 1 r * (circleRoot r * star F) - rotationSin 1 r * (1 - r)) *
        rotationCos 1 r -
      circleRoot r * ((1 - r) * star (F - 1) - r * (F - 1)) ∈ J.ideal := by
  refine mem_of_quotient_eq_zero ?_
  obtain ⟨hcc, hss, hcs, hsc, hbb⟩ := h.quotient_parts
  have hR := h.quotient_commute
  have hRs := h.quotient_commute_star
  have hcF := (h.rotation_commute 1 hR).1
  have hcFs := (h.rotation_commute 1 hRs).1
  have hsF := (h.rotation_commute 1 hR).2
  have hcR := (h.rotation_commute 1 (Commute.refl (J.quotientStarHom r))).1
  have hsR := (h.rotation_commute 1 (Commute.refl (J.quotientStarHom r))).2
  have hbR := h.root_commute_radius
  have hbF := h.root_commute
  have hbFs := h.root_commute_star
  simp only [map_sub, map_add, map_mul, map_one, star_sub, star_one]
  set q := J.quotientStarHom
  set R := q r
  set b := q (circleRoot r)
  set c := q (rotationCos 1 r)
  set s := q (rotationSin 1 r)
  set w := q F
  set z := q (star F)
  have e1 : c * R * s = b * R := by
    rw [hcR.eq, mul_assoc, hcs, hbR.eq]
  have e2 : s * (b * w) * s = b * (R * w) := by
    rw [mul_assoc s, mul_assoc b, ← hsF.eq, ← mul_assoc b, ← mul_assoc s, ← mul_assoc s,
      (show s * b = b * s from by
        rw [show s * b = s * (c * s) from by rw [hcs], ← mul_assoc, hsc]),
      mul_assoc b s s, hss, mul_assoc]
  have e3 : c * (b * z) * c = b * ((1 - R) * z) := by
    rw [mul_assoc c, mul_assoc b, ← hcFs.eq, ← mul_assoc b, ← mul_assoc c, ← mul_assoc c,
      (show c * b = b * c from by
        rw [show c * b = c * (s * c) from by rw [hsc], ← mul_assoc, hcs]),
      mul_assoc b c c, hcc, mul_assoc]
  have e4 : s * (1 - R) * c = b * (1 - R) := by
    rw [mul_sub, mul_one, sub_mul, hsc, hsR.eq, mul_assoc, hsc, mul_sub, mul_one, hbR.eq]
  rw [sub_mul, sub_mul, e1, e2, e3, e4]
  noncomm_ring

theorem rotated_lower :
    (rotationSin 1 r * r + rotationCos 1 r * (circleRoot r * F)) * rotationCos 1 r -
      (rotationSin 1 r * (circleRoot r * star F) + rotationCos 1 r * (1 - r)) *
        rotationSin 1 r -
      circleRoot r * ((1 - r) * (F - 1) - r * star (F - 1)) ∈ J.ideal := by
  refine mem_of_quotient_eq_zero ?_
  obtain ⟨hcc, hss, hcs, hsc, hbb⟩ := h.quotient_parts
  have hR := h.quotient_commute
  have hRs := h.quotient_commute_star
  have hcF := (h.rotation_commute 1 hR).1
  have hsF := (h.rotation_commute 1 hR).2
  have hsFs := (h.rotation_commute 1 hRs).2
  have hcR := (h.rotation_commute 1 (Commute.refl (J.quotientStarHom r))).1
  have hsR := (h.rotation_commute 1 (Commute.refl (J.quotientStarHom r))).2
  have hbR := h.root_commute_radius
  have hbF := h.root_commute
  have hbFs := h.root_commute_star
  simp only [map_sub, map_add, map_mul, map_one, star_sub, star_one]
  set q := J.quotientStarHom
  set R := q r
  set b := q (circleRoot r)
  set c := q (rotationCos 1 r)
  set s := q (rotationSin 1 r)
  set w := q F
  set z := q (star F)
  have e1 : s * R * c = b * R := by
    rw [hsR.eq, mul_assoc, hsc, hbR.eq]
  have e2 : c * (b * w) * c = b * ((1 - R) * w) := by
    rw [mul_assoc c, mul_assoc b, ← hcF.eq, ← mul_assoc b, ← mul_assoc c, ← mul_assoc c,
      (show c * b = b * c from by
        rw [show c * b = c * (s * c) from by rw [hsc], ← mul_assoc, hcs]),
      mul_assoc b c c, hcc, mul_assoc]
  have e3 : s * (b * z) * s = b * (R * z) := by
    rw [mul_assoc s, mul_assoc b, ← hsFs.eq, ← mul_assoc b, ← mul_assoc s, ← mul_assoc s,
      (show s * b = b * s from by
        rw [show s * b = s * (c * s) from by rw [hcs], ← mul_assoc, hsc]),
      mul_assoc b s s, hss, mul_assoc]
  have e4 : c * (1 - R) * s = b * (1 - R) := by
    rw [mul_sub, mul_one, sub_mul, hcs, hcR.eq, mul_assoc, hcs, mul_sub, mul_one, hbR.eq]
  rw [add_mul, add_mul, e1, e2, e3, e4]
  noncomm_ring

theorem rotated_second :
    (rotationSin 1 r * r + rotationCos 1 r * (circleRoot r * F)) * rotationSin 1 r +
      (rotationSin 1 r * (circleRoot r * star F) + rotationCos 1 r * (1 - r)) *
        rotationCos 1 r -
      (1 + r * (1 - r) * ((F - 1) + star (F - 1))) ∈ J.ideal := by
  refine mem_of_quotient_eq_zero ?_
  obtain ⟨hcc, hss, hcs, hsc, hbb⟩ := h.quotient_parts
  have hR := h.quotient_commute
  have hRs := h.quotient_commute_star
  have hcF := (h.rotation_commute 1 hR).1
  have hsF := (h.rotation_commute 1 hR).2
  have hcFs := (h.rotation_commute 1 hRs).1
  have hcR := (h.rotation_commute 1 (Commute.refl (J.quotientStarHom r))).1
  have hsR := (h.rotation_commute 1 (Commute.refl (J.quotientStarHom r))).2
  have hbF := h.root_commute
  have hbFs := h.root_commute_star
  simp only [map_sub, map_add, map_mul, map_one, star_sub, star_one]
  set q := J.quotientStarHom
  set R := q r
  set b := q (circleRoot r)
  set c := q (rotationCos 1 r)
  set s := q (rotationSin 1 r)
  set w := q F
  set z := q (star F)
  have e1 : s * R * s = R * R := by
    rw [hsR.eq, mul_assoc, hss]
  have e2 : c * (b * w) * s = R * (1 - R) * w := by
    rw [mul_assoc c, mul_assoc b, ← hsF.eq, ← mul_assoc b, ← mul_assoc c, ← mul_assoc c,
      (show c * b = b * c from by rw [← hcs, ← mul_assoc, mul_assoc c s c,
        (show s * c = c * s from hsc.trans hcs.symm), ← mul_assoc]),
      mul_assoc b c s, hcs, hbb]
  have e3 : s * (b * z) * c = R * (1 - R) * z := by
    rw [mul_assoc s, mul_assoc b, ← hcFs.eq, ← mul_assoc b, ← mul_assoc s, ← mul_assoc s,
      (show s * b = b * s from by rw [← hcs, ← mul_assoc, ← (show c * s = s * c from
        hcs.trans hsc.symm)]),
      mul_assoc b s c, hsc, hbb]
  have e4 : c * (1 - R) * c = (1 - R) * (1 - R) := by
    rw [mul_sub, mul_one, sub_mul, hcR.eq, mul_assoc, hcc, sub_mul, one_mul]
  rw [add_mul, add_mul, e1, e2, e3, e4]
  noncomm_ring

omit [PartialOrder A] [StarOrderedRing A] in
theorem isometry_reduce :
    r * (1 - r) * (star (F - 1) * (F - 1)) - -(r * (1 - r) * ((F - 1) + star (F - 1))) ∈
      J.ideal := by
  have e : r * (1 - r) * (star (F - 1) * (F - 1)) -
        -(r * (1 - r) * ((F - 1) + star (F - 1))) = r * (1 - r) * (star F * F - 1) := by
    rw [star_sub, star_one]
    noncomm_ring
  rw [e]
  exact h.isometry

omit h in
theorem rotation_translate (τ : A →⋆ₐ[ℂ] A) (hτ : Continuous τ) (hr : τ r - r ∈ J.ideal)
    (hsa : IsSelfAdjoint r) (s : ℝ) :
    τ (rotationCos s r) - rotationCos s r ∈ J.ideal ∧
      τ (rotationSin s r) - rotationSin s r ∈ J.ideal := by
  have hq : J.quotientStarHom (τ r) = J.quotientStarHom r := by
    rw [← sub_eq_zero, ← map_sub]
    exact (J.quotientStarHom_eq_zero).mpr hr
  have hm (f : ℝ → ℝ) (hf : Continuous f) :
      τ (cfc f r) - cfc f r ∈ J.ideal := by
    refine mem_of_quotient_eq ?_
    have h1 : τ (cfc f r) = cfc f (τ r) :=
      τ.map_cfc f r (hf := hf.continuousOn) (hφ := hτ) (ha := hsa) (hφa := hsa.map τ)
    have h2 : J.quotientStarHom (cfc f (τ r)) = cfc f (J.quotientStarHom (τ r)) :=
      J.quotientStarHom.map_cfc f (τ r) (hf := hf.continuousOn)
        (hφ := J.quotientStarHom_continuous) (ha := hsa.map τ)
        (hφa := (hsa.map τ).map J.quotientStarHom)
    have h3 : J.quotientStarHom (cfc f r) = cfc f (J.quotientStarHom r) :=
      J.quotientStarHom.map_cfc f r (hf := hf.continuousOn)
        (hφ := J.quotientStarHom_continuous) (ha := hsa) (hφa := hsa.map J.quotientStarHom)
    rw [h1, h2, hq, h3]
  exact ⟨hm _ (continuous_rotationProfileCos s), hm _ (continuous_rotationProfileSin s)⟩

end CircleData

end Bost.Asymptotic
