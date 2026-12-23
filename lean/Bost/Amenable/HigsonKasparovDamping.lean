module

public import Bost.Analytic.ClosedStarIdealQuotient

@[expose] public section

noncomputable section

namespace Bost.Amenable.HigsonKasparov.ProperExtension

variable {A : Type*} [CStarAlgebra A]

def damping (s : A) : A := cfc (fun t : ℝ => (√(max 1 t))⁻¹) s

theorem continuous_dampingFunction : Continuous fun t : ℝ => (√(max 1 t))⁻¹ :=
  (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀ fun _ =>
    (Real.sqrt_pos.mpr (lt_max_of_lt_left one_pos)).ne'

theorem damping_star (s : A) : star (damping s) = damping s :=
  (cfc_predicate (R := ℝ) _ s : IsSelfAdjoint (damping s))

theorem damping_compression [PartialOrder A] [StarOrderedRing A] {s : A} (hs : IsSelfAdjoint s) :
    0 ≤ 1 - damping s * s * damping s := by
  have hc := continuous_dampingFunction.continuousOn (s := spectrum ℝ s)
  have h : damping s * s * damping s =
      cfc (fun t : ℝ => (√(max 1 t))⁻¹ * t * (√(max 1 t))⁻¹) s := by
    rw [cfc_mul (a := s) (fun t => (√(max 1 t))⁻¹ * t) _ (hc.mul continuousOn_id) hc,
      cfc_mul (a := s) _ (fun t => t) hc continuousOn_id, cfc_id' ℝ s]
    rfl
  rw [sub_nonneg, h]
  refine cfc_le_one _ s fun t _ => ?_
  have hm : 0 < max 1 t := lt_max_of_lt_left one_pos
  have h1 : (√(max 1 t))⁻¹ * t * (√(max 1 t))⁻¹ = t / max 1 t := by
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hm.le, inv_mul_eq_div]
  rw [h1, div_le_one hm]
  exact le_max_right _ _

theorem damping_compression_square {s : A} (hs : IsSelfAdjoint s) :
    ∃ y : A, 1 - damping s * s * damping s = star y * y := by
  let : PartialOrder A := CStarAlgebra.spectralOrder _
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (damping_compression hs)

theorem damping_map_eq_one {Q : Type*} [CStarAlgebra Q] (q : A →⋆ₐ[ℂ] Q) (hqc : Continuous q)
    {s : A} (hs : IsSelfAdjoint s) (hqs : ‖q s‖ ≤ 1) : q (damping s) = 1 := by
  have hqsa : IsSelfAdjoint (q s) := hs.map q
  have h1 : q (damping s) = cfc (fun t : ℝ => (√(max 1 t))⁻¹) (q s) :=
    StarAlgHomClass.map_cfc q _ s continuous_dampingFunction.continuousOn hqc hs hqsa
  rcases subsingleton_or_nontrivial Q with _ | _
  · exact Subsingleton.elim _ _
  rw [h1, ← cfc_const_one ℝ (q s)]
  refine cfc_congr fun x hx => ?_
  have hx1 : x ≤ 1 := (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hqs)
  change (√(max 1 x))⁻¹ = 1
  rw [max_eq_left hx1, Real.sqrt_one, inv_one]

theorem damping_sub_one_mem (J : OAI.Pureness.ClosedStarIdeal A) {s t : A}
    (hs : IsSelfAdjoint s) (ht : ‖t‖ ≤ 1) (hst : s - t ∈ J.ideal) : damping s - 1 ∈ J.ideal := by
  let : PartialOrder A := CStarAlgebra.spectralOrder _
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _
  have hq : J.quotientStarHom s = J.quotientStarHom t := by
    rw [← sub_eq_zero, ← map_sub]
    exact J.quotientStarHom_eq_zero.mpr hst
  have hqs : ‖J.quotientStarHom s‖ ≤ 1 := by
    rw [hq]
    exact (J.quotientMap_norm_le t).trans ht
  refine J.quotientStarHom_eq_zero.mp ?_
  rw [map_sub, map_one, sub_eq_zero]
  exact damping_map_eq_one J.quotientStarHom J.quotientStarHom_continuous hs hqs

theorem exists_square_complement {Z : Type*} [NonUnitalCStarAlgebra Z] (b w : Z)
    (hw : star w = w) :
    ∃ d, star d * d = ((‖b‖ ^ 2 : ℝ) : ℂ) • (w * w) - w * (star b * b) * w := by
  let : PartialOrder Z := CStarAlgebra.spectralOrder _
  let : StarOrderedRing Z := CStarAlgebra.spectralOrderedRing _
  have h := CStarAlgebra.star_left_conjugate_le_norm_smul (a := w) (b := star b * b)
    (IsSelfAdjoint.star_mul_self b)
  rw [hw, CStarRing.norm_star_mul_self, ← pow_two, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  obtain ⟨d, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
  exact ⟨d, hd.symm⟩

theorem exists_norm_complement {Z : Type*} [NonUnitalCStarAlgebra Z] (c : Z) :
    ∃ e : Z, star e = e ∧ e * e = ((2 * ‖c‖ : ℝ) : ℂ) • e - star c * c := by
  let : PartialOrder (Unitization ℂ Z) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Unitization ℂ Z) := CStarAlgebra.spectralOrderedRing _
  set m : Unitization ℂ Z := algebraMap ℂ (Unitization ℂ Z) ((‖c‖ : ℝ) : ℂ) with hm
  set x : Unitization ℂ Z := m * m - ((star c * c : Z) : Unitization ℂ Z) with hx
  have hm' : star m = m := by
    rw [hm, ← algebraMap_star_comm, Complex.star_def, Complex.conj_ofReal]
  have hx0 : 0 ≤ x := by
    have h1 : ((star c * c : Z) : Unitization ℂ Z) =
        star (c : Unitization ℂ Z) * (c : Unitization ℂ Z) := by
      rw [Unitization.inr_mul, Unitization.inr_star]
    have h2 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := (c : Unitization ℂ Z))
    rw [Unitization.norm_inr] at h2
    rw [hx, sub_nonneg, h1]
    refine h2.trans_eq ?_
    rw [hm, ← map_mul, pow_two, ← Complex.ofReal_mul,
      IsScalarTower.algebraMap_apply ℝ ℂ (Unitization ℂ Z), Complex.coe_algebraMap]
  set y := CFC.sqrt x with hy
  have hy0 : 0 ≤ y := CFC.sqrt_nonneg _
  have hyy : y * y = x := CFC.sqrt_mul_sqrt_self x hx0
  have hys : star y = y := (IsSelfAdjoint.of_nonneg hy0).star_eq
  have hfm : m.fst = ((‖c‖ : ℝ) : ℂ) := rfl
  have hfy : y.fst = ((‖c‖ : ℝ) : ℂ) := by
    have h1 : y.fst * y.fst = ((‖c‖ : ℝ) : ℂ) * ((‖c‖ : ℝ) : ℂ) := by
      rw [← Unitization.fst_mul, hyy, hx]
      change m.fst * m.fst - 0 = _
      rw [sub_zero, hfm]
    obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy0
    have h2 : y.fst = ((Complex.normSq r.fst : ℝ) : ℂ) := by
      rw [hr, Unitization.fst_mul, Unitization.fst_star, Complex.star_def,
        Complex.normSq_eq_conj_mul_self]
    rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
    rw [h2, Complex.ofReal_inj]
    exact (mul_self_inj (Complex.normSq_nonneg _) (norm_nonneg c)).mp h1
  set e : Z := (m - y).snd with he
  have hee : (e : Unitization ℂ Z) = m - y := by
    refine Unitization.ext ?_ rfl
    rw [Unitization.fst_inr]
    change (0 : ℂ) = m.fst - y.fst
    rw [hfm, hfy, sub_self]
  refine ⟨e, ?_, ?_⟩
  · refine Unitization.inr_injective (R := ℂ) ?_
    rw [Unitization.inr_star, hee, star_sub, hm', hys]
  · refine Unitization.inr_injective (R := ℂ) ?_
    have h1 : (((2 * ‖c‖ : ℝ) : ℂ) • e - star c * c : Z) =
        (((2 * ‖c‖ : ℝ) : ℂ) • (e : Unitization ℂ Z) -
          ((star c * c : Z) : Unitization ℂ Z) : Unitization ℂ Z) := by
      rw [Unitization.inr_sub, Unitization.inr_smul]
    rw [Unitization.inr_mul, h1, hee]
    have h2 : ((2 * ‖c‖ : ℝ) : ℂ) • (m - y) = m * (m - y) + (m - y) * m := by
      have h3 : (m - y) * m = m * (m - y) := (Algebra.commutes _ _).symm
      rw [h3, Algebra.smul_def, Complex.ofReal_mul, map_mul]
      have h4 : algebraMap ℂ (Unitization ℂ Z) ((2 : ℝ) : ℂ) = 2 := by
        rw [Complex.ofReal_ofNat, map_ofNat]
      rw [h4, ← hm, mul_assoc, two_mul]
    have h5 : ((star c * c : Z) : Unitization ℂ Z) = m * m - y * y := by
      rw [hyy, hx, sub_sub_cancel]
    rw [h2, h5]
    have h6 : y * m = m * y := (Algebra.commutes _ _).symm
    simp only [mul_sub, sub_mul, h6]
    abel

section UnitizationIdeal

variable (Z : Type*) [NonUnitalCStarAlgebra Z]

def unitizationTwoSided : TwoSidedIdeal (Unitization ℂ Z) :=
  TwoSidedIdeal.mk' {x : Unitization ℂ Z | x.fst = 0} rfl
    (fun {x y} (hx : x.fst = 0) (hy : y.fst = 0) => by
      change (x + y).fst = 0
      rw [Unitization.fst_add, hx, hy, add_zero])
    (fun {x} (hx : x.fst = 0) => by
      change (-x).fst = 0
      rw [Unitization.fst_neg, hx, neg_zero])
    (fun {x y} (hy : y.fst = 0) => by
      change (x * y).fst = 0
      rw [Unitization.fst_mul, hy, mul_zero])
    (fun {x y} (hx : x.fst = 0) => by
      change (x * y).fst = 0
      rw [Unitization.fst_mul, hx, zero_mul])

theorem mem_unitizationTwoSided (x : Unitization ℂ Z) : x ∈ unitizationTwoSided Z ↔ x.fst = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

def unitizationIdeal : OAI.Pureness.ClosedStarIdeal (Unitization ℂ Z) where
  ideal := unitizationTwoSided Z
  star_mem := fun {a} h => (mem_unitizationTwoSided Z _).mpr (by
    rw [Unitization.fst_star, (mem_unitizationTwoSided Z a).mp h, star_zero])
  isClosed := by
    have h : (unitizationTwoSided Z : Set (Unitization ℂ Z)) = {x | x.fst = 0} :=
      Set.ext fun x => mem_unitizationTwoSided Z x
    rw [h]
    exact isClosed_eq (Unitization.uniformContinuous_fst (𝕜 := ℂ) (A := Z)).continuous
      continuous_const

theorem mem_unitizationIdeal (x : Unitization ℂ Z) :
    x ∈ (unitizationIdeal Z).ideal ↔ x.fst = 0 :=
  mem_unitizationTwoSided Z x

end UnitizationIdeal

end Bost.Amenable.HigsonKasparov.ProperExtension
