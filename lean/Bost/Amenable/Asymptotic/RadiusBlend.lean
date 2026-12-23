module

public import Bost.Amenable.Asymptotic.BlendAlgebra
public import Bost.Amenable.Asymptotic.Rho

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

variable {A : Type*} [CStarAlgebra A]

def unitBlend (u : Set.Ici (1 : ℝ) → A) (τ : ℝ) (t : Set.Ici (1 : ℝ)) : A :=
  ((1 - τ : ℝ) : ℂ) • u t + (τ : ℂ) • 1

def radiusBlend (u : Set.Ici (1 : ℝ) → A) (τ : ℝ) (x : openCube 1) : A :=
  (rhoWeight x : ℂ) • unitBlend u τ (rhoTime x)

variable {u v : Set.Ici (1 : ℝ) → A} {τ : ℝ}

theorem continuous_radiusBlend (hu : Continuous u) (τ : ℝ) : Continuous (radiusBlend u τ) := by
  have h1 : Continuous fun x : openCube 1 => ((1 - τ : ℝ) : ℂ) • u (rhoTime x) :=
    (hu.comp continuous_rhoTime).const_smul (((1 - τ : ℝ) : ℂ))
  exact (Complex.continuous_ofReal.comp continuous_rhoWeight).smul (h1.add continuous_const)

theorem norm_one_le_cstar : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (1 : A) 0, norm_zero]
    exact zero_le_one
  · exact CStarRing.norm_one.le

theorem norm_radiusBlend_le_abs (hu : ∀ t, ‖u t‖ ≤ 1) (x : openCube 1) :
    ‖radiusBlend u τ x‖ ≤ |1 - τ| + |τ| := by
  rw [radiusBlend, norm_smul, Complex.norm_real, Real.norm_of_nonneg (rhoWeight_nonneg x)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (rhoWeight_le_one x)).trans ?_
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) norm_one_le_cstar

theorem norm_unitBlend_le (hu : ∀ t, ‖u t‖ ≤ 1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (t : Set.Ici (1 : ℝ)) : ‖unitBlend u τ t‖ ≤ 1 :=
  norm_blend_le (hu t) norm_one_le_cstar h0 h1

theorem norm_radiusBlend_le (hu : ∀ t, ‖u t‖ ≤ 1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (x : openCube 1) :
    ‖radiusBlend u τ x‖ ≤ rhoWeight x := by
  rw [radiusBlend, norm_smul, Complex.norm_real, Real.norm_of_nonneg (rhoWeight_nonneg x)]
  exact mul_le_of_le_one_right (rhoWeight_nonneg x) (norm_unitBlend_le hu h0 h1 _)

theorem norm_one_sub_unitBlend_le [PartialOrder A] [StarOrderedRing A] (hp : ∀ t, 0 ≤ u t)
    (hu : ∀ t, ‖u t‖ ≤ 1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (t : Set.Ici (1 : ℝ)) :
    ‖1 - unitBlend u τ t‖ ≤ 1 := by
  have e : 1 - unitBlend u τ t =
      ((1 - τ : ℝ) : ℂ) • (1 - u t) + (τ : ℂ) • (0 : A) := one_sub_blend (u t) τ
  rw [e]
  exact norm_blend_le (norm_one_sub_le_of_nonneg (hp t) (hu t))
    (by rw [norm_zero]; exact zero_le_one) h0 h1

theorem norm_one_sub_radiusBlend_le [PartialOrder A] [StarOrderedRing A] (hp : ∀ t, 0 ≤ u t)
    (hu : ∀ t, ‖u t‖ ≤ 1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (x : openCube 1) :
    ‖1 - radiusBlend u τ x‖ ≤ 1 := by
  have e : 1 - radiusBlend u τ x = ((1 - rhoWeight x : ℝ) : ℂ) • 1 +
      (rhoWeight x : ℂ) • (1 - unitBlend u τ (rhoTime x)) :=
    one_sub_smul_eq (rhoWeight x) (unitBlend u τ (rhoTime x))
  rw [e]
  exact norm_blend_le norm_one_le_cstar (norm_one_sub_unitBlend_le hp hu h0 h1 _)
    (rhoWeight_nonneg x) (rhoWeight_le_one x)

theorem isSelfAdjoint_radiusBlend (hu : ∀ t, IsSelfAdjoint (u t)) (x : openCube 1) :
    IsSelfAdjoint (radiusBlend u τ x) := by
  change star (radiusBlend u τ x) = radiusBlend u τ x
  simp only [radiusBlend, unitBlend, star_smul, star_add, star_one, Complex.star_def,
    Complex.conj_ofReal, (hu _).star_eq]

theorem norm_radiusBlend_parameter (hu : ∀ t, ‖u t‖ ≤ 1) (τ' : ℝ) (x : openCube 1) :
    ‖radiusBlend u τ x - radiusBlend u τ' x‖ ≤ 2 * ‖τ - τ'‖ := by
  have e : radiusBlend u τ x - radiusBlend u τ' x =
      (rhoWeight x : ℂ) • (((τ - τ' : ℝ) : ℂ) • (1 - u (rhoTime x))) :=
    blend_parameter_sub (rhoWeight x) τ τ' (u (rhoTime x))
  have h1 : ‖1 - u (rhoTime x)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h2 := norm_one_le_cstar (A := A)
    have h3 := hu (rhoTime x)
    linarith
  rw [e, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (rhoWeight_nonneg x), mul_comm (2 : ℝ)]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (rhoWeight_le_one x)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

theorem radiusBlend_commutator (u : Set.Ici (1 : ℝ) → A) (τ : ℝ) (F : A) (x : openCube 1) :
    radiusBlend u τ x * F - F * radiusBlend u τ x =
      ((rhoWeight x * (1 - τ) : ℝ) : ℂ) • (u (rhoTime x) * F - F * u (rhoTime x)) :=
  blend_commutator (rhoWeight x) τ (u (rhoTime x)) F

theorem radiusBlend_sub (u v : Set.Ici (1 : ℝ) → A) (τ : ℝ) (x : openCube 1) :
    radiusBlend u τ x - radiusBlend v τ x =
      ((rhoWeight x * (1 - τ) : ℝ) : ℂ) • (u (rhoTime x) - v (rhoTime x)) :=
  blend_sub_blend (rhoWeight x) τ (u (rhoTime x)) (v (rhoTime x))

theorem tendsto_rhoWeight_defectSmul (τ : ℝ) (Z : Set.Ici (1 : ℝ) → A) (M : ℝ)
    (hM : ∀ t, ‖Z t‖ ≤ M) (hZ : Tendsto Z atTop (𝓝 0)) :
    Tendsto (fun x => ((rhoWeight x * (1 - τ) : ℝ) : ℂ) • Z (rhoTime x))
      (cocompact (openCube 1)) (𝓝 0) := by
  have h := tendsto_rhoWeight_linear (J := A) Z ⟨M, hM⟩ hZ
  have h' := h.const_smul ((1 - τ : ℝ) : ℂ)
  rw [smul_zero] at h'
  refine h'.congr fun x => ?_
  rw [← Complex.coe_smul (rhoWeight x) (Z (rhoTime x)), smul_smul, ← Complex.ofReal_mul,
    mul_comm]

theorem tendsto_radiusBlend_commutator (hu : ∀ t, ‖u t‖ ≤ 1) (τ : ℝ) (F : A)
    (h : Tendsto (fun t => u t * F - F * u t) atTop (𝓝 0)) :
    Tendsto (fun x => radiusBlend u τ x * F - F * radiusBlend u τ x)
      (cocompact (openCube 1)) (𝓝 0) := by
  refine (tendsto_rhoWeight_defectSmul τ (fun t => u t * F - F * u t) (‖F‖ + ‖F‖)
    (fun t => ?_) h).congr fun x => (radiusBlend_commutator u τ F x).symm
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hu t))
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu t))

theorem tendsto_radiusBlend_sub (hu : ∀ t, ‖u t‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1) (τ : ℝ)
    (h : Tendsto (fun t => u t - v t) atTop (𝓝 0)) :
    Tendsto (fun x => radiusBlend u τ x - radiusBlend v τ x) (cocompact (openCube 1))
      (𝓝 0) := by
  refine (tendsto_rhoWeight_defectSmul τ (fun t => u t - v t) (1 + 1) (fun t => ?_) h).congr
    fun x => (radiusBlend_sub u v τ x).symm
  exact (norm_sub_le _ _).trans (add_le_add (hu t) (hv t))

theorem norm_radiusBlend_sub_le (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {C : ℝ}
    (h : ∀ t, ‖u t - v t‖ ≤ C) (x : openCube 1) :
    ‖radiusBlend u τ x - radiusBlend v τ x‖ ≤ C := by
  rw [radiusBlend_sub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (rhoWeight_nonneg x) (sub_nonneg.mpr h1))]
  have h2 : rhoWeight x * (1 - τ) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr h1) (rhoWeight_le_one x)).trans (sub_le_self _ h0)
  exact (mul_le_mul h2 (h _) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

theorem tendsto_unitBlend_defect (hu : ∀ t, ‖u t‖ ≤ 1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (k : A)
    (h : Tendsto (fun t => u t * k - k) atTop (𝓝 0)) :
    Tendsto (fun t => unitBlend u τ t * (1 - unitBlend u τ t) * k) atTop (𝓝 0) := by
  have h2 := h.norm
  rw [norm_zero] at h2
  refine squeeze_zero_norm (fun t => ?_) h2
  have e1 : (1 - unitBlend u τ t) * k = -(((1 - τ : ℝ) : ℂ) • (u t * k - k)) :=
    blend_defect_mul τ (u t) k
  rw [mul_assoc, e1, mul_neg, norm_neg]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_unitBlend_le hu h0 h1 t)).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h0)

theorem tendsto_radiusBlend_absorb [PartialOrder A] [StarOrderedRing A] (hp : ∀ t, 0 ≤ u t)
    (hu : ∀ t, ‖u t‖ ≤ 1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (k : A)
    (h : Tendsto (fun t => u t * k - k) atTop (𝓝 0)) :
    Tendsto (fun x => radiusBlend u τ x * (1 - radiusBlend u τ x) * k)
      (cocompact (openCube 1)) (𝓝 0) := by
  refine tendsto_rhoDefect _ ‖k‖ (fun x => ?_) _ (tendsto_unitBlend_defect hu h0 h1 k h)
    fun x hx => ?_
  · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_one_sub_radiusBlend_le hp hu h0 h1 x)).trans (norm_radiusBlend_le hu h0 h1 x))
  · have hw : rhoWeight x = 1 := min_eq_left hx
    have e : radiusBlend u τ x = unitBlend u τ (rhoTime x) := by
      rw [radiusBlend, hw, Complex.ofReal_one, one_smul]
    rw [e]

end Bost.Asymptotic
