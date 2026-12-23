module

public import Bost.Statement.IsCStar
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Complex.OperatorNorm

@[expose] public section

noncomputable section

namespace Bost.KK.RealCStar

open Statement NNReal Filter Topology Polynomial

section Rep

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

abbrev Dual (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] := R →L[ℝ] ℂ

instance instNormedAddCommGroupDual : NormedAddCommGroup (Dual R) := inferInstance

instance instNormedSpaceDual : NormedSpace ℂ (Dual R) := inferInstance

instance instCompleteSpaceDual : CompleteSpace (Dual R) := inferInstance

abbrev Op (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] := Dual R →L[ℂ] Dual R

instance instNormedRingOp : NormedRing (Op R) := ContinuousLinearMap.toNormedRing

instance instNormedAlgebraOp : NormedAlgebra ℂ (Op R) := ContinuousLinearMap.toNormedAlgebra

instance instCompleteSpaceOp : CompleteSpace (Op R) := inferInstance

theorem repAux_bound (a : R) (φ : Dual R) :
    ‖φ.comp ((ContinuousLinearMap.mul ℝ R).flip a)‖ ≤ ‖a‖ * ‖φ‖ := by
  calc ‖φ.comp ((ContinuousLinearMap.mul ℝ R).flip a)‖
      ≤ ‖φ‖ * ‖(ContinuousLinearMap.mul ℝ R).flip a‖ := φ.opNorm_comp_le _
    _ ≤ ‖φ‖ * ‖a‖ := by
      gcongr
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', mul_comm ‖a‖]
      exact norm_mul_le x a
    _ = ‖a‖ * ‖φ‖ := mul_comm _ _

def repAux (a : R) : Op R :=
  LinearMap.mkContinuous
    { toFun := fun φ => φ.comp ((ContinuousLinearMap.mul ℝ R).flip a)
      map_add' := fun _ _ => ContinuousLinearMap.add_comp _ _ _
      map_smul' := fun _ _ => ContinuousLinearMap.smul_comp _ _ _ }
    ‖a‖ (repAux_bound a)

theorem repAux_apply (a : R) (φ : Dual R) (x : R) : repAux a φ x = φ (x * a) := rfl

def rep : R →+* Op R where
  toFun := repAux
  map_one' := by ext φ x; simp [repAux_apply]
  map_mul' a b := by ext φ x; simp [repAux_apply, mul_assoc]
  map_zero' := by ext φ x; simp [repAux_apply]
  map_add' a b := by ext φ x; simp [repAux_apply, mul_add]

theorem rep_apply_apply (a : R) (φ : Dual R) (x : R) : rep a φ x = φ (x * a) := rfl

theorem rep_smul (r : ℝ) (a : R) : rep (r • a) = (r : ℂ) • rep a := by
  ext φ x
  rw [rep_apply_apply, mul_smul_comm, map_smul, smul_apply,
    smul_apply, rep_apply_apply, Complex.real_smul, smul_eq_mul]

theorem rep_algebraMap (r : ℝ) :
    rep (algebraMap ℝ R r) = algebraMap ℂ (Op R) (r : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, rep_smul, map_one, Algebra.algebraMap_eq_smul_one]

theorem norm_rep_le (a : R) : ‖rep a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (repAux_bound a)

variable [NormOneClass R]

theorem norm_rep (a : R) : ‖rep a‖ = ‖a‖ := by
  refine le_antisymm (norm_rep_le a) ?_
  obtain ⟨g, hg, hga⟩ := exists_dual_vector'' ℝ a
  let φ : Dual R := Complex.ofRealCLM.comp g
  have hφ : ‖φ‖ ≤ 1 := by
    calc ‖φ‖ ≤ ‖Complex.ofRealCLM‖ * ‖g‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by gcongr; exact Complex.ofRealCLM_norm.le
      _ = 1 := one_mul 1
  have h1 : rep a φ 1 = (‖a‖ : ℂ) := by
    simp [rep_apply_apply, φ, hga]
  calc ‖a‖ = ‖rep a φ 1‖ := by rw [h1]; simp
    _ ≤ ‖rep a φ‖ * ‖(1 : R)‖ := (rep a φ).le_opNorm 1
    _ ≤ ‖rep a‖ * ‖φ‖ * 1 := by rw [norm_one]; gcongr; exact (rep a).le_opNorm φ
    _ ≤ ‖rep a‖ * 1 * 1 := by gcongr
    _ = ‖rep a‖ := by ring

theorem nnnorm_rep (a : R) : ‖rep a‖₊ = ‖a‖₊ := NNReal.eq (norm_rep a)

theorem rep_one_ne_zero [Nontrivial R] : (rep (1 : R)) ≠ 0 := by
  intro h
  have := norm_rep (1 : R)
  rw [h, norm_zero, norm_one] at this
  exact zero_ne_one this

instance nontrivial_op [Nontrivial R] : Nontrivial (Op R) :=
  nontrivial_of_ne _ _ rep_one_ne_zero

instance nontrivial_dual [Nontrivial R] : Nontrivial (Dual R) := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (1 : R)
  refine nontrivial_of_ne (Complex.ofRealCLM.comp g) 0 fun h => ?_
  have := congrArg (fun f : Dual R => f 1) h
  simp [hg] at this

variable [StarRing R] [CStarRing R]

omit [NormedAlgebra ℝ R] [NormOneClass R] [CStarRing R] in
theorem isSelfAdjoint_mul_self {h : R} (hh : IsSelfAdjoint h) : IsSelfAdjoint (h * h) := by
  rw [← pow_two]
  exact hh.pow 2

theorem spectralRadius_rep {h : R} (hh : IsSelfAdjoint h) :
    spectralRadius ℂ (rep h) = ‖h‖₊ := by
  have hconst : Tendsto (fun _n : ℕ => (‖h‖₊ : ENNReal)) atTop _ := tendsto_const_nhds
  refine tendsto_nhds_unique_of_forall
    ((spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (rep h)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) hconst fun n ↦ ?_
  rw [Function.comp_apply, ← map_pow, nnnorm_rep, hh.nnnorm_pow_two_pow, ENNReal.coe_pow,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem exists_mem_spectrum_rep_norm_eq [Nontrivial R] {h : R} (hh : IsSelfAdjoint h) :
    ∃ z ∈ spectrum ℂ (rep h), ‖z‖ = ‖h‖ := by
  obtain ⟨z, hz, hz'⟩ := spectrum.exists_nnnorm_eq_spectralRadius (rep h)
  rw [spectralRadius_rep hh, ENNReal.coe_inj] at hz'
  exact ⟨z, hz, congrArg NNReal.toReal hz'⟩

variable (R) in
def SpecReal : Prop := ∀ h : R, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ (rep h), z.im = 0

omit [NormOneClass R] [CStarRing R] in
theorem specReal_of [StarModule ℝ R] (S : Set R)
    (hS : ∀ h : R, IsSelfAdjoint h → ∃ μ : ℝ, ∃ g ∈ S, IsSelfAdjoint g ∧
      h = algebraMap ℝ R μ + g)
    (hpoly : ∀ g ∈ S, ∀ s c : ℝ, s • (g * g) - c • g ∈ S)
    (hI : ∀ g ∈ S, IsSelfAdjoint g → ∀ c : ℝ, 0 < c → IsUnit (algebraMap ℝ R c + g * g)) :
    SpecReal R := by
  intro h hh z hz
  obtain ⟨μ, g0, hg0S, hg0sa, rfl⟩ := hS h hh
  rw [map_add, rep_algebraMap, ← spectrum.singleton_add_eq] at hz
  obtain ⟨x, hx, w, hw, rfl⟩ := hz
  rw [Set.mem_singleton_iff] at hx
  subst hx
  suffices hw0 : w.im = 0 by simpa using hw0
  by_contra ht
  set s := w.re
  set t := w.im
  let p : ℂ[X] := C (s : ℂ) * X ^ 2 - C ((s ^ 2 - t ^ 2 : ℝ) : ℂ) * X
  set β : ℝ := t * (s ^ 2 + t ^ 2) with hβdef
  have hβ : β ≠ 0 := by
    have : 0 < s ^ 2 + t ^ 2 := by positivity
    exact mul_ne_zero ht this.ne'
  set g : R := s • (g0 * g0) - (s ^ 2 - t ^ 2) • g0 with hgdef
  have hgS : g ∈ S := hpoly g0 hg0S s (s ^ 2 - t ^ 2)
  have hgsa : IsSelfAdjoint g :=
    (IsSelfAdjoint.smul (IsSelfAdjoint.all s) (isSelfAdjoint_mul_self hg0sa)).sub
      (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hg0sa)
  have hp : p.eval w = Complex.I * (β : ℂ) := by
    have hw' : w = (s : ℂ) + (t : ℂ) * Complex.I := (Complex.re_add_im w).symm
    rw [hw']
    apply Complex.ext <;> simp [p, hβdef, pow_two] <;> ring
  have hT : aeval (rep g0) p = rep g := by
    rw [hgdef, map_sub rep, rep_smul, rep_smul, map_mul]
    simp only [p, map_sub, map_mul, aeval_C, aeval_X, Algebra.smul_def, pow_two]
  have h1 : Complex.I * (β : ℂ) ∈ spectrum ℂ (rep g) := by
    rw [← hp, ← hT]
    exact spectrum.subset_polynomial_aeval (rep g0) p ⟨w, hw, rfl⟩
  have h2 : (Complex.I * (β : ℂ)) ^ 2 ∈ spectrum ℂ (rep g ^ 2) := by
    have := spectrum.subset_polynomial_aeval (rep g) (X ^ 2) ⟨_, h1, rfl⟩
    simpa using this
  have hu : IsUnit (rep (algebraMap ℝ R (β ^ 2) + g * g)) :=
    (hI g hgS hgsa (β ^ 2) (by positivity)).map rep
  apply spectrum.mem_iff.mp h2
  convert hu.neg using 1
  have hI2 : (Complex.I * (β : ℂ)) ^ 2 = -((β ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hI2, map_add, rep_algebraMap, map_mul, map_neg, pow_two]
  abel

section SpecReal

variable [StarModule ℝ R] [Nontrivial R] [CompleteSpace R] (hR : SpecReal R)
include hR

omit [NormOneClass R] [CStarRing R] [StarModule ℝ R] [Nontrivial R] [CompleteSpace R] in
theorem rep_mem_spectrum_eq_re {h : R} (hh : IsSelfAdjoint h) {z : ℂ}
    (hz : z ∈ spectrum ℂ (rep h)) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [hR h hh z hz])

omit [CStarRing R] [StarModule ℝ R] [CompleteSpace R] in
theorem rep_mem_spectrum_sq_nonneg {h : R} (hh : IsSelfAdjoint h) {z : ℂ}
    (hz : z ∈ spectrum ℂ (rep (h * h))) : z = (z.re : ℂ) ∧ 0 ≤ z.re := by
  rw [map_mul, ← pow_two, spectrum.map_pow] at hz
  obtain ⟨w, hw, hwz⟩ := hz
  simp only at hwz
  subst hwz
  have hw' := rep_mem_spectrum_eq_re hR hh hw
  rw [hw', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

theorem isUnit_of_isUnit_rep {h : R} (hh : IsSelfAdjoint h) (hu : IsUnit (rep h)) :
    IsUnit h := by
  have hmsa : IsSelfAdjoint (h * h) := isSelfAdjoint_mul_self hh
  have hmu : IsUnit (rep (h * h)) := by rw [map_mul]; exact hu.mul hu
  have h0 : (0 : ℂ) ∉ spectrum ℂ (rep (h * h)) := fun h0 => (spectrum.zero_mem_iff ℂ).mp h0 hmu
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (spectrum.isClosed (rep (h * h))).isOpen_compl 0 h0
  set M := ‖h * h‖ with hMdef
  have hM : 0 < M := by
    refine norm_pos_iff.mpr fun hm0 => ?_
    rw [hm0, map_zero] at hmu
    exact not_isUnit_zero hmu
  have hksa : IsSelfAdjoint (algebraMap ℝ R M - h * h) :=
    (IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all M)).sub hmsa
  obtain ⟨z, hz, hzn⟩ := exists_mem_spectrum_rep_norm_eq hksa
  have hrepk : rep (algebraMap ℝ R M - h * h) = algebraMap ℂ _ (M : ℂ) - rep (h * h) := by
    rw [map_sub, rep_algebraMap]
  rw [hrepk, ← spectrum.singleton_sub_eq] at hz
  obtain ⟨x, hx, w, hw, rfl⟩ := hz
  rw [Set.mem_singleton_iff] at hx
  subst hx
  obtain ⟨hwre, hw0⟩ := rep_mem_spectrum_sq_nonneg hR hh hw
  have hwM : ‖w‖ ≤ M := by
    have := spectrum.norm_le_norm_of_mem hw
    rwa [norm_rep] at this
  have hwε : ε ≤ ‖w‖ := by
    by_contra hlt
    exact hball (Metric.mem_ball.mpr (by simpa using lt_of_not_ge hlt)) hw
  simp only at hzn
  rw [hwre] at hwM hwε hzn
  rw [Complex.norm_real, Real.norm_of_nonneg hw0] at hwM hwε
  have hkn : ‖algebraMap ℝ R M - h * h‖ ≤ M - ε := by
    rw [← hzn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hsmall : ‖M⁻¹ • (algebraMap ℝ R M - h * h)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_lt_iff₀ hM]
    linarith
  have hmeq : h * h = algebraMap ℝ R M * (1 - M⁻¹ • (algebraMap ℝ R M - h * h)) := by
    rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hM.ne', one_smul,
      sub_sub_cancel]
  have hmU : IsUnit (h * h) := by
    rw [hmeq]
    exact ((isUnit_iff_ne_zero.mpr hM.ne').map _).mul (isUnit_one_sub_of_norm_lt_one hsmall)
  exact ((Commute.refl h).isUnit_mul_iff.mp hmU).1

theorem mem_spectrum_rep_iff {h : R} (hh : IsSelfAdjoint h) (t : ℝ) :
    (t : ℂ) ∈ spectrum ℂ (rep h) ↔ t ∈ spectrum ℝ h := by
  have hrep : rep (algebraMap ℝ R t - h) = algebraMap ℂ _ (t : ℂ) - rep h := by
    rw [map_sub, rep_algebraMap]
  rw [spectrum.mem_iff, spectrum.mem_iff, ← hrep, not_iff_not]
  exact ⟨fun hu => isUnit_of_isUnit_rep hR
    ((IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all t)).sub hh) hu, fun hu => hu.map rep⟩

theorem exists_mem_spectrum_abs_eq_norm {h : R} (hh : IsSelfAdjoint h) :
    ∃ t ∈ spectrum ℝ h, |t| = ‖h‖ := by
  obtain ⟨z, hz, hzn⟩ := exists_mem_spectrum_rep_norm_eq hh
  have hz' := rep_mem_spectrum_eq_re hR hh hz
  refine ⟨z.re, (mem_spectrum_rep_iff hR hh z.re).mp (hz' ▸ hz), ?_⟩
  rw [← hzn, hz', Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

theorem spectrum_mul_self_nonneg {h : R} (hh : IsSelfAdjoint h) {t : ℝ}
    (ht : t ∈ spectrum ℝ (h * h)) : 0 ≤ t := by
  have := rep_mem_spectrum_sq_nonneg hR hh ((mem_spectrum_rep_iff hR (isSelfAdjoint_mul_self hh) t).mpr ht)
  simpa using this.2

end SpecReal

end Rep

section Unitization

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] [CompleteSpace A]

local notation "Ã" => Unitization ℝ A

omit [CStarRing A] [CompleteSpace A] in
theorem isUnit_algebraMap_add_star_mul_self (hA : IsCStar ℝ A) {c : ℝ} (hc : 0 < c) (b : A) :
    IsUnit (algebraMap ℝ Ã c + ((star b * b : A) : Ã)) := by
  set d : A := (Real.sqrt c)⁻¹ • b
  have hu := hA d
  have hc' : IsUnit (algebraMap ℝ Ã c) := (isUnit_iff_ne_zero.mpr hc.ne').map _
  have key : algebraMap ℝ Ã c + ((star b * b : A) : Ã) =
      algebraMap ℝ Ã c * (1 + star (d : Ã) * (d : Ã)) := by
    have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    ext
    · simp
    · simp only [Unitization.snd_add, Unitization.algebraMap_eq_inl, Unitization.snd_inl,
        zero_add, Unitization.snd_mul, Unitization.fst_inl, Unitization.snd_one, smul_zero,
        Unitization.fst_add, Unitization.fst_one, Unitization.fst_mul, Unitization.fst_star,
        Unitization.fst_inr, mul_zero, add_zero, zero_smul, zero_mul,
        Unitization.snd_star, Unitization.snd_inr, d, star_smul, star_trivial, smul_mul_smul_comm,
        smul_smul]
      rw [← mul_inv, hs, mul_inv_cancel₀ hc.ne', one_smul]
  rw [key]
  exact hc'.mul hu

omit [CompleteSpace A] in
theorem specReal_unitization (hA : IsCStar ℝ A) : SpecReal Ã := by
  refine specReal_of (Set.range ((↑) : A → Ã)) (fun h hh => ?_) (fun g hg s c => ?_)
    (fun g hg hgsa c hc => ?_)
  · refine ⟨h.fst, h.snd, ⟨h.snd, rfl⟩, ?_, ?_⟩
    · have := congrArg (fun x : Ã => x.snd) hh
      simp only [Unitization.snd_star] at this
      rw [IsSelfAdjoint, ← Unitization.inr_star, this]
    · rw [Unitization.algebraMap_eq_inl, Unitization.inl_fst_add_inr_snd_eq]
  · obtain ⟨b, rfl⟩ := hg
    exact ⟨s • (b * b) - c • b, by simp [Unitization.inr_sub, Unitization.inr_smul,
      Unitization.inr_mul]⟩
  · obtain ⟨b, rfl⟩ := hg
    have hb : star b = b := by
      have := congrArg (fun x : Ã => x.snd) hgsa
      simpa using this
    have := isUnit_algebraMap_add_star_mul_self hA hc b
    rwa [hb, Unitization.inr_mul] at this

end Unitization

end Bost.KK.RealCStar
