module

public import Bost.Amenable.CompletelyPositiveLifting
public import OAI.Analysis.WeakInfiniteness.States
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public noncomputable section

open Filter Topology TopologicalSpace OAI.WeakPureInfiniteness InnerProductSpace
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.Lifting

local instance limitMatrixRealModule {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : Type*} [Fintype n] :
    Module ℝ (CStarMatrix n n A) := Module.complexToReal _

section Functional

variable {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem positive_norm_sq_le (f : D →ₚ[ℂ] ℂ) (N : ℝ) (hN : ∀ x, ‖f x‖ ≤ N * ‖x‖) (hN0 : 0 ≤ N)
    (x : D) : ‖f x‖ ^ 2 ≤ N * (f (star x * x)).re := by
  let l := CStarAlgebra.approximateUnit D
  have hl := CStarAlgebra.increasingApproximateUnit D
  have : l.NeBot := hl.toIsApproximateUnit.neBot
  have hfc : Continuous f := by
    have h := (f.toLinearMap.mkContinuous N hN).continuous
    exact h
  have ht : Tendsto (fun u => ‖f (u * x)‖ ^ 2) l (𝓝 (‖f x‖ ^ 2)) :=
    (((hfc.tendsto x).comp (hl.tendsto_mul_right x)).norm).pow 2
  refine le_of_tendsto ht ?_
  filter_upwards [hl.eventually_norm, hl.eventually_star_eq] with u hu hus
  have hxx : 0 ≤ f (star x * x) := map_nonneg f (star_mul_self_nonneg x)
  have h := norm_inner_le_norm (𝕜 := ℂ) (f.toPreGNS (star u)) (f.toPreGNS x)
  rw [PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.preGNS_norm_def] at h
  simp only [PositiveLinearMap.ofPreGNS_toPreGNS, star_star] at h
  have huu : (f (u * star u)).re ≤ N := by
    refine (Complex.re_le_norm _).trans ((hN _).trans ?_)
    have h1 : ‖u * star u‖ ≤ 1 := by
      rw [CStarRing.norm_self_mul_star]
      nlinarith [norm_nonneg u]
    exact (mul_le_mul_of_nonneg_left h1 hN0).trans (mul_one N).le
  have hx0 : 0 ≤ (f (star x * x)).re := (Complex.nonneg_iff.mp hxx).1
  calc ‖f (u * x)‖ ^ 2 ≤ (√(f (u * star u)).re * √(f (star x * x)).re) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (√(f (u * star u)).re) ^ 2 * (f (star x * x)).re := by
        rw [mul_pow, Real.sq_sqrt hx0]
    _ ≤ N * (f (star x * x)).re := by
        refine mul_le_mul_of_nonneg_right ?_ hx0
        rcases le_total 0 (f (u * star u)).re with h0 | h0
        · rw [Real.sq_sqrt h0]
          exact huu
        · rw [Real.sqrt_eq_zero_of_nonpos h0]
          simpa using hN0

variable {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

theorem exists_positive_extension (g : Unitization ℂ D →⋆ₐ[ℂ] E) (hg : Function.Injective g)
    (f : D →ₚ[ℂ] ℂ) : ∃ F : E →ₚ[ℂ] ℂ, ∀ x : D, F (g (x : Unitization ℂ D)) = f x := by
  obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le f
  set fc : D →L[ℂ] ℂ := f.toLinearMap.mkContinuous C hC with hfc
  set N : ℝ := ‖fc‖ with hNdef
  have hN0 : 0 ≤ N := norm_nonneg _
  have hN (x : D) : ‖f x‖ ≤ N * ‖x‖ := fc.le_opNorm x
  rcases hN0.eq_or_lt with h0 | h0
  · refine ⟨0, fun x => ?_⟩
    have hx := hN x
    rw [← h0, zero_mul] at hx
    rw [norm_le_zero_iff.mp hx]
    rfl
  let fu : Unitization ℂ D →ₗ[ℂ] ℂ :=
    { toFun := fun z => f z.snd + z.fst * (N : ℂ)
      map_add' := fun a b => by
        rw [Unitization.snd_add, Unitization.fst_add, map_add]
        ring
      map_smul' := fun c a => by
        rw [Unitization.snd_smul, Unitization.fst_smul, map_smul, RingHom.id_apply]
        simp only [smul_eq_mul]
        ring }
  have hstar (x : D) : f (star x) = star (f x) := map_star f x
  let : PartialOrder (Unitization ℂ D) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing (Unitization ℂ D) := CStarAlgebra.spectralOrderedRing _
  have hfu (z : Unitization ℂ D) : 0 ≤ fu (star z * z) := by
    have he : fu (star z * z) = f (star z.snd * z.snd) + star z.fst * f z.snd +
        z.fst * star (f z.snd) + star z.fst * z.fst * (N : ℂ) := by
      change f (star z * z).snd + (star z * z).fst * (N : ℂ) = _
      rw [Unitization.snd_mul, Unitization.fst_mul, Unitization.fst_star, Unitization.snd_star,
        map_add, map_add, map_smul, map_smul, hstar]
      simp only [smul_eq_mul]
      ring
    have hcs := positive_norm_sq_le f N hN hN0 z.snd
    have hxx : 0 ≤ f (star z.snd * z.snd) := map_nonneg f (star_mul_self_nonneg _)
    set p := (f (star z.snd * z.snd)).re with hp
    have hp0 : 0 ≤ p := (Complex.nonneg_iff.mp hxx).1
    have hpe : f (star z.snd * z.snd) = (p : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp hxx).2.symm
    set w := star z.fst * f z.snd with hw
    have hw' : z.fst * star (f z.snd) = star w := by rw [hw, star_mul', star_star]
    have hsq : star z.fst * z.fst = ((‖z.fst‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    have hsum : fu (star z * z) = ((p + 2 * w.re + ‖z.fst‖ ^ 2 * N : ℝ) : ℂ) := by
      rw [he, hpe, hw', hsq, add_assoc (p : ℂ), Complex.star_def, Complex.add_conj]
      push_cast
      ring
    rw [hsum, Complex.zero_le_real]
    have hwn : |w.re| ≤ ‖z.fst‖ * ‖f z.snd‖ := by
      refine (Complex.abs_re_le_norm w).trans_eq ?_
      rw [hw, norm_mul, norm_star]
    have hmain : (‖z.fst‖ * ‖f z.snd‖) ^ 2 ≤ (‖z.fst‖ ^ 2 * N) * p := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have h2 : |w.re| ^ 2 ≤ (‖z.fst‖ ^ 2 * N) * p :=
      (pow_le_pow_left₀ (abs_nonneg _) hwn 2).trans hmain
    rw [sq_abs] at h2
    have hq : 0 ≤ ‖z.fst‖ ^ 2 * N := mul_nonneg (sq_nonneg _) hN0
    nlinarith [sq_nonneg (p - ‖z.fst‖ ^ 2 * N), abs_nonneg w.re]
  let fup : Unitization ℂ D →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ fu fun a ha => by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact hfu b
  have hfu1 : fup 1 = (N : ℂ) := by
    change f (1 : Unitization ℂ D).snd + (1 : Unitization ℂ D).fst * (N : ℂ) = _
    rw [Unitization.snd_one, Unitization.fst_one, map_zero, zero_add, one_mul]
  have hfun (z : Unitization ℂ D) : ‖fup z‖ ≤ N * ‖z‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (fup.toPreGNS 1) (fup.toPreGNS z)
    rw [PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.preGNS_norm_def,
      PositiveLinearMap.preGNS_norm_def] at h
    simp only [PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul, hfu1,
      Complex.ofReal_re] at h
    have hzz : (fup (star z * z)).re ≤ N * ‖z‖ ^ 2 := by
      have hle : star z * z ≤ algebraMap ℝ (Unitization ℂ D) (‖z‖ ^ 2) := by
        refine (IsSelfAdjoint.star_mul_self z).le_algebraMap_norm_self.trans_eq ?_
        rw [CStarRing.norm_star_mul_self, sq]
      have hm := OrderHomClass.mono fup hle
      have he : fup (algebraMap ℝ (Unitization ℂ D) (‖z‖ ^ 2)) = ((‖z‖ ^ 2 * N : ℝ) : ℂ) := by
        rw [IsScalarTower.algebraMap_apply ℝ ℂ (Unitization ℂ D), Algebra.algebraMap_eq_smul_one,
          map_smul, hfu1, smul_eq_mul, Complex.ofReal_mul]
        rfl
      rw [he] at hm
      refine (Complex.le_def.mp hm).1.trans_eq ?_
      rw [Complex.ofReal_re, mul_comm]
    have hr : √(fup (star z * z)).re ≤ √N * ‖z‖ := by
      refine (Real.sqrt_le_sqrt hzz).trans_eq ?_
      rw [Real.sqrt_mul hN0, Real.sqrt_sq (norm_nonneg z)]
    refine h.trans ((mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, Real.mul_self_sqrt hN0]
  let V : Submodule ℂ E := LinearMap.range (g.toAlgHom.toLinearMap)
  let e : Unitization ℂ D ≃ₗ[ℂ] V := LinearEquiv.ofInjective g.toAlgHom.toLinearMap hg
  have hgn (z : Unitization ℂ D) : ‖g z‖ = ‖z‖ := NonUnitalStarAlgHom.norm_map g hg z
  let F0 : V →L[ℂ] ℂ := (fu.comp e.symm.toLinearMap).mkContinuous N (fun v => by
    obtain ⟨z, rfl⟩ := e.surjective v
    change ‖fu (e.symm (e z))‖ ≤ N * ‖g z‖
    rw [e.symm_apply_apply, hgn]
    exact hfun z)
  have hF0 : ‖F0‖ ≤ N := LinearMap.mkContinuous_norm_le _ hN0 _
  obtain ⟨G, hG, hGn⟩ := exists_extension_norm_eq V F0
  have hGg (z : Unitization ℂ D) : G (g z) = fu z := by
    refine (hG (e z)).trans ?_
    change fu (e.symm (e z)) = fu z
    rw [e.symm_apply_apply]
  have hG1 : G 1 = (N : ℂ) := by
    rw [← map_one g, hGg]
    exact hfu1
  have : Nontrivial E := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    rw [h, map_zero] at hG1
    exact h0.ne (Complex.ofReal_eq_zero.mp hG1.symm).symm
  let sa : selfAdjoint E →L[ℝ] E :=
    ((selfAdjoint.submodule ℝ E).subtype).mkContinuous 1 (fun a => by simp)
  let h : selfAdjoint E →L[ℝ] ℝ :=
    N⁻¹ • (Complex.reCLM.comp ((G.restrictScalars ℝ).comp sa))
  have hha (a : selfAdjoint E) : h a = N⁻¹ * (G (a : E)).re := rfl
  have hhn : ‖h‖ ≤ 1 := by
    refine h.opNorm_le_bound zero_le_one fun a => ?_
    rw [hha, norm_mul, norm_inv, Real.norm_of_nonneg hN0, one_mul, inv_mul_le_iff₀ h0]
    refine (Complex.abs_re_le_norm _).trans ((G.le_opNorm _).trans ?_)
    exact mul_le_mul_of_nonneg_right (hGn.trans_le hF0) (norm_nonneg _)
  have hh1 : h 1 = 1 := by
    rw [hha]
    change N⁻¹ * (G 1).re = 1
    rw [hG1, Complex.ofReal_re, inv_mul_cancel₀ h0.ne']
  let Fc := positiveComplexification h hhn hh1
  let F : E →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ((N : ℂ) • Fc.toLinearMap) fun a ha => by
    exact mul_nonneg (Complex.zero_le_real.mpr hN0) (map_nonneg Fc ha)
  refine ⟨F, fun x => ?_⟩
  have hsa (y : D) (hy : IsSelfAdjoint y) : F (g (y : Unitization ℂ D)) = f y := by
    have hya : IsSelfAdjoint (g (y : Unitization ℂ D)) :=
      (hy.map (Unitization.inrNonUnitalStarAlgHom ℂ D)).map g
    have hFc : Fc (g (y : Unitization ℂ D)) =
        (h ⟨g (y : Unitization ℂ D), hya⟩ : ℂ) :=
      positiveComplexification_apply h hhn hh1 ⟨_, hya⟩
    change (N : ℂ) * Fc (g (y : Unitization ℂ D)) = f y
    have hGy : G (g (y : Unitization ℂ D)) = f y := by
      rw [hGg]
      change f y + 0 * (N : ℂ) = f y
      rw [zero_mul, add_zero]
    have him : (f y).im = 0 := by
      have h1 : star (f y) = f y := by rw [← hstar, hy.star_eq]
      have h2 := congrArg Complex.im h1
      rw [Complex.star_def, Complex.conj_im] at h2
      linarith
    rw [hFc, hha, hGy, ← Complex.ofReal_mul, mul_inv_cancel_left₀ h0.ne']
    exact Complex.ext rfl him.symm
  have h1 := hsa (realPart x : D) (realPart x).2
  have h2 := hsa (imaginaryPart x : D) (imaginaryPart x).2
  have hx := realPart_add_I_smul_imaginaryPart x
  have hxu : (x : Unitization ℂ D) = ((realPart x : D) : Unitization ℂ D) +
      Complex.I • ((imaginaryPart x : D) : Unitization ℂ D) := by
    rw [← Unitization.inr_smul, ← Unitization.inr_add, hx]
  rw [hxu, map_add, map_smul, map_add, map_smul, h1, h2, ← map_smul, ← map_add, hx]

end Functional

section Extension

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

def diagHom {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (k : ℕ) :
    D →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) D where
  toFun a := CStarMatrix.ofMatrix (Matrix.diagonal fun _ => a)
  map_zero' := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : Fin k => (0 : D)) i j = 0
    rw [Matrix.diagonal_zero]
    rfl
  map_add' a b := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : Fin k => a + b) i j =
      Matrix.diagonal (fun _ : Fin k => a) i j + Matrix.diagonal (fun _ : Fin k => b) i j
    rw [← Matrix.diagonal_add]
    rfl
  map_smul' c a := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : Fin k => c • a) i j =
      c • Matrix.diagonal (fun _ : Fin k => a) i j
    by_cases h : i = j <;> simp [h]
  map_mul' a b := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : Fin k => a * b) i j =
      (Matrix.diagonal (fun _ : Fin k => a) * Matrix.diagonal (fun _ : Fin k => b) :
        _root_.Matrix (Fin k) (Fin k) D) i j
    rw [Matrix.diagonal_mul_diagonal]
  map_star' a := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : Fin k => star a) i j =
      star (Matrix.diagonal (fun _ : Fin k => a) j i)
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]

theorem exists_approximate_extension (e : B →⋆ₙₐ[ℂ] A) (he : Function.Injective e) (k : ℕ)
    (α : B →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) (hα : CompletelyPositive α) (hαn : ‖α‖ ≤ 1)
    (S : Finset B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ, CompletelyPositive β ∧ ‖β‖ ≤ 1 ∧
      ∀ x ∈ S, ‖β (e x) - α x‖ < δ := by
  classical
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i₀⟩⟩
  · have hz (M : CStarMatrix (Fin k) (Fin k) ℂ) : M = 0 := CStarMatrix.ext fun i => isEmptyElim i
    refine ⟨0, ?_, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_, fun x _ => ?_⟩
    · intro n x hx
      refine le_of_eq (CStarMatrix.ext fun i j => ?_)
      exact (hz _).symm
    · rw [hz ((0 : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) a), norm_zero, one_mul]
      exact norm_nonneg a
    · rw [hz (_ - _), norm_zero]
      exact hδ
  let value (X : CStarMatrix (Fin k) (Fin k) B) : ℂ := ∑ i, ∑ j, α (X i j) i j
  let fl : CStarMatrix (Fin k) (Fin k) B →ₗ[ℂ] ℂ :=
    { toFun := value
      map_add' := fun X Y => by
        simp only [value, CStarMatrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        simp only [value, CStarMatrix.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  let f : CStarMatrix (Fin k) (Fin k) B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ fl fun X hX => by
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hα k X hX)
    have hentry (i j : Fin k) : α (X i j) = ∑ c, star (R c i) * R c j := by
      have h := congrArg (fun M : CStarMatrix (Fin k) (Fin k)
        (CStarMatrix (Fin k) (Fin k) ℂ) => M i j) hR
      rw [CStarMatrix.mul_apply] at h
      exact h
    have hv : value X = ∑ c, ∑ r, star (∑ i, R c i r i) * ∑ j, R c j r j := by
      have h1 (i j : Fin k) : α (X i j) i j = ∑ c, ∑ r, star (R c i r i) * R c j r j := by
        rw [hentry, matrix_sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [CStarMatrix.mul_apply]
        rfl
      have h2 : (∑ c, ∑ r, star (∑ i, R c i r i) * ∑ j, R c j r j) =
          ∑ c, ∑ r, ∑ i, ∑ j, star (R c i r i) * R c j r j :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by
          rw [star_sum, Finset.sum_mul_sum]
      simp only [value, h1, h2]
      symm
      calc (∑ c, ∑ r, ∑ i, ∑ j, star (R c i r i) * R c j r j)
          = ∑ c, ∑ i, ∑ r, ∑ j, star (R c i r i) * R c j r j :=
            Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ i, ∑ c, ∑ r, ∑ j, star (R c i r i) * R c j r j := Finset.sum_comm
        _ = ∑ i, ∑ c, ∑ j, ∑ r, star (R c i r i) * R c j r j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ c, ∑ r, star (R c i r i) * R c j r j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
    change 0 ≤ value X
    rw [hv]
    exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun r _ => star_mul_self_nonneg _
  let M := CStarMatrix (Fin k) (Fin k) (Unitization ℂ A)
  let inA : B →⋆ₙₐ[ℂ] Unitization ℂ A := (Unitization.inrNonUnitalStarAlgHom ℂ A).comp e
  let gm : CStarMatrix (Fin k) (Fin k) B →⋆ₙₐ[ℂ] M := CStarMatrix.mapₙₐ inA
  let g : Unitization ℂ (CStarMatrix (Fin k) (Fin k) B) →⋆ₐ[ℂ] M := Unitization.starLift gm
  have hgx (x : CStarMatrix (Fin k) (Fin k) B) : g x = gm x := by
    change algebraMap ℂ M (x : Unitization ℂ (CStarMatrix (Fin k) (Fin k) B)).fst +
      gm (x : Unitization ℂ (CStarMatrix (Fin k) (Fin k) B)).snd = gm x
    rw [Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add]
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun z hz => ?_
    have hz' : algebraMap ℂ M z.fst + gm z.snd = 0 := by
      rw [← hz]
      rfl
    have h0 : z.fst = 0 := by
      have h := congrArg (fun P : M => (P i₀ i₀).fst) hz'
      rw [Algebra.algebraMap_eq_smul_one, CStarMatrix.add_apply, CStarMatrix.smul_apply,
        CStarMatrix.one_apply_eq] at h
      have h1 : (gm z.snd i₀ i₀).fst = 0 := rfl
      have h2 : ((0 : M) i₀ i₀).fst = 0 := rfl
      rw [Unitization.fst_add, Unitization.fst_smul, Unitization.fst_one, h1, h2, add_zero,
        smul_eq_mul, mul_one] at h
      exact h
    have h1 : z.snd = 0 := by
      rw [h0, map_zero, zero_add] at hz'
      apply CStarMatrix.ext
      intro i j
      have h := congrArg (fun P : M => P i j) hz'
      exact he ((Unitization.inr_injective (R := ℂ) (h.trans (Unitization.inr_zero ℂ).symm)).trans
        (map_zero e).symm)
    exact Unitization.ext h0 h1
  obtain ⟨F, hF⟩ := exists_positive_extension g hg f
  have hFsingle (i j : Fin k) (x : B) :
      F (CStarMatrix.ofMatrix (Matrix.single i j (inA x))) = α x i j := by
    have h := hF (CStarMatrix.ofMatrix (Matrix.single i j x))
    rw [hgx] at h
    have hm : gm (CStarMatrix.ofMatrix (Matrix.single i j x)) =
        CStarMatrix.ofMatrix (Matrix.single i j (inA x)) := by
      apply CStarMatrix.ext
      intro p q
      change inA (Matrix.single i j x p q) = Matrix.single i j (inA x) p q
      by_cases hc : i = p ∧ j = q <;> simp [hc]
    rw [hm] at h
    refine h.trans ?_
    change (∑ p, ∑ q, α (Matrix.single i j x p q) p q) = α x i j
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [Matrix.single_apply_same]
    · intro q _ hq
      rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hq), map_zero]
      rfl
    · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Matrix.single_apply_of_row_ne (Ne.symm hp), map_zero]
      rfl
    · simp
  have hunit : ∀ᶠ u in CStarAlgebra.approximateUnit B,
      IsSelfAdjoint u ∧ ‖u‖ ≤ 1 ∧ ∀ x ∈ S, ‖α (u * x * u) - α x‖ < δ := by
    have hl := CStarAlgebra.increasingApproximateUnit B
    have hS : ∀ᶠ u in CStarAlgebra.approximateUnit B, ∀ x ∈ S, ‖α (u * x * u) - α x‖ < δ := by
      rw [eventually_all_finset]
      intro x _
      have h1 : Tendsto (fun u => u * x * u - x) (CStarAlgebra.approximateUnit B) (𝓝 0) := by
        have h2 : Tendsto (fun u : B => u * (x * u - x)) (CStarAlgebra.approximateUnit B)
            (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun u => ‖x * u - x‖) ?_ ?_
          · filter_upwards [hl.eventually_norm] with u hu
            exact (norm_mul_le _ _).trans
              ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (one_mul _).le)
          · exact tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_left x)
        have h3 := h2.add (tendsto_sub_nhds_zero_iff.mpr (hl.tendsto_mul_right x))
        rw [add_zero] at h3
        refine h3.congr fun u => ?_
        rw [mul_sub, mul_assoc]
        abel
      have h4 := (α.continuous.tendsto 0).comp h1
      rw [map_zero] at h4
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp h4).eventually_lt_const hδ] with u hu
      simpa only [Function.comp_apply, map_sub] using hu
    filter_upwards [hl.eventually_star_eq, hl.eventually_norm, hS] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have : (CStarAlgebra.approximateUnit B).NeBot :=
    (CStarAlgebra.increasingApproximateUnit B).toIsApproximateUnit.neBot
  obtain ⟨u, husa, hun, huS⟩ := hunit.exists
  set v : Unitization ℂ A := inA u with hv
  have hvs : star v = v := by rw [hv, ← map_star, husa.star_eq]
  let π := F.gnsStarAlgHom
  let ξ : F.GNS := (F.toPreGNS 1 : F.GNS)
  have hcoef (x : M) : inner ℂ ξ (π x ξ) = F x := by
    change inner ℂ ξ (F.gnsNonUnitalStarAlgHom x (F.toPreGNS 1 : F.GNS)) = F x
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, UniformSpace.Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def]
    simp
  have hsw (x y : M) : inner ℂ (π x ξ) (π y ξ) = F (star x * y) := by
    rw [← hcoef, map_mul, map_star]
    exact (ContinuousLinearMap.adjoint_inner_right (π x) ξ (π y ξ)).symm
  let s (j : Fin k) : M := CStarMatrix.ofMatrix (Matrix.single i₀ j v)
  let w (j : Fin k) : F.GNS := π (s j) ξ
  let d : Unitization ℂ A →⋆ₙₐ[ℂ] M := diagHom k
  have hsds (i j : Fin k) (a : Unitization ℂ A) :
      star (s i) * (d a * s j) = CStarMatrix.ofMatrix (Matrix.single i j (v * a * v)) := by
    have h1 : star (s i) = CStarMatrix.ofMatrix (Matrix.single i i₀ v) := by
      change CStarMatrix.ofMatrix (Matrix.conjTranspose (Matrix.single i₀ i v)) = _
      rw [Matrix.conjTranspose_single, hvs]
    rw [h1, ← mul_assoc]
    change CStarMatrix.ofMatrix (Matrix.single i i₀ v * Matrix.diagonal (fun _ : Fin k => a) *
      Matrix.single i₀ j v) = _
    rw [Matrix.single_mul_mul_single, Matrix.diagonal_apply_eq]
  have hval (i j : Fin k) (a : Unitization ℂ A) :
      inner ℂ (w i) (π (d a) (w j)) = F (CStarMatrix.ofMatrix (Matrix.single i j (v * a * v))) := by
    have h1 : π (d a) (w j) = π (d a * s j) ξ := by
      rw [map_mul]
      rfl
    rw [h1, hsw, hsds]
  let entry (a : A) : CStarMatrix (Fin k) (Fin k) ℂ :=
    CStarMatrix.ofMatrix fun i j => inner ℂ (w i) (π (d a) (w j))
  let V : EuclideanSpace ℂ (Fin k) →L[ℂ] F.GNS :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c => ∑ i, c i • w i
        map_add' := fun a b => by
          simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hVs (i : Fin k) : V (EuclideanSpace.single i 1) = w i := by
    change ∑ j, (EuclideanSpace.single i (1 : ℂ)) j • w j = w i
    simp [PiLp.single_apply]
  let Φ : CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) :=
    (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k) (A := ℂ)).symm.trans Matrix.toEuclideanCLM
  have hΦn (N : CStarMatrix (Fin k) (Fin k) ℂ) : ‖Φ N‖ = ‖N‖ :=
    NonUnitalStarAlgHom.norm_map Φ Φ.injective N
  have hΦ (N : CStarMatrix (Fin k) (Fin k) ℂ) (T : F.GNS →L[ℂ] F.GNS)
      (hN : ∀ i j, N i j = inner ℂ (w i) (T (w j))) : Φ N = V.adjoint.comp (T.comp V) := by
    refine ContinuousLinearMap.coe_injective ((PiLp.basisFun 2 ℂ (Fin k)).ext fun j => ?_)
    rw [PiLp.basisFun_apply]
    apply PiLp.ext
    intro i
    change (Φ N (EuclideanSpace.single j 1)) i = (V.adjoint (T (V (EuclideanSpace.single j 1)))) i
    have h1 (z : EuclideanSpace ℂ (Fin k)) : z i = inner ℂ (EuclideanSpace.single i 1) z := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [h1 (V.adjoint _), ContinuousLinearMap.adjoint_inner_right, hVs, hVs, ← hN]
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm N)
      (EuclideanSpace.single j 1)) i = N i j
    have h2 := congrArg (fun z : Fin k → ℂ => z i)
      (Matrix.ofLp_toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm N)
        (EuclideanSpace.single j 1))
    refine h2.trans ?_
    simp [Matrix.mulVec, dotProduct, PiLp.single_apply]
  have huu : ‖α (u * u)‖ ≤ 1 := by
    refine (α.le_opNorm _).trans ?_
    refine (mul_le_mul hαn ?_ (norm_nonneg _) zero_le_one).trans (one_mul _).le
    exact (norm_mul_le _ _).trans
      ((mul_le_mul hun hun (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have hgram (i j : Fin k) : α (u * u) i j = inner ℂ (w i) (w j) := by
    have h1 : inner ℂ (w i) (w j) = F (star (s i) * s j) := hsw _ _
    have h2 : star (s i) * s j = CStarMatrix.ofMatrix (Matrix.single i j (inA (u * u))) := by
      have h3 : star (s i) = CStarMatrix.ofMatrix (Matrix.single i i₀ v) := by
        change CStarMatrix.ofMatrix (Matrix.conjTranspose (Matrix.single i₀ i v)) = _
        rw [Matrix.conjTranspose_single, hvs]
      rw [h3, map_mul inA, ← hv]
      change CStarMatrix.ofMatrix (Matrix.single i i₀ v * Matrix.single i₀ j v) = _
      rw [Matrix.single_mul_single_same]
    rw [h1, h2, hFsingle]
  have hVV : ‖V‖ * ‖V‖ ≤ 1 := by
    have h1 : Φ (α (u * u)) = V.adjoint.comp ((ContinuousLinearMap.id ℂ F.GNS).comp V) :=
      hΦ _ _ fun i j => hgram i j
    rw [ContinuousLinearMap.id_comp] at h1
    rw [← ContinuousLinearMap.norm_adjoint_comp_self, ← h1, hΦn]
    exact huu
  have hentry (a : A) : ‖entry a‖ ≤ ‖a‖ := by
    have h1 : Φ (entry a) = V.adjoint.comp ((π (d a)).comp V) := hΦ _ _ fun _ _ => rfl
    rw [← hΦn, h1]
    have hπ : ‖π (d a)‖ ≤ ‖a‖ :=
      (NonUnitalStarAlgHom.norm_apply_le π _).trans
        ((NonUnitalStarAlgHom.norm_apply_le d _).trans_eq (Unitization.norm_inr a))
    calc ‖V.adjoint.comp ((π (d a)).comp V)‖ ≤ ‖V.adjoint‖ * (‖π (d a)‖ * ‖V‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖π (d a)‖ * (‖V‖ * ‖V‖) := by
          rw [LinearIsometryEquiv.norm_map]
          ring
      _ ≤ ‖a‖ * 1 := mul_le_mul hπ hVV (mul_self_nonneg ‖V‖) (norm_nonneg a)
      _ = ‖a‖ := mul_one _
  let βl : A →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
    { toFun := entry
      map_add' := fun a b => by
        apply CStarMatrix.ext
        intro i j
        change inner ℂ (w i) (π (d ((a + b : A) : Unitization ℂ A)) (w j)) =
          inner ℂ (w i) (π (d a) (w j)) + inner ℂ (w i) (π (d b) (w j))
        rw [Unitization.inr_add, map_add, map_add, add_apply, inner_add_right]
      map_smul' := fun c a => by
        apply CStarMatrix.ext
        intro i j
        change inner ℂ (w i) (π (d ((c • a : A) : Unitization ℂ A)) (w j)) =
          c * inner ℂ (w i) (π (d a) (w j))
        rw [Unitization.inr_smul, map_smul, map_smul, smul_apply,
          inner_smul_right] }
  have hβn (a : A) : ‖βl a‖ ≤ 1 * ‖a‖ := (hentry a).trans (one_mul _).ge
  let β := βl.mkContinuous 1 hβn
  refine ⟨β, ?_, βl.mkContinuous_norm_le zero_le_one hβn, fun x hx => ?_⟩
  · intro n X hX
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
    let z (c a : Fin n) (i : Fin k) : F.GNS := π (d (Y c a)) (w i)
    let W : Submodule ℂ F.GNS :=
      Submodule.span ℂ (Set.range fun p : Fin n × Fin n × Fin k => z p.1 p.2.1 p.2.2)
    have : FiniteDimensional ℂ W :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hz (c a : Fin n) (i : Fin k) : z c a i ∈ W := Submodule.subset_span ⟨(c, a, i), rfl⟩
    let b := stdOrthonormalBasis ℂ W
    let Z (p : Fin n × Fin (Module.finrank ℂ W)) (a : Fin n) : CStarMatrix (Fin k) (Fin k) ℂ :=
      CStarMatrix.ofMatrix fun r i => if r = i₀ then inner ℂ (b p.2 : F.GNS) (z p.1 a i) else 0
    have heq : (CStarMatrix.ofMatrix fun a c => β (X a c)) =
        CStarMatrix.ofMatrix fun a c => ∑ p, star (Z p a) * Z p c := by
      apply CStarMatrix.ext
      intro a c
      apply CStarMatrix.ext
      intro i j
      change inner ℂ (w i) (π (d (X a c)) (w j)) = (∑ p, star (Z p a) * Z p c) i j
      have hXac : (X a c : Unitization ℂ A) =
          ∑ t, star (Y t a : Unitization ℂ A) * (Y t c : Unitization ℂ A) := by
        have h1 : X a c = ∑ t, star (Y t a) * Y t c := by
          rw [hY, CStarMatrix.mul_apply]
          rfl
        rw [h1]
        change Unitization.inrNonUnitalStarAlgHom ℂ A (∑ t, star (Y t a) * Y t c) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, map_star]
        rfl
      have hl : inner ℂ (w i) (π (d (X a c)) (w j)) = ∑ t, inner ℂ (z t a i) (z t c j) := by
        rw [hXac, map_sum d, map_sum π, sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul d, map_mul π, map_star d, map_star π]
        exact ContinuousLinearMap.adjoint_inner_right _ _ _
      rw [hl, matrix_sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hs := b.sum_inner_mul_inner ⟨z t a i, hz t a i⟩ ⟨z t c j, hz t c j⟩
      simp only [Submodule.coe_inner] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single i₀]
      · change _ = star (if i₀ = i₀ then inner ℂ (b l : F.GNS) (z t a i) else 0) *
          (if i₀ = i₀ then inner ℂ (b l : F.GNS) (z t c j) else 0)
        simp only [ite_true]
        rw [Complex.star_def, inner_conj_symm]
      · intro r _ hr
        change star (if r = i₀ then inner ℂ (b l : F.GNS) (z t a i) else 0) *
          (if r = i₀ then inner ℂ (b l : F.GNS) (z t c j) else 0) = 0
        simp [hr]
      · simp
    rw [heq]
    exact matrix_gram_nonneg Z
  · have h1 : β (e x) = α (u * x * u) := by
      apply CStarMatrix.ext
      intro i j
      change inner ℂ (w i) (π (d (e x : Unitization ℂ A)) (w j)) = α (u * x * u) i j
      rw [hval]
      have h2 : v * (e x : Unitization ℂ A) * v = inA (u * x * u) := by
        rw [map_mul inA, map_mul inA, ← hv]
        rfl
      rw [h2, hFsingle]
    rw [h1]
    exact huS x hx

end Extension

section Limit

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem nuclear_of_approximating
    (h : ∀ (S : Finset A) (ε : ℝ), 0 < ε → ∃ (B : Type*) (_ : NonUnitalCStarAlgebra B)
      (_ : PartialOrder B) (_ : StarOrderedRing B) (e : B →⋆ₙₐ[ℂ] A), Function.Injective e ∧
      Nuclear B ∧ ∀ a ∈ S, ∃ x, ‖e x - a‖ < ε) : Nuclear A := by
  classical
  intro S ε hε
  obtain ⟨B, _, _, _, e, he, hB, happ⟩ := h S (ε / 4) (by positivity)
  choose! x hx using happ
  obtain ⟨k, hk, α, β, hα, hβ, hαn, hβn, hap⟩ := hB (S.image x) (ε / 8) (by positivity)
  obtain ⟨α', hα', hα'n, hα'S⟩ := exists_approximate_extension e he k α hα hαn (S.image x)
    (δ := ε / 8) (by positivity)
  let eL : B →L[ℂ] A := LinearMap.mkContinuous (e : B →ₗ[ℂ] A) 1 fun b => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le e b
  have heL : CompletelyPositive eL := completelyPositive_of_starHom e eL fun _ => rfl
  have heLn (b : B) : ‖eL b‖ ≤ ‖b‖ := NonUnitalStarAlgHom.norm_apply_le e b
  have hβb (m : CStarMatrix (Fin k) (Fin k) ℂ) : ‖β m‖ ≤ ‖m‖ :=
    (β.le_opNorm m).trans ((mul_le_mul_of_nonneg_right hβn (norm_nonneg m)).trans (one_mul _).le)
  have hα'b (a : A) : ‖α' a‖ ≤ ‖a‖ :=
    (α'.le_opNorm a).trans ((mul_le_mul_of_nonneg_right hα'n (norm_nonneg a)).trans (one_mul _).le)
  refine ⟨k, hk, α', eL.comp β, hα', completelyPositive_comp heL hβ, hα'n, ?_, fun a ha => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m => ?_
    rw [one_mul]
    exact (heLn _).trans (hβb m)
  have h1 : ‖e (x a) - a‖ < ε / 4 := hx a ha
  have h2 : ‖β (α (x a)) - x a‖ < ε / 8 := hap _ (Finset.mem_image_of_mem x ha)
  have h3 : ‖α' (e (x a)) - α (x a)‖ < ε / 8 := hα'S _ (Finset.mem_image_of_mem x ha)
  have hd : eL (β (α' a)) - a = eL (β (α' (a - e (x a)))) + eL (β (α' (e (x a)) - α (x a))) +
      eL (β (α (x a)) - x a) + (e (x a) - a) := by
    have hex : eL (x a) = e (x a) := rfl
    simp only [map_sub, hex]
    abel
  have h4 : ‖eL (β (α' (a - e (x a))))‖ ≤ ‖e (x a) - a‖ :=
    (heLn _).trans ((hβb _).trans ((hα'b _).trans_eq (norm_sub_rev _ _)))
  have h5 : ‖eL (β (α' (e (x a)) - α (x a)))‖ ≤ ‖α' (e (x a)) - α (x a)‖ :=
    (heLn _).trans (hβb _)
  have h6 := heLn (β (α (x a)) - x a)
  change ‖eL (β (α' a)) - a‖ < ε
  rw [hd]
  have h7 := norm_add_le (eL (β (α' (a - e (x a)))) + eL (β (α' (e (x a)) - α (x a))) +
    eL (β (α (x a)) - x a)) (e (x a) - a)
  have h8 := norm_add₃_le (a := eL (β (α' (a - e (x a))))) (b := eL (β (α' (e (x a)) - α (x a))))
    (c := eL (β (α (x a)) - x a))
  linarith

theorem exists_completelyPositive_section {F : Type*} [NonUnitalCStarAlgebra F] [PartialOrder F]
    [StarOrderedRing F] [SeparableSpace A] (hA : Nuclear A) (q : F →⋆ₙₐ[ℂ] A)
    (hq : Function.Surjective q) :
    ∃ σ : A →L[ℂ] F, CompletelyPositive σ ∧ ‖σ‖ ≤ 1 ∧ ∀ a, q (σ a) = a :=
  exists_completelyPositive_lift hA q hq (ContinuousLinearMap.id ℂ A) (fun _ _ hx => hx)
    ContinuousLinearMap.norm_id_le

end Limit

end Bost.Amenable.HigsonKasparov.Lifting
