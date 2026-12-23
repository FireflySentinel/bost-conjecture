module

public import Bost.KTheory.Homotopy
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public noncomputable section

open scoped unitInterval

namespace Bost.Criterion.Gamma

open Analytic KTheory

variable {R A : Type*} [NonUnitalCStarAlgebra R] [NonUnitalCStarAlgebra A]
  (f g : R →⋆ₙₐ[ℂ] A) (w : R →ₗ[ℂ] A)

structure CornerIsometry : Prop where
  star_mul (a b : R) : star (w a) * w b = f (star a * b)
  mul_star (a b : R) : w a * star (w b) = g (a * star b)
  target_mul (a b : R) : g a * w b = w (a * b)
  mul_source (a b : R) : w a * f b = w (a * b)
  source_mul (a b : R) : f a * w b = 0
  mul_target (a b : R) : w a * g b = 0
  source_target (a b : R) : f a * g b = 0
  square (a b : R) : w a * w b = 0

namespace CornerIsometry

variable {f g w} (h : CornerIsometry f g w)

include h

theorem norm_le (a : R) : ‖w a‖ ≤ ‖a‖ := by
  have hs : ‖w a‖ * ‖w a‖ ≤ ‖a‖ * ‖a‖ := by
    rw [← CStarRing.norm_star_mul_self, h.star_mul, ← CStarRing.norm_star_mul_self]
    exact NonUnitalStarAlgHom.norm_apply_le f _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hs

def rotation (c s : ℝ) (a : R) : A :=
  (c^2 : ℂ) • f a + ((s * c : ℝ) : ℂ) • (w a + star (w (star a))) + (s^2 : ℂ) • g a

omit h in
theorem rotation_add (c s : ℝ) (a b : R) :
    rotation (f := f) (g := g) (w := w) c s (a + b) =
      rotation (f := f) (g := g) (w := w) c s a + rotation (f := f) (g := g) (w := w) c s b := by
  simp only [rotation, map_add, star_add, smul_add]
  abel

omit h in
theorem rotation_smul (c s : ℝ) (z : ℂ) (a : R) :
    rotation (f := f) (g := g) (w := w) c s (z • a) =
      z • rotation (f := f) (g := g) (w := w) c s a := by
  simp only [rotation, map_smul, star_smul, star_star, smul_add, smul_comm z]

omit h in
theorem rotation_star (c s : ℝ) (a : R) :
    rotation (f := f) (g := g) (w := w) c s (star a) =
      star (rotation (f := f) (g := g) (w := w) c s a) := by
  simp only [rotation, star_add, star_smul, ← Complex.ofReal_pow, Complex.star_def,
    Complex.conj_ofReal, map_star, star_star]
  rw [add_comm (w (star a))]

theorem rotation_mul (c s : ℝ) (hcs : c^2 + s^2 = 1) (a b : R) :
    rotation (f := f) (g := g) (w := w) c s (a * b) =
      rotation (f := f) (g := g) (w := w) c s a * rotation (f := f) (g := g) (w := w) c s b := by
  have hfw (a b : R) : f a * star (w (star b)) = star (w (star (a * b))) := by
    refine star_injective ?_
    rw [StarMul.star_mul, star_star, star_star, ← map_star, h.mul_source, StarMul.star_mul]
  have hwf (a b : R) : star (w (star a)) * f b = 0 := by
    have := congrArg star (h.source_mul (star b) (star a))
    rwa [StarMul.star_mul, star_zero, ← map_star f, star_star] at this
  have hww (a b : R) : star (w (star a)) * w b = f (a * b) := by
    rw [h.star_mul, star_star]
  have hsw (a b : R) : star (w (star a)) * star (w (star b)) = 0 := by
    rw [← StarMul.star_mul, h.square, star_zero]
  have hwg (a b : R) : star (w (star a)) * g b = star (w (star (a * b))) := by
    have := congrArg star (h.target_mul (star b) (star a))
    rwa [StarMul.star_mul, ← map_star g, star_star, ← StarMul.star_mul] at this
  have hgf (a b : R) : g a * f b = 0 := by
    have := congrArg star (h.source_target (star b) (star a))
    rwa [StarMul.star_mul, star_zero, ← map_star g, ← map_star f, star_star, star_star] at this
  have hgs (a b : R) : g a * star (w (star b)) = 0 := by
    have := congrArg star (h.mul_target (star b) (star a))
    rwa [StarMul.star_mul, star_zero, ← map_star g, star_star] at this
  have hws (a b : R) : w a * star (w (star b)) = g (a * b) := by
    rw [h.mul_star, star_star]
  have hc : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hcs
  simp only [rotation, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  simp only [← map_mul, h.source_mul, hfw, h.source_target, h.mul_source, h.square, hws,
    h.mul_target, hwf, hww, hsw, hwg, hgf, h.target_mul, hgs, smul_zero, add_zero, zero_add]
  push_cast
  match_scalars <;> first
    | linear_combination -(c : ℂ)^2 * hc
    | linear_combination -(s : ℂ)^2 * hc
    | linear_combination -((s : ℂ) * c) * hc

def path (t : I) : R →⋆ₙₐ[ℂ] A where
  toFun := rotation (f := f) (g := g) (w := w) (Real.cos (Real.pi / 2 * t))
    (Real.sin (Real.pi / 2 * t))
  map_zero' := by
    have h0 := rotation_smul (f := f) (g := g) (w := w) (Real.cos (Real.pi / 2 * t))
      (Real.sin (Real.pi / 2 * t)) 0 0
    rwa [zero_smul, zero_smul] at h0
  map_add' := rotation_add _ _
  map_smul' := rotation_smul _ _
  map_mul' := h.rotation_mul _ _ (Real.cos_sq_add_sin_sq _)
  map_star' := rotation_star _ _

theorem continuous_path : Continuous fun z : I × R => h.path z.1 z.2 := by
  have hw : Continuous w :=
    AddMonoidHomClass.continuous_of_bound w 1 fun a => (h.norm_le a).trans (one_mul _).ge
  have hf : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 fun a =>
      (NonUnitalStarAlgHom.norm_apply_le f a).trans (one_mul _).ge
  have hg : Continuous g :=
    AddMonoidHomClass.continuous_of_bound g 1 fun a =>
      (NonUnitalStarAlgHom.norm_apply_le g a).trans (one_mul _).ge
  have ht : Continuous fun z : I × R => Real.pi / 2 * (z.1 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous fun z : I × R => ((Real.cos (Real.pi / 2 * z.1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp ht)
  have hs : Continuous fun z : I × R => ((Real.sin (Real.pi / 2 * z.1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp ht)
  change Continuous fun z : I × R => rotation (f := f) (g := g) (w := w)
    (Real.cos (Real.pi / 2 * z.1)) (Real.sin (Real.pi / 2 * z.1)) z.2
  simp only [rotation, Complex.ofReal_mul]
  exact (((hc.pow 2).smul (hf.comp continuous_snd)).add ((hs.mul hc).smul
    ((hw.comp continuous_snd).add (continuous_star.comp (hw.comp (continuous_star.comp
      continuous_snd)))))).add ((hs.pow 2).smul (hg.comp continuous_snd))

attribute [local irreducible] HomotopyGroup.commGroup in
omit h in
theorem comparisonMap_eq [BottData ℂ] [NeZero (BottData.d ℂ)] (h : CornerIsometry f g w)
    (hf : Continuous f.toNonUnitalAlgHom) (hg : Continuous g.toNonUnitalAlgHom) (j : ℤ) :
    nonUnitalKComparisonMap f.toNonUnitalAlgHom hf j =
      nonUnitalKComparisonMap g.toNonUnitalAlgHom hg j := by
  have h0 : (h.path 0).toNonUnitalAlgHom = f.toNonUnitalAlgHom := by
    refine NonUnitalAlgHom.ext fun a => ?_
    change rotation (f := f) (g := g) (w := w) (Real.cos (Real.pi / 2 * ((0 : I) : ℝ)))
      (Real.sin (Real.pi / 2 * ((0 : I) : ℝ))) a = f a
    simp [rotation]
  have h1 : (h.path 1).toNonUnitalAlgHom = g.toNonUnitalAlgHom := by
    refine NonUnitalAlgHom.ext fun a => ?_
    change rotation (f := f) (g := g) (w := w) (Real.cos (Real.pi / 2 * ((1 : I) : ℝ)))
      (Real.sin (Real.pi / 2 * ((1 : I) : ℝ))) a = g a
    simp [rotation]
  obtain ⟨H, hH, H0, H1⟩ : ∃ H : I → R →ₙₐ[ℂ] A, Continuous (fun z : I × R => H z.1 z.2) ∧
      H 0 = f.toNonUnitalAlgHom ∧ H 1 = g.toNonUnitalAlgHom :=
    ⟨fun t => (h.path t).toNonUnitalAlgHom, h.continuous_path, h0, h1⟩
  have hc (t : I) : Continuous (H t) := hH.comp (continuous_const.prodMk continuous_id)
  exact (nonUnitalKComparisonMap_congr j H0 (hc 0) hf).symm.trans
    ((nonUnitalKComparisonMap_homotopy H hH (hc 0) (hc 1) j).trans
      (nonUnitalKComparisonMap_congr j H1 (hc 1) hg))

end CornerIsometry

end Bost.Criterion.Gamma
