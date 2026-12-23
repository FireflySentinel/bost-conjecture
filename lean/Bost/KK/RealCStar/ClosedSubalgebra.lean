module

public import Bost.KK.RealCStar.Basic

@[expose] public noncomputable section

namespace Bost.KK.RealCStar

open Statement


theorem isUnit_add_one_of_bound {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (x : R) {c : ℝ} (hc : 0 ≤ c) (h : ‖algebraMap ℝ R c - x‖ ≤ c) :
    IsUnit (1 + x) := by
  have hc' : 0 < c + 1 := by positivity
  let z := (c+1)⁻¹ • (algebraMap ℝ R c - x)
  have hz : ‖z‖ < 1 := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc'.le),
      inv_mul_lt_iff₀ hc',mul_one]
    exact h.trans_lt (lt_add_one c)
  have hu := ((isUnit_iff_ne_zero.mpr hc'.ne').map (algebraMap ℝ R)).mul
    (isUnit_one_sub_of_norm_lt_one hz)
  rw [← Algebra.smul_def,smul_sub,← Algebra.algebraMap_eq_smul_one, map_add, map_one,
    show (c+1) • z = algebraMap ℝ R c - x from smul_inv_smul₀ hc'.ne' _] at hu
  rwa [show algebraMap ℝ R c + 1 - (algebraMap ℝ R c - x) = 1 + x by abel] at hu

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
  [NormedSpace 𝕜 A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]

variable [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A]
  [SMulCommClass ℝ A A] [StarModule ℝ A]
  (D : NonUnitalStarSubalgebra 𝕜 A)

local notation "U" => Unitization ℝ A

def unitSubalgebra : StarSubalgebra ℝ (U) where
  carrier := {x | x.snd ∈ D}
  algebraMap_mem' _ := D.zero_mem
  add_mem' hx hy := D.add_mem hx hy
  mul_mem' {x y} hx hy := by
    change x.snd ∈ D at hx
    change y.snd ∈ D at hy
    change (x*y).snd ∈ D
    rw [Unitization.snd_mul]
    let E := D.toSubmodule.restrictScalars ℝ
    exact D.add_mem (D.add_mem (E.smul_mem x.fst hy) (E.smul_mem y.fst hx)) (D.mul_mem hx hy)
  zero_mem' := D.zero_mem
  one_mem' := D.zero_mem
  star_mem' hx := D.star_mem' hx

omit [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] in
theorem unitSubalgebra_closed (hD : IsClosed (D : Set A)) :
    IsClosed (unitSubalgebra D : Set (U)) :=
  hD.preimage (Unitization.continuous_snd (𝕜 := ℝ) (A := A))

def embedUnit (x : D) : unitSubalgebra D := ⟨(x.val : U),x.property⟩

omit [StarModule 𝕜 A] in
theorem subalgebra_bound (hA : IsCStar 𝕜 A) (x : D) (hx : IsPos x.val) :
    ‖algebraMap ℝ (unitSubalgebra D) ‖(x.val : U)‖ - embedUnit D x‖ ≤ ‖(x.val : U)‖ :=
  ((isPos_iff_pos (isCStar_real hA)).mp hx).norm_sub_le
    (specReal_unitization (isCStar_real hA)) le_rfl

omit [StarModule 𝕜 A] in
theorem closed_isCStar (hD : IsClosed (D : Set A)) (hA : IsCStar 𝕜 A) : IsCStar 𝕜 D := by
  have : CompleteSpace (unitSubalgebra D) := (unitSubalgebra_closed D hD).completeSpace_coe
  apply isCStar_iff_quasi.mpr
  intro a
  let x := star a * a
  have h := subalgebra_bound D hA x (isPos_star_mul_self a.val)
  have hu := isUnit_add_one_of_bound (embedUnit D x) (norm_nonneg (x.val : U)) h
  let w : unitSubalgebra D := ↑hu.unit⁻¹
  refine ⟨⟨w.val.snd,w.property⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact snd_eq_of_one_add_inr_mul (x := x.val) (w := w.val)
      (congrArg Subtype.val hu.mul_val_inv)
  · exact snd_eq_of_mul_one_add_inr (x := x.val) (w := w.val)
      (congrArg Subtype.val hu.val_inv_mul)

omit [StarModule 𝕜 A] in
theorem closed_isPos (hD : IsClosed (D : Set A)) (hA : IsCStar 𝕜 A) (x : D)
    (hx : IsPos x.val) : IsPos x := by
  have : CompleteSpace (unitSubalgebra D) := (unitSubalgebra_closed D hD).completeSpace_coe
  have : ContinuousStar (unitSubalgebra D) := ⟨continuous_subtype_val.star.subtype_mk _⟩
  have hp := (isPos_iff_pos (isCStar_real hA)).mp hx
  have hx' : IsSelfAdjoint (embedUnit D x) := Subtype.ext hp.1
  have hb : ‖algebraMap ℝ (unitSubalgebra D) (‖(x.val : U)‖ + 1) - embedUnit D x‖ ≤
      ‖(x.val : U)‖ + 1 :=
    hp.norm_sub_le (specReal_unitization (isCStar_real hA)) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨s,hs,hss,-,-⟩ := exists_sqrt_of_norm_sub_le (R := ↥(unitSubalgebra D))
    (h := embedUnit D x) hx' (add_pos_of_nonneg_of_pos (norm_nonneg (x.val : U)) zero_lt_one) hb
  have he : s.val * s.val = (x.val : U) := congrArg Subtype.val hss
  have hfst : s.val.fst = 0 := by
    have hh := congrArg (fun y : U => y.fst) he
    simpa using hh
  have hsa : star s.val.snd = s.val.snd := congrArg (fun y : unitSubalgebra D => y.val.snd) hs
  refine ⟨⟨s.val.snd,s.property⟩,Subtype.ext ?_⟩
  change x.val = star s.val.snd * s.val.snd
  have hh := congrArg (fun y : U => y.snd) he
  simp only [Unitization.snd_mul,hfst,zero_smul,zero_add,Unitization.snd_inr] at hh
  rw [hsa,hh]

end Bost.KK.RealCStar
