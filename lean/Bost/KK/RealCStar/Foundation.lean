module

public import Bost.Statement.IsCStar
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

noncomputable section

namespace Bost.KK.RealCStar

open Statement

section Defs

variable {B : Type*} [NonUnitalRing B] [StarRing B]

def IsPos (a : B) : Prop := ∃ c : B, a = star c * c

theorem isPos_star_mul_self (c : B) : IsPos (star c * c) := ⟨c, rfl⟩

end Defs

section Quasi

variable {S : Type*} [CommRing S] {B : Type*} [NonUnitalRing B] [Module S B]
  [IsScalarTower S B B] [SMulCommClass S B B]

omit [IsScalarTower S B B] [SMulCommClass S B B] in
theorem fst_eq_one_of_one_add_inr_mul {x : B} {w : Unitization S B}
    (h : (1 + (x : Unitization S B)) * w = 1) : w.fst = 1 := by
  have h1 := congrArg (fun z : Unitization S B => z.fst) h
  simpa only [Unitization.fst_mul, Unitization.fst_add, Unitization.fst_one, Unitization.fst_inr,
    add_zero, one_mul] using h1

omit [IsScalarTower S B B] [SMulCommClass S B B] in
theorem snd_eq_of_one_add_inr_mul {x : B} {w : Unitization S B}
    (h : (1 + (x : Unitization S B)) * w = 1) : w.snd + x + x * w.snd = 0 := by
  have h1 := fst_eq_one_of_one_add_inr_mul h
  have h2 := congrArg (fun z : Unitization S B => z.snd) h
  simpa only [Unitization.snd_mul, Unitization.fst_add, Unitization.fst_one, Unitization.fst_inr,
    Unitization.snd_add, Unitization.snd_one, Unitization.snd_inr, add_zero, zero_add, one_smul,
    h1] using h2

omit [IsScalarTower S B B] [SMulCommClass S B B] in
theorem snd_eq_of_mul_one_add_inr {x : B} {w : Unitization S B}
    (h : w * (1 + (x : Unitization S B)) = 1) : x + w.snd + w.snd * x = 0 := by
  have h1 : w.fst = 1 := by
    have := congrArg (fun z : Unitization S B => z.fst) h
    simpa only [Unitization.fst_mul, Unitization.fst_add, Unitization.fst_one,
      Unitization.fst_inr, add_zero, mul_one] using this
  have h2 := congrArg (fun z : Unitization S B => z.snd) h
  simpa only [Unitization.snd_mul, Unitization.fst_add, Unitization.fst_one, Unitization.fst_inr,
    Unitization.snd_add, Unitization.snd_one, Unitization.snd_inr, add_zero, zero_add, one_smul,
    h1] using h2

omit [IsScalarTower S B B] [SMulCommClass S B B] in
theorem one_add_inr_mul_one_add_inr {x y : B} (h : y + x + x * y = 0) :
    (1 + (x : Unitization S B)) * (1 + (y : Unitization S B)) = 1 := by
  ext
  · simp
  · simpa only [Unitization.snd_mul, Unitization.fst_add, Unitization.fst_one,
      Unitization.fst_inr, Unitization.snd_add, Unitization.snd_one, Unitization.snd_inr,
      add_zero, zero_add, one_smul] using h

theorem isUnit_one_add_inr_iff (x : B) :
    IsUnit (1 + (x : Unitization S B)) ↔ ∃ y : B, y + x + x * y = 0 ∧ x + y + y * x = 0 := by
  constructor
  · intro hu
    refine ⟨(↑hu.unit⁻¹ : Unitization S B).snd, snd_eq_of_one_add_inr_mul ?_,
      snd_eq_of_mul_one_add_inr ?_⟩
    · exact hu.mul_val_inv
    · exact hu.val_inv_mul
  · rintro ⟨y, h1, h2⟩
    exact ⟨⟨1 + (x : Unitization S B), 1 + (y : Unitization S B),
      one_add_inr_mul_one_add_inr h1, one_add_inr_mul_one_add_inr h2⟩, rfl⟩

end Quasi

section Field

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]

omit [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B] in
theorem isCStar_iff_quasi : IsCStar 𝕜 B ↔ ∀ a : B, ∃ y : B,
    y + star a * a + star a * a * y = 0 ∧ star a * a + y + y * (star a * a) = 0 := by
  simp only [IsCStar, ← Unitization.inr_star, ← Unitization.inr_mul, isUnit_one_add_inr_iff]

omit [StarModule 𝕜 B] in
theorem isUnit_one_add_inr_continuousMap {J : Type*} [TopologicalSpace J] [CompactSpace J]
    (f : C(J, B)) (hf : ∀ s, IsUnit (1 + ((f s : B) : Unitization 𝕜 B))) :
    IsUnit (1 + ((f : C(J, B)) : Unitization 𝕜 C(J, B))) := by
  rw [isUnit_one_add_inr_iff]
  set w : J → Unitization 𝕜 B := fun s => Ring.inverse (1 + ((f s : B) : Unitization 𝕜 B))
  have hg : Continuous fun s => 1 + ((f s : B) : Unitization 𝕜 B) :=
    continuous_const.add (Unitization.continuous_inr.comp f.continuous)
  have hw : Continuous w := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have h1 := NormedRing.inverse_continuousAt (hf s).unit
    rw [(hf s).unit_spec] at h1
    exact ContinuousAt.comp_of_eq h1 hg.continuousAt rfl
  refine ⟨⟨fun s => (w s).snd, Unitization.continuous_snd.comp hw⟩, ?_, ?_⟩
  · ext s
    exact snd_eq_of_one_add_inr_mul (Ring.mul_inverse_cancel _ (hf s))
  · ext s
    exact snd_eq_of_mul_one_add_inr (Ring.inverse_mul_cancel _ (hf s))

omit [StarModule 𝕜 B] in
theorem isCStar_continuousMap (J : Type*) [TopologicalSpace J] [CompactSpace J]
    (h : IsCStar 𝕜 B) : IsCStar 𝕜 C(J, B) := by
  intro f
  rw [← Unitization.inr_star, ← Unitization.inr_mul]
  refine isUnit_one_add_inr_continuousMap (star f * f) fun s => ?_
  have := h (f s)
  rwa [← Unitization.inr_star, ← Unitization.inr_mul] at this

omit [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B] in
theorem isCStar_real [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [StarModule ℝ B] (h : IsCStar 𝕜 B) : IsCStar ℝ B :=
  isCStar_iff_quasi.2 (isCStar_iff_quasi.1 h)

omit [CStarRing B] [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem starModule_real [Module ℝ B] [IsScalarTower ℝ 𝕜 B] : StarModule ℝ B :=
  ⟨fun r x => by
    rw [star_trivial r, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜) r (star x), star_smul]
    congr 1
    exact RCLike.conj_ofReal r⟩

end Field

end Bost.KK.RealCStar
