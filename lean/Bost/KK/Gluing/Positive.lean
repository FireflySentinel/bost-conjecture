module

public import Bost.KK.RealCStar.Abs

@[expose] public noncomputable section

namespace Bost.KK.RealCStar

open Statement

variable {𝕜 : Type} [RCLike 𝕜] {A : Type*} [NonUnitalNormedRing A] [StarRing A]
  [CStarRing A] [CompleteSpace A]

theorem IsPos.exists_root_real [NormedSpace ℝ A] [StarModule ℝ A] [IsScalarTower ℝ A A]
    [SMulCommClass ℝ A A] (hA : IsCStar ℝ A) {a : A} (ha : IsPos a) :
    ∃ s : A, IsPos s ∧ s * s = a := by
  obtain ⟨s,hs,hss,-⟩ := ((isPos_iff_pos hA).mp ha).sqrt (specReal_unitization hA)
  have hfst : s.fst = 0 := by
    have := congrArg (fun x : Unitization ℝ A => x.fst) hss
    simpa using this
  have hs' : s = (s.snd : Unitization ℝ A) := by ext <;> simp [hfst]
  refine ⟨s.snd, ?_, ?_⟩
  · rw [isPos_iff_pos hA, ← hs']
    exact hs
  apply Unitization.inr_injective (R := ℝ)
  rw [Unitization.inr_mul, ← hs']
  exact hss

variable [NormedSpace 𝕜 A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

theorem IsPos.exists_root (hA : IsCStar 𝕜 A) {a : A} (ha : IsPos a) :
    ∃ s : A, IsPos s ∧ s * s = a := by
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
  have : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ A A := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ A A := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ A := starModule_real (𝕜 := 𝕜)
  exact ha.exists_root_real (isCStar_real hA)

theorem IsPos.eq_of_square (hA : IsCStar 𝕜 A) {a b : A} (ha : IsPos a) (hb : IsPos b)
    (he : a * a = b * b) : a = b := by
  have h := ha.sqrt_sub_mem hA (⊥ : Submodule 𝕜 A) (by simp)
    (by simp) (by simp) hb (by simp [he])
  exact sub_eq_zero.mp (by simpa using h)

omit [CStarRing A] [CompleteSpace A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem IsPos.image {C : Type*} [NonUnitalNormedRing C] [StarRing C] [NormedSpace 𝕜 C]
    (f : A →⋆ₙₐ[𝕜] C) {a : A} (ha : IsPos a) : IsPos (f a) := by
  obtain ⟨s,rfl⟩ := ha
  exact ⟨f s, by rw [map_mul, map_star]⟩

end Bost.KK.RealCStar
