module

public import Bost.KK.RealCStar.Abs
public import Bost.KK.Homomorphism

@[expose] public noncomputable section

namespace Bost.KK.RealCStar

open Statement

section Unital

variable {R D : Type*} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [CStarRing R]
  [StarModule ℝ R] [CompleteSpace R] [NormOneClass R] [Nontrivial R]
  [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [CStarRing D]
  [StarModule ℝ D] [CompleteSpace D] [NormOneClass D] [Nontrivial D]
  (hR : SpecReal R) (hD : SpecReal D) (f : R →⋆ₐ[ℝ] D)

include hR hD in
theorem pos_map {x : R} (hx : Pos x) : Pos (f x) := by
  obtain ⟨s,hs,hss,-⟩ := hx.sqrt hR
  rw [← hss,map_mul]
  exact pos_mul_self hD (hs.1.map f)

include hR hD in
theorem pos_of_map (hf : Function.Injective f) {x : R} (hx : IsSelfAdjoint x) (hy : Pos (f x)) : Pos x := by
  obtain ⟨s,hs,hss,-⟩ := (pos_mul_self hR hx).sqrt hR
  have hsq : f s * f s = f x * f x := by rw [← map_mul,← map_mul,hss]
  have he : f s = f x := (pos_map hR hD f hs).eq_of_sq_eq hD hy hsq
  exact hf he ▸ hs

include hR hD in
theorem norm_star_mul_le_of_map (hf : Function.Injective f) (x : R) (hpos : Pos (star x*x)) : ‖star x*x‖ ≤ ‖star (f x)*f x‖ := by
  let c := ‖star (f x)*f x‖
  have hx : IsSelfAdjoint (star x*x) := IsSelfAdjoint.star_mul_self x
  have hsa : IsSelfAdjoint (algebraMap ℝ R c-star x*x) :=
    (IsSelfAdjoint.algebraMap R (IsSelfAdjoint.all c)).sub hx
  have h : Pos (f (algebraMap ℝ R c-star x*x)) := by
    rw [map_sub,AlgHomClass.commutes,map_mul,map_star]
    exact pos_algebraMap_norm_sub (IsSelfAdjoint.star_mul_self (f x))
  have hp := pos_of_map hR hD f hf hsa h
  have hh := hpos.norm_le hR hp
  rwa [norm_algebraMap',Real.norm_of_nonneg (norm_nonneg _)] at hh

end Unital

section NonUnital

variable {𝕜 : Type} [RCLike 𝕜] {A B : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]

theorem norm_map_eq_of_injective (hA : IsCStar 𝕜 A) (hB : IsCStar 𝕜 B)
    (f : A →⋆ₙₐ[𝕜] B) (hf : Function.Injective f) (x : A) : ‖f x‖ = ‖x‖ := by
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  have : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ A A := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : IsScalarTower ℝ B B := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ A A := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ B B := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ A := starModule_real (𝕜 := 𝕜)
  have : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
  let f₀ := f.restrictScalars ℝ
  let F := Unitization.starMap f₀
  have hF : Function.Injective F := Unitization.starMap_injective (φ := f₀) hf
  have hR := specReal_unitization (isCStar_real hA)
  have hD := specReal_unitization (isCStar_real hB)
  have hp : Pos (star (x : Unitization ℝ A) * (x : Unitization ℝ A)) := by
    rw [← Unitization.inr_star,← Unitization.inr_mul]
    exact pos_inr_star_mul_self (isCStar_real hA) x
  have h := norm_star_mul_le_of_map hR hD F hF (x : Unitization ℝ A) hp
  rw [show F (x : Unitization ℝ A) = ((f x : B) : Unitization ℝ B) from Unitization.starMap_inr f₀ x] at h
  rw [CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self,Unitization.norm_inr,Unitization.norm_inr] at h
  exact le_antisymm (norm_map_le hB f x) ((mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr h)

end NonUnital

end Bost.KK.RealCStar
