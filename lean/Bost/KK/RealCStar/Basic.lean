module

public import Bost.KK.RealCStar.API

@[expose] public section

noncomputable section

namespace Bost.KK.RealCStar

open Statement

section Field

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]

theorem IsPos.add (h : IsCStar 𝕜 B) {a b : B} (ha : IsPos a) (hb : IsPos b) : IsPos (a + b) := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  have : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ B B := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ B B := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
  exact ha.add_of_real (isCStar_real h) hb

omit [CStarRing B] [CompleteSpace B] in
theorem IsPos.smul_real {a : B} (ha : IsPos a) {r : ℝ} (hr : 0 ≤ r) : IsPos ((r : 𝕜) • a) := by
  obtain ⟨c, rfl⟩ := ha
  refine ⟨((Real.sqrt r : ℝ) : 𝕜) • c, ?_⟩
  rw [star_smul, smul_mul_smul_comm, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
    Real.mul_self_sqrt hr]

theorem IsPos.conj_le (h : IsCStar 𝕜 B) {a : B} (ha : IsPos a) (c : B) :
    IsPos (((‖a‖ : ℝ) : 𝕜) • (star c * c) - star c * a * c) := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  have : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ B B := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ B B := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
  exact ha.conj_le_of_real (isCStar_real h) c

theorem IsPos.norm_le (h : IsCStar 𝕜 B) {a b : B} (ha : IsPos a) (hab : IsPos (b - a)) :
    ‖a‖ ≤ ‖b‖ := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  have : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ B B := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ B B := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
  exact ha.norm_le_of_real (isCStar_real h) hab

theorem isPos_continuousMap_of_forall {J : Type*} [TopologicalSpace J] [CompactSpace J]
    (h : IsCStar 𝕜 B) (f : C(J, B)) (hf : ∀ s, IsPos (f s)) : IsPos f := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  have : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ B B := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ B B := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
  exact isPos_continuousMap_of_real (isCStar_real h) f hf

theorem norm_map_le (hB : IsCStar 𝕜 B) {A : Type*} [NonUnitalNormedRing A] [StarRing A]
    [CStarRing A] [NormedSpace 𝕜 A] [StarModule 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A] (φ : A →⋆ₙₐ[𝕜] B) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  have : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ B B := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ B B := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ 𝕜 A
  have : IsScalarTower ℝ 𝕜 A := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ A A := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ A A := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ A := starModule_real (𝕜 := 𝕜)
  exact norm_map_le_of_real (isCStar_real hB) (φ.restrictScalars ℝ) a

theorem isClosed_isPos (h : IsCStar 𝕜 B) : IsClosed {a : B | IsPos a} := by
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
  have : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower ℝ B B := ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  have : SMulCommClass ℝ B B := ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  have : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
  have hR := specReal_unitization (isCStar_real h)
  let i : B → Unitization ℝ B := Unitization.inr
  have hi : Continuous i := Unitization.continuous_inr
  have hs : {a : B | IsPos a} = {a : B | star (i a) = i a ∧
      ‖algebraMap ℝ (Unitization ℝ B) ‖i a‖ - i a‖ ≤ ‖i a‖} := by
    ext a
    simp only [Set.mem_ofPred_eq, isPos_iff_pos (isCStar_real h)]
    refine ⟨fun hp => ⟨hp.1, (pos_iff_norm_sub_le hR hp.1 le_rfl).mp hp⟩, ?_⟩
    rintro ⟨ha, hn⟩
    exact (pos_iff_norm_sub_le hR ha le_rfl).mpr hn
  rw [hs]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_star.comp hi) hi
  · have halg : Isometry (algebraMap ℝ (Unitization ℝ B)) := by
      intro x y
      simp only [edist_dist, dist_eq_norm, ← map_sub, norm_algebraMap']
    exact isClosed_le ((halg.continuous.comp hi.norm).sub hi).norm hi.norm

end Field

section Real

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A] [CompleteSpace A]

theorem mem_closure_span_mul_star (h : IsCStar ℝ A) (b : A) :
    b ∈ closure (Submodule.span ℝ (Set.range fun p : A × A => p.1 * star p.2) : Set A) :=
  mem_closure_span_mul_star_of_real h b

end Real

end Bost.KK.RealCStar
