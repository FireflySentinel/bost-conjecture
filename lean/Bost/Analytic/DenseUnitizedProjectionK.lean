module

public import Bost.Analytic.DenseUnitizedProjection
public import Bost.Analytic.RelativeProjectionKComparison

@[expose] public section

noncomputable section
open Set Bost.Spec Bost.TopK
open scoped Classical unitInterval Topology.Homotopy Matrix.Norms.Operator

namespace Bost.Analytic


variable {𝕜 : Type} [RCLike 𝕜] {E R : Type*}
    [NonUnitalNormedRing E] [NonUnitalNormedRing R] [CompleteSpace E]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    (f : E →ₙₐ[𝕜] R) (hf : Continuous f) (hd : DenseRange f)

local notation "V" => BanachUnitization 𝕜 E
local notation "W" => BanachUnitization 𝕜 R
local notation "g" => unitizedComparisonContinuous f hf

include hd in
theorem relativeCubes_hom_of_unitized_sandwich
    {S : Set E} (hS : Dense S)
    (hSand : ∀ b ∈ S, ∀ c ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖b * (x * c)‖ ≤ C * ‖f x‖)
    {ι N : Type} [Fintype ι] [DecidableEq ι] [Finite N] (p q : Cubes V ι N)
    (h : GenLoop.Homotopic (onCubes g p) (onCubes g q)) : GenLoop.Homotopic p q := by
  classical
  by_cases hι : IsEmpty ι
  · have eq : p = q := GenLoop.ext _ _ fun z => Subtype.ext (Matrix.ext fun i _ =>
      i.elim (fun k => (hι.false k).elim) (fun k => (hι.false k).elim))
    rw [eq]
  let : Nonempty ι := not_isEmpty_iff.mp hι
  obtain ⟨H⟩ := h
  let U := Matrix (ι ⊕ ι) (ι ⊕ ι) V
  let D := Matrix (ι ⊕ ι) (ι ⊕ ι) W
  let M := matrixAlgebraMap (ι := ι ⊕ ι) (unitizedComparison f)
  let P (z : I × (N → I)) : D := (H z).val
  have hP : Continuous P := H.continuous.subtype_val
  have hP₀ (z : N → I) : P (0, z) = M (p z).val := congrArg Subtype.val (H.apply_zero z)
  have hP₁ (z : N → I) : P (1, z) = M (q z).val := congrArg Subtype.val (H.apply_one z)
  let T : Set (I × (N → I)) := Prod.fst ⁻¹' ({0} ∪ {1}) ∪ Prod.snd ⁻¹' Cube.boundary N
  have he : IsClosed (Cube.boundary N) := by
    have hbound : Cube.boundary N = ⋃ i : N, (fun u : N → I => u i) ⁻¹' ({0, 1} : Set I) := by
      ext u
      simp [Cube.boundary]
    rw [hbound]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)
  have hT : IsClosed T := ((isClosed_singleton.union isClosed_singleton).preimage continuous_fst).union
    (he.preimage continuous_snd)
  let b (z : I × (N → I)) : U :=
    (p z.2).val + (algebraMap ℝ 𝕜 (z.1 : ℝ)) • ((q z.2).val - (p z.2).val)
  have hb : Continuous b := (p.val.continuous.subtype_val.comp continuous_snd).add
    (((algebraMap_isometry ℝ 𝕜).continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
      ((q.val.continuous.subtype_val.sub p.val.continuous.subtype_val).comp continuous_snd))
  have hb₀ (z : N → I) : b (0, z) = (p z).val := by simp [b]
  have hb₁ (z : N → I) : b (1, z) = (q z).val := by simp [b]
  have hbS (t : I) (z : N → I) (hz : z ∈ Cube.boundary N) : b (t, z) = (p z).val := by
    have he : (q z).val = (p z).val :=
      congrArg Subtype.val ((q.property z hz).trans (p.property z hz).symm)
    simp [b, he]
  have hbT (z : I × (N → I)) (hz : z ∈ T) : M (b z) = P z ∧ b z * b z = b z := by
    rcases z with ⟨t, z⟩
    rcases hz with (ht | ht) | hz
    · change t = 0 at ht
      subst t
      rw [hb₀]
      exact ⟨(hP₀ z).symm, (p z).property⟩
    · change t = 1 at ht
      subst t
      rw [hb₁]
      exact ⟨(hP₁ z).symm, (q z).property⟩
    · rw [hbS t z hz]
      exact ⟨(congrArg Subtype.val (H.prop' t z hz)).symm, (p z).property⟩
  obtain ⟨Q, hQ, hQi, _, hQT, _⟩ :=
    exists_unitizedIdempotentLiftAlong_of_sandwich f hf hd hS hSand P hP (fun z => (H z).property)
      b hb hT (fun z hz => (hbT z hz).1) (fun z hz => (hbT z hz).2) zero_lt_one
  refine post_hom (fun z => ⟨Q z, hQi z⟩) (hQ.subtype_mk _)
    (fun z => Subtype.ext ((hQT (0, z) (Or.inl (Or.inl rfl))).trans (hb₀ z)))
    (fun z => Subtype.ext ((hQT (1, z) (Or.inl (Or.inr rfl))).trans (hb₁ z))) ?_
  intro t z hz
  exact Subtype.ext ((hQT (t, z) (Or.inr hz)).trans
    ((hbS t z hz).trans (congrArg Subtype.val (p.property z hz))))

variable [CompleteSpace R] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

omit [NeZero (BottData.c 𝕜)] in
include hd in
theorem topK_bijective_of_unitized_sandwich {S : Set E} (hS : Dense S)
    (hSand : ∀ b ∈ S, ∀ c ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖b * (x * c)‖ ≤ C * ‖f x‖)
    (hL : HasRelativeProjectionLifts g) (j : ℤ) : Function.Bijective (TopK.map g j) :=
  topK_bijective_of_relativeCubeHomotopyLifts g hL
    (relativeCubes_hom_of_unitized_sandwich f hf hd hS hSand) j

omit [NeZero (BottData.c 𝕜)] in
include hd in
theorem nonUnitalK_bijective_of_unitized_sandwich {S : Set E} (hS : Dense S)
    (hSand : ∀ b ∈ S, ∀ c ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖b * (x * c)‖ ≤ C * ‖f x‖)
    (hL : HasRelativeProjectionLifts g) (j : ℤ) : Function.Bijective (nonUnitalKComparisonMap f hf j) :=
  kernelMap_bijective _ _ _ _ (nonUnitalKComparison_square f hf j)
    (topK_bijective_of_unitized_sandwich f hf hd hS hSand hL j) Function.injective_id

structure UnitizedSandwichComparison where
  continuous : Continuous f
  denseRange : DenseRange f
  kernels : Set E
  denseKernels : Dense kernels
  sandwich : ∀ b ∈ kernels, ∀ c ∈ kernels, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖b * (x * c)‖ ≤ C * ‖f x‖
  relativeLifts : HasRelativeProjectionLifts (unitizedComparisonContinuous f continuous)

namespace UnitizedSandwichComparison

variable {f} (D : UnitizedSandwichComparison f)

omit [NeZero (BottData.c 𝕜)] in
theorem topK_bijective (j : ℤ) : Function.Bijective (TopK.map (unitizedComparisonContinuous f D.continuous) j) :=
  topK_bijective_of_unitized_sandwich f D.continuous D.denseRange D.denseKernels D.sandwich D.relativeLifts j

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalK_bijective (j : ℤ) : Function.Bijective (nonUnitalKComparisonMap f D.continuous j) :=
  nonUnitalK_bijective_of_unitized_sandwich f D.continuous D.denseRange D.denseKernels D.sandwich D.relativeLifts j

def nonUnitalKEquiv (j : ℤ) : NonUnitalK 𝕜 («I» := E) j ≃+ NonUnitalK 𝕜 («I» := R) j :=
  AddEquiv.ofBijective (nonUnitalKComparisonMap f D.continuous j) (D.nonUnitalK_bijective j)

omit [NeZero (BottData.c 𝕜)] in
theorem nonUnitalKEquiv_toAddMonoidHom (j : ℤ) :
    (D.nonUnitalKEquiv j).toAddMonoidHom = nonUnitalKComparisonMap f D.continuous j := rfl

end UnitizedSandwichComparison

end Bost.Analytic
