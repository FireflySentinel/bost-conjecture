module

public import Bost.LocallyCompact.SeparableCoefficients
public import Bost.Analytic.KasparovPathAction
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

noncomputable section
open Set TopologicalSpace Topology

namespace Bost.LocallyCompact

variable {𝕜 : Type} {G A J : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace J] [CompactSpace J]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [ContinuousStar A]

def coefficientPaths (B : NonUnitalStarSubalgebra 𝕜 A) : NonUnitalStarSubalgebra 𝕜 C(J, A) where
  carrier := {f | ∀ t, f t ∈ B}
  zero_mem' _ := B.zero_mem
  add_mem' hf hg t := B.add_mem (hf t) (hg t)
  mul_mem' hf hg t := B.mul_mem (hf t) (hg t)
  smul_mem' r _ hf t := B.smul_mem r (hf t)
  star_mem' hf t := B.star_mem' (hf t)

omit [CompactSpace J] in
theorem isClosed_coefficientPaths (B : NonUnitalStarSubalgebra 𝕜 A) (hB : IsClosed (B : Set A)) :
    IsClosed (coefficientPaths (J := J) B : Set C(J, A)) := by
  have he : (coefficientPaths (J := J) B : Set C(J, A)) =
      ⋂ t : J, (fun f : C(J, A) => f t) ⁻¹' (B : Set A) := by
    ext f
    simp only [mem_iInter, mem_preimage]
    rfl
  rw [he]
  exact isClosed_iInter fun t => hB.preimage (continuous_eval_const t)

def coefficientPathEquiv (B : NonUnitalStarSubalgebra 𝕜 A) :
    C(J, B) ≃ₗᵢ[𝕜] coefficientPaths (J := J) B where
  toLinearEquiv :=
    { toFun := fun f => ⟨⟨fun t => (f t).val, continuous_subtype_val.comp f.continuous⟩,
        fun t => (f t).property⟩
      invFun := fun f => ⟨fun t => ⟨f.val t, f.property t⟩, f.val.continuous.subtype_mk _⟩
      left_inv f := ContinuousMap.ext fun t => Subtype.ext rfl
      right_inv f := Subtype.ext (ContinuousMap.ext fun _ => rfl)
      map_add' f g := Subtype.ext (ContinuousMap.ext fun t => rfl)
      map_smul' r f := Subtype.ext (ContinuousMap.ext fun t => rfl) }
  norm_map' f := by
    change ‖(⟨fun t => (f t).val, continuous_subtype_val.comp f.continuous⟩ : C(J, A))‖ = ‖f‖
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => f.norm_coe_le_norm t
    · exact (ContinuousMap.norm_le _ (norm_nonneg (⟨fun t => (f t).val,
        continuous_subtype_val.comp f.continuous⟩ : C(J, A)))).mpr fun t =>
      (⟨fun r => (f r).val, continuous_subtype_val.comp f.continuous⟩ : C(J, A)).norm_coe_le_norm t

theorem coefficientPathEquiv_apply (B : NonUnitalStarSubalgebra 𝕜 A) (f : C(J, B)) (t : J) :
    (coefficientPathEquiv B f).val t = (f t).val := rfl

theorem coefficientPathEquiv_mul (B : NonUnitalStarSubalgebra 𝕜 A) (f g : C(J, B)) :
    coefficientPathEquiv B (f * g) = coefficientPathEquiv B f * coefficientPathEquiv B g :=
  Subtype.ext (ContinuousMap.ext fun _ => rfl)

local instance (B : NonUnitalStarSubalgebra 𝕜 A) : ContinuousStar B :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk (fun x : B => B.star_mem' x.property)⟩

theorem coefficientPathEquiv_star (B : NonUnitalStarSubalgebra 𝕜 A) (f : C(J, B)) :
    coefficientPathEquiv B (star f) = star (coefficientPathEquiv B f) :=
  Subtype.ext (ContinuousMap.ext fun _ => rfl)

variable [TopologicalSpace G] [SecondCountableTopology G] [SeparableSpace 𝕜]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]

omit [TopologicalSpace G] [SecondCountableTopology G] [SeparableSpace 𝕜] [α.StronglyContinuous] in
theorem coefficientPaths_invariant {B : NonUnitalStarSubalgebra 𝕜 A}
    (hB : ∀ g : G, MapsTo (α g) (B : Set A) (B : Set A)) (g : G) :
    MapsTo (Bost.Analytic.sectionAction (J := J) α g)
      (coefficientPaths (J := J) B : Set C(J, A)) (coefficientPaths (J := J) B : Set C(J, A)) := by
  intro f hf t
  exact hB g (hf t)

variable [LocallyCompactSpace J] [SeparableSpace J]

omit [CompactSpace J] in
theorem exists_separable_coefficientPaths {S : Set A} (hS : IsSeparable S)
    {P : Set C(J, A)} (hP : IsSeparable P) :
    ∃ B : NonUnitalStarSubalgebra 𝕜 A, S ⊆ (B : Set A) ∧ IsClosed (B : Set A) ∧
      IsSeparable (B : Set A) ∧ (∀ g : G, MapsTo (α g) (B : Set A) (B : Set A)) ∧
      P ⊆ (coefficientPaths (J := J) B : Set C(J, A)) := by
  let ev (p : C(J, A) × J) : A := p.1 p.2
  have hRange : IsSeparable (ev '' (P ×ˢ (univ : Set J))) :=
    (hP.prod (isSeparable_univ_iff.mpr inferInstance)).image continuous_eval
  obtain ⟨B, hB, hClosed, hSep, hInv⟩ := exists_separable_invariant_coefficients α (hS.union hRange)
  refine ⟨B, fun a ha => hB (Or.inl ha), hClosed, hSep, hInv, fun f hf t => ?_⟩
  exact hB (Or.inr ⟨(f, t), ⟨hf, mem_univ t⟩, rfl⟩)

end Bost.LocallyCompact
