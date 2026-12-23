module

public import Bost.KK.Associativity.Amplification

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Uniqueness ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {x : KasparovCycle α β} {y : KasparovCycle β γ} {z : KasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] y.E.hilbert.V →L[𝕜] z.E.hilbert.V}
  (hI : ∀ x₁ x₂ y₁ y₂, z.E.hilbert.inner (T x₁ y₁) (T x₂ y₂)=
    y.E.hilbert.inner y₁ (y.representation (x.E.hilbert.inner x₁ x₂) y₂))
  (hD : Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2) : Set z.E.hilbert.V))

omit [CStarRing A] in
theorem ampHom_norm_le (S : x.E.hilbert.adjointable) : ‖ampHom hI hD S‖ ≤ ‖S‖ := by
  change ‖ampMap T S‖ ≤ ‖S‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  have hClosed : IsClosed {u : z.E.hilbert.V | ‖ampMap T S u‖ ≤ ‖S‖*‖u‖} :=
    isClosed_le ((ampMap T S).continuous.norm) (continuous_const.mul continuous_norm)
  exact (denseRange_combination z.E.hilbert (ampGen T (ContinuousLinearMap.id 𝕜 x.E.hilbert.V))
    hD).induction_on u hClosed (fun a => by rw [ampMap_combination hI hD]; exact amp_norm_le hI S a)

omit [CStarRing A] in
theorem ampHom_continuous : Continuous (ampHom hI hD) := by
  let L : x.E.hilbert.adjointable →ₗ[𝕜] z.E.hilbert.adjointable :=
    (ampHom hI hD).toAlgHom.toLinearMap
  exact (L.mkContinuous 1 (fun u => (ampHom_norm_le hI hD u).trans_eq (one_mul _).symm)).continuous

omit [CStarRing A] in
theorem ampHom_translate
    (hT : ∀ g u v, z.E.act g (T u v)=T (x.E.act g u) (y.E.act g v))
    (g : G) (S : x.E.hilbert.adjointable) :
    z.E.translate g (ampHom hI hD S)=ampHom hI hD (x.E.translate g S) := by
  apply Subtype.ext
  apply amp_ext hD
  intro u v
  change z.E.act g ((ampHom hI hD S).val (z.E.act g⁻¹ (T u v)))=
    (ampHom hI hD (x.E.translate g S)).val (T u v)
  rw [hT,ampHom_apply,hT,ampHom_apply]
  change T (x.E.act g (S.val (x.E.act g⁻¹ u))) (y.E.act g (y.E.act g⁻¹ v))=
    T (x.E.act g (S.val (x.E.act g⁻¹ u))) v
  rw [← y.E.act_mul,mul_inv_cancel,y.E.act_one]

end Bost.KK.Associativity
