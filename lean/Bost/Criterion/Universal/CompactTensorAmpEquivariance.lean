module

public import Bost.Criterion.Universal.CompactTensorAmplification

@[expose] public noncomputable section
open ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal.CompactStabilization

open Analytic Statement KK

section Linear
variable {𝕜 : Type} [RCLike 𝕜] {A B : Type*}
  [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

theorem equal_of_dense_linear_span {s : Set A} (hs : Dense (Submodule.span 𝕜 s : Set A))
    (f g : A →L[𝕜] B) (h : ∀ x ∈ s, f x = g x) (x : A) : f x = g x := by
  apply closure_minimal _ (isClosed_eq f.continuous g.continuous) (hs x)
  intro z hz
  change f z=g z
  induction hz using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add,hy,hz]
  | smul r y _ hy => simp only [map_smul,hy]

end Linear

variable {𝕜 : Type} [RCLike 𝕜] {G B C : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (c : KasparovCycle β γ) (E : EquivariantHilbertModule β) (P : EquivariantHilbertModule γ)
  (U : (c.tensorHilbert E.hilbert).V ≃ₗᵢ[𝕜] P.hilbert.V)
  (hI : ∀ x y, P.hilbert.inner (U x) (U y) = (c.tensorHilbert E.hilbert).inner x y)
  (hU : ∀ g x, U ((c.tensorEquivariant E).act g x) = P.act g (U x))


local notation "I" => c.tensorHilbert E.hilbert
local notation "T" => c.generalTensorCreation E.hilbert
local notation "A" => transportedAmp c E.hilbert P.hilbert U hI

include hU in
theorem transportedAmp_equivariant (g : G) (S : E.hilbert.adjointable) :
    A (E.translate g S) = P.translate g (A S) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := U.surjective y
  let f := (A (E.translate g S)).val.comp U.toLinearIsometry.toContinuousLinearMap
  let q := (P.translate g (A S)).val.comp U.toLinearIsometry.toContinuousLinearMap
  change f x=q x
  apply equal_of_dense_linear_span (c.generalTensorCreation_dense E.hilbert) f q _ x
  rintro _ ⟨⟨m,y⟩,rfl⟩
  change (A (E.translate g S)).val (U (T m y)) = P.act g ((A S).val (P.act g⁻¹ (U (T m y))))
  rw [transportedAmp_creation c E.hilbert P.hilbert U hI]
  change U (T (E.act g (S.val (E.act g⁻¹ m))) y) = _
  rw [← hU,KasparovCycle.tensorEquivariant_creation,transportedAmp_creation c E.hilbert P.hilbert U hI,
    ← hU,KasparovCycle.tensorEquivariant_creation,c.E.act_inv]

end Bost.Criterion.Universal.CompactStabilization
