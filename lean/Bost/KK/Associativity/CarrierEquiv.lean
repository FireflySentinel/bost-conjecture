module

public import Bost.KK.Existence.TensorCarrier
public import Bost.KK.Associativity.Amplification

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Uniqueness Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {d : KasparovCycle α β} {c : KasparovCycle β γ} {e : KasparovCycle α γ}
  {Y : d.E.hilbert.V →L[𝕜] c.E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hI : ∀ x x' y y', e.E.hilbert.inner (Y x y) (Y x' y')=
    c.E.hilbert.inner y (c.representation (d.E.hilbert.inner x x') y'))
  (hD : Dense (Submodule.span 𝕜 (Set.range fun p : d.E.hilbert.V × c.E.hilbert.V => Y p.1 p.2) : Set e.E.hilbert.V))

local notation "M₀" => d.E.hilbert
local notation "N" => c.E.hilbert
local notation "H" => c.tensorHilbert (M₀)
local notation "W" => e.E.hilbert
local notation "X" => c.generalTensorCreation (M₀)


def carrierEquivOfInner : (H).V ≃ₗᵢ[𝕜] (W).V :=
  spanEquiv (H) (W) (fun p : (M₀).V × (N).V => (X) p.1 p.2) (fun p => Y p.1 p.2)
    (c.generalTensorCreation_dense (M₀)) hD (fun p q =>
      (hI p.1 q.1 p.2 q.2).trans (c.generalTensorCreation_inner (M₀) p.1 q.1 p.2 q.2).symm)

local notation "U" => carrierEquivOfInner hI hD

theorem carrierEquivOfInner_apply (x : (M₀).V) (y : (N).V) : (U) ((X) x y)=Y x y :=
  spanEquiv_apply _ _ _ _ _ _ _ (x,y)

theorem carrierEquivOfInner_inner (x y : (H).V) : (W).inner ((U) x) ((U) y)=(H).inner x y :=
  spanEquiv_inner _ _ _ _ _ _ _ x y

theorem carrierEquivOfInner_amplification (S : (M₀).adjointable) :
    conjAdj (U) (carrierEquivOfInner_inner hI hD) (ampHom hI hD S)=c.tensorAmpHom (M₀) S := by
  apply Eq.symm
  apply Subtype.ext
  apply eq_conjL_of_comm
  intro z
  let L := (U).toLinearIsometry.toContinuousLinearMap
  have he : L.comp (c.tensorAmpHom (M₀) S).val=(ampHom hI hD S).val.comp L := by
    apply ContinuousLinearMap.ext_on (c.generalTensorCreation_dense (M₀))
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change (U) ((c.tensorAmpHom (M₀) S).val ((X) x y))=(ampHom hI hD S).val ((U) ((X) x y))
    rw [c.tensorAmpHom_creation,carrierEquivOfInner_apply,carrierEquivOfInner_apply,ampHom_apply]
  exact DFunLike.congr_fun he z

theorem carrierEquivOfInner_connection (S : (W).adjointable)
    (hS : ∀ x, (Y x).comp c.operator.val-S.val.comp (Y (d.grading.val x)) ∈
      (N).mixedCompactOperators (W)) :
    c.GeneralTensorConnection d (conjAdj (U) (carrierEquivOfInner_inner hI hD) S) := by
  intro x
  let L := (U).symm.toLinearIsometry.toContinuousLinearMap
  have hL (z : (W).V) (a : C) : L ((W).right a z)=(H).right a (L z) :=
    right_of_inner_symm (U) (carrierEquivOfInner_inner hI hD) z a
  have h := comp_mem_mixedCompact L hL (hS (d.grading.val x))
  have hgr : d.grading.val (d.grading.val x)=x := congrArg (fun F : (M₀).adjointable => F.val x) d.grading_square
  rw [hgr] at h
  have he : (conjAdj (U) (carrierEquivOfInner_inner hI hD) S).val.comp ((X) x)-
      ((X) (d.grading.val x)).comp c.operator.val =
      -(L.comp ((Y (d.grading.val x)).comp c.operator.val-S.val.comp (Y x))) := by
    ext z
    change (U).symm (S.val ((U) ((X) x z)))-(X) (d.grading.val x) (c.operator.val z) =
      -(L (Y (d.grading.val x) (c.operator.val z)-S.val (Y x z)))
    rw [carrierEquivOfInner_apply,map_sub,neg_sub]
    change (U).symm (S.val (Y x z))-(X) (d.grading.val x) (c.operator.val z) =
      (U).symm (S.val (Y x z))-(U).symm (Y (d.grading.val x) (c.operator.val z))
    rw [← carrierEquivOfInner_apply hI hD (d.grading.val x) (c.operator.val z),(U).symm_apply_apply]
  rw [he]
  exact ((N).mixedCompactOperators (H)).neg_mem h

end Bost.KK.Associativity
