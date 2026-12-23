module

public import Bost.KK.Existence.TensorCarrier

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle

open Bost.KK.Uniqueness Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (d : KasparovCycle α β) (c : KasparovCycle β γ) (e : KasparovCycle α γ)
  (Y : d.E.hilbert.V →L[𝕜] c.E.hilbert.V →L[𝕜] e.E.hilbert.V)
  (hY : ProductWith d c e Y)

def carrierCreationAdjoint (x : d.E.hilbert.V) : e.E.hilbert.V →L[𝕜] c.E.hilbert.V :=
  (c.generalTensorCreationAdjoint d.E.hilbert x).comp
    (c.tensorCarrierEquiv d e Y hY).symm.toLinearIsometry.toContinuousLinearMap

omit [CStarRing A] [StarModule 𝕜 A] in
theorem carrierCreation_isAdjoint (x : d.E.hilbert.V) (y : c.E.hilbert.V) (z : e.E.hilbert.V) :
    e.E.hilbert.inner (Y x y) z=c.E.hilbert.inner y (carrierCreationAdjoint d c e Y hY x z) := by
  let U := c.tensorCarrierEquiv d e Y hY
  change e.E.hilbert.inner (Y x y) z=c.E.hilbert.inner y (c.generalTensorCreationAdjoint d.E.hilbert x (U.symm z))
  calc
    _ = e.E.hilbert.inner (U (c.generalTensorCreation d.E.hilbert x y)) (U (U.symm z)) := by
      rw [U.apply_symm_apply]
      exact congrArg (fun u => e.E.hilbert.inner u z) (c.tensorCarrierEquiv_apply d e Y hY x y).symm
    _ = _ := (c.tensorCarrierEquiv_inner d e Y hY _ _).trans (c.generalTensorCreation_isAdjoint d.E.hilbert x y _)

end Bost.Analytic.KasparovCycle

namespace Bost.KK.Associativity

open Bost.Analytic ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {C : Type*}
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  {M N : HilbertModule 𝕜 C}

def mixedConnectionAdjoint (P : M.adjointable) (Q : N.adjointable)
    (T' U' : M.V →L[𝕜] N.V) : M.V →L[𝕜] N.V :=
  T'.comp (star P).val-(star Q).val.comp U'

theorem mixedConnection_isAdjoint (P : M.adjointable) (Q : N.adjointable)
    (T U : N.V →L[𝕜] M.V) (T' U' : M.V →L[𝕜] N.V)
    (hT : ∀ x y, M.inner (T x) y=N.inner x (T' y))
    (hU : ∀ x y, M.inner (U x) y=N.inner x (U' y)) (x : N.V) (y : M.V) :
    M.inner ((P.val.comp T-U.comp Q.val) x) y =
      N.inner x (mixedConnectionAdjoint P Q T' U' y) := by
  change M.inner (P.val (T x)-U (Q.val x)) y =
    N.inner x (T' ((star P).val y)-(star Q).val (U' y))
  have hSub (a b y : M.V) : M.inner (a-b) y=M.inner a y-M.inner b y := by
    rw [← M.inner_star,M.inner_sub_right,star_sub,M.inner_star,M.inner_star]
  rw [hSub,N.inner_sub_right,(M.isAdjoint_star P) (T x) y,hT,hU,(N.isAdjoint_star Q) x (U' y)]

end Bost.KK.Associativity
