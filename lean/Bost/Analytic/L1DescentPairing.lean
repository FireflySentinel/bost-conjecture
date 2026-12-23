module

public import Bost.Analytic.L1DescentModule

@[expose] public section

noncomputable section
open scoped ENNReal Classical
open ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
    {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

private def inverseEquiv : G ≃ G := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩

private theorem summable_norm_inverse (x : L1Vectors G E.hilbert.V) :
    Summable fun g => ‖x g⁻¹‖ := by
  have h := (inverseEquiv (G := G)).summable_iff.mpr (L1Vectors.summable_norm x)
  simpa only [Function.comp_def, inverseEquiv, Equiv.coe_fn_mk] using h

def pairingCoefficient (x y : L1Vectors G E.hilbert.V) (k : G) : B :=
  ∑' h, β h (E.hilbert.inner (x h⁻¹) (y (h⁻¹ * k)))

private theorem summable_pair_majorant (x y : L1Vectors G E.hilbert.V) (k : G) :
    Summable fun h => ‖x h⁻¹‖ * ‖y (h⁻¹ * k)‖ :=
  Ell1.summable_conv_left (summable_norm_inverse E x) (L1Vectors.summable_norm y)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) k

private theorem pairing_term_bound (x y : L1Vectors G E.hilbert.V) (k h : G) :
    ‖β h (E.hilbert.inner (x h⁻¹) (y (h⁻¹ * k)))‖ ≤ ‖x h⁻¹‖ * ‖y (h⁻¹ * k)‖ := by
  rw [β.norm_apply]
  exact E.hilbert.inner_bound _ _

theorem summable_pairing (x y : L1Vectors G E.hilbert.V) (k : G) [CompleteSpace B] :
    Summable fun h => β h (E.hilbert.inner (x h⁻¹) (y (h⁻¹ * k))) :=
  Summable.of_norm_bounded (summable_pair_majorant E x y k) (E.pairing_term_bound x y k)

variable [CompleteSpace B]

omit [CompleteSpace B] in
private theorem pairingCoefficient_bound (x y : L1Vectors G E.hilbert.V) (k : G) :
    ‖E.pairingCoefficient x y k‖ ≤ ∑' h, ‖x h⁻¹‖ * ‖y (h⁻¹ * k)‖ :=
  tsum_of_norm_bounded (summable_pair_majorant E x y k).hasSum (E.pairing_term_bound x y k)

omit [CompleteSpace B] in
theorem summable_pairingNorm (x y : L1Vectors G E.hilbert.V) :
    Summable fun k => ‖E.pairingCoefficient x y k‖ :=
  (Ell1.summable_conv (u := fun h => ‖x h⁻¹‖) (v := fun h => ‖y h‖)
    (summable_norm_inverse E x) (L1Vectors.summable_norm y) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ).of_nonneg_of_le (fun _ => norm_nonneg _) (E.pairingCoefficient_bound x y)

def pairingL1 (x y : L1Vectors G E.hilbert.V) : CrossedProduct β :=
  CrossedProduct.mk (E.pairingCoefficient x y) (E.summable_pairingNorm x y)

@[simp] theorem pairingL1_apply (x y : L1Vectors G E.hilbert.V) (k : G) :
    E.pairingL1 x y k = E.pairingCoefficient x y k := rfl

theorem pairingL1_norm_le (x y : L1Vectors G E.hilbert.V) : ‖E.pairingL1 x y‖ ≤ ‖x‖ * ‖y‖ := by
  calc
    ‖E.pairingL1 x y‖ = ∑' k, ‖E.pairingCoefficient x y k‖ := CrossedProduct.norm_eq_tsum _
    _ ≤ ∑' k, ∑' h, ‖x h⁻¹‖ * ‖y (h⁻¹ * k)‖ :=
      (E.summable_pairingNorm x y).tsum_le_tsum (E.pairingCoefficient_bound x y)
        (Ell1.summable_conv (u := fun h => ‖x h⁻¹‖) (v := fun h => ‖y h‖)
          (summable_norm_inverse E x) (L1Vectors.summable_norm y)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    _ = (∑' h, ‖x h⁻¹‖) * ∑' h, ‖y h‖ := Ell1.tsum_conv
      (u := fun h => ‖x h⁻¹‖) (v := fun h => ‖y h‖)
      (summable_norm_inverse E x) (L1Vectors.summable_norm y)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ = ‖x‖ * ‖y‖ := congrArg₂ (· * ·) (((inverseEquiv (G := G)).tsum_eq
      (fun h => ‖x h‖)).trans (L1Vectors.norm_eq_tsum x).symm) (L1Vectors.norm_eq_tsum y).symm

def pairingOn (x : L1Vectors G E.hilbert.V) : L1Vectors G E.hilbert.V →L[𝕜] CrossedProduct β :=
  ({ toFun := E.pairingL1 x
     map_add' := fun y z => by
       apply CrossedProduct.ext
       intro k
       change E.pairingCoefficient x (y + z) k = E.pairingCoefficient x y k + E.pairingCoefficient x z k
       change (∑' h, β h (E.hilbert.inner (x h⁻¹) (y (h⁻¹ * k) + z (h⁻¹ * k)))) = _
       simp only [pairingCoefficient, E.hilbert.inner_add, map_add]
       exact (E.summable_pairing x y k).tsum_add (E.summable_pairing x z k)
     map_smul' := fun r y => by
       apply CrossedProduct.ext
       intro k
       change E.pairingCoefficient x (r • y) k = r • E.pairingCoefficient x y k
       change (∑' h, β h (E.hilbert.inner (x h⁻¹) (r • y (h⁻¹ * k)))) = _
       simp only [pairingCoefficient, E.hilbert.inner_smul, β.map_smul]
       exact (E.summable_pairing x y k).tsum_const_smul r } :
      L1Vectors G E.hilbert.V →ₗ[𝕜] CrossedProduct β).mkContinuous ‖x‖ (E.pairingL1_norm_le x)

theorem pairingL1_single (g : G) (x : E.hilbert.V) (y : L1Vectors G E.hilbert.V) (k : G) :
    E.pairingL1 (lp.single 1 g x) y k = β g⁻¹ (E.hilbert.inner x (y (g * k))) := by
  rw [E.pairingL1_apply, pairingCoefficient, tsum_eq_single g⁻¹]
  · rw [inv_inv, lp.single_apply_self]
  · intro h hh
    have he : h⁻¹ ≠ g := by
      intro e
      exact hh (by rw [← e, inv_inv])
    rw [lp.single_apply_ne _ _ _ he, E.hilbert.inner_zero_left, map_zero]

omit [CompleteSpace B] in
theorem rightL1_leftSingle (g : G) (x : E.hilbert.V) (a : CrossedProduct β) (k : G) :
    E.rightL1 (lp.single 1 g x) a k = E.hilbert.right (β g (a (g⁻¹ * k))) x := by
  rw [E.rightL1_apply, rightCoefficient, tsum_eq_single g]
  · rw [lp.single_apply_self]
  · intro h hh
    rw [lp.single_apply_ne _ _ _ hh, map_zero]

def rankOneL1 (x y : L1Vectors G E.hilbert.V) :
    L1Vectors G E.hilbert.V →L[𝕜] L1Vectors G E.hilbert.V :=
  (E.rightOn x).comp (E.pairingOn y)

theorem rankOneL1_homogeneous (g : G) (x y : E.hilbert.V)
    (v : L1Vectors G E.hilbert.V) (k : G) :
    E.rankOneL1 (lp.single 1 g x) (lp.single 1 1 (E.act g⁻¹ y)) v k =
      E.hilbert.rankOne x y (E.act g (v (g⁻¹ * k))) := by
  change E.rightL1 (lp.single 1 g x) (E.pairingL1 (lp.single 1 1 (E.act g⁻¹ y)) v) k = _
  rw [E.rightL1_leftSingle, E.pairingL1_single, inv_one, one_mul, β.one_apply,
    ← E.act_inner, E.act_inv, E.hilbert.rankOne_apply]

end Bost.Analytic.EquivariantHilbertModule
