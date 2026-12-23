module

public import Bost.Analytic.CycleDescent

@[expose] public section

noncomputable section
open scoped ENNReal
open ContinuousLinearMap Bost.CrossedProduct

namespace Bost.Analytic.EquivariantHilbertModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G]
    [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
    {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

def rightCoefficient (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) (k : G) :=
  ∑' h, E.hilbert.right (β h (a (h⁻¹ * k))) (x h)

private theorem summable_right_majorant (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) (k : G) :
    Summable fun h => ‖x h‖ * ‖a (h⁻¹ * k)‖ :=
  Ell1.summable_conv_left (L1Vectors.summable_norm x) a.summable_norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) k

private theorem right_term_bound (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) (k h : G) :
    ‖E.hilbert.right (β h (a (h⁻¹ * k))) (x h)‖ ≤ ‖x h‖ * ‖a (h⁻¹ * k)‖ := by
  simpa only [β.norm_apply, mul_comm] using E.hilbert.right_bound (β h (a (h⁻¹ * k))) (x h)

theorem summable_right (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) (k : G) :
    Summable fun h => E.hilbert.right (β h (a (h⁻¹ * k))) (x h) :=
  Summable.of_norm_bounded (E.summable_right_majorant x a k) (E.right_term_bound x a k)

private theorem rightCoefficient_bound (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) (k : G) :
    ‖E.rightCoefficient x a k‖ ≤ ∑' h, ‖x h‖ * ‖a (h⁻¹ * k)‖ :=
  tsum_of_norm_bounded (E.summable_right_majorant x a k).hasSum (E.right_term_bound x a k)

theorem summable_rightCoeff (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) :
    Summable fun k => ‖E.rightCoefficient x a k‖ :=
  (Ell1.summable_conv (L1Vectors.summable_norm x) a.summable_norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (E.rightCoefficient_bound x a)

def rightL1 (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) : L1Vectors G E.hilbert.V :=
  ⟨E.rightCoefficient x a, memℓp_gen (by simpa using E.summable_rightCoeff x a)⟩

@[simp] theorem rightL1_apply (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) (k : G) :
    E.rightL1 x a k = E.rightCoefficient x a k := rfl

theorem rightL1_norm_le (x : L1Vectors G E.hilbert.V) (a : CrossedProduct β) :
    ‖E.rightL1 x a‖ ≤ ‖x‖ * ‖a‖ := by
  calc
    ‖E.rightL1 x a‖ = ∑' k, ‖E.rightCoefficient x a k‖ := L1Vectors.norm_eq_tsum _
    _ ≤ ∑' k, ∑' h, ‖x h‖ * ‖a (h⁻¹ * k)‖ :=
      (E.summable_rightCoeff x a).tsum_le_tsum (E.rightCoefficient_bound x a)
        (Ell1.summable_conv (u := fun h => ‖x h‖) (v := fun h => ‖a h‖)
          (L1Vectors.summable_norm x) a.summable_norm
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    _ = (∑' h, ‖x h‖) * ∑' h, ‖a h‖ := Ell1.tsum_conv (u := fun h => ‖x h‖)
      (v := fun h => ‖a h‖)
      (L1Vectors.summable_norm x) a.summable_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ = ‖x‖ * ‖a‖ := congrArg₂ (· * ·) (L1Vectors.norm_eq_tsum x).symm (norm_eq_tsum a).symm

def rightOn (x : L1Vectors G E.hilbert.V) : CrossedProduct β →L[𝕜] L1Vectors G E.hilbert.V :=
  ({ toFun := E.rightL1 x
     map_add' := fun a b => by
       apply lp.ext
       funext k
       change E.rightCoefficient x (a + b) k = E.rightCoefficient x a k + E.rightCoefficient x b k
       simp only [rightCoefficient, CrossedProduct.add_apply, map_add, _root_.add_apply]
       exact (E.summable_right x a k).tsum_add (E.summable_right x b k)
     map_smul' := fun r a => by
       apply lp.ext
       funext k
       change E.rightCoefficient x (r • a) k = r • E.rightCoefficient x a k
       simp only [rightCoefficient, CrossedProduct.smul_apply, β.map_smul, map_smul, _root_.smul_apply]
       exact (E.summable_right x a k).tsum_const_smul r } : CrossedProduct β →ₗ[𝕜] L1Vectors G E.hilbert.V
      ).mkContinuous ‖x‖ (E.rightL1_norm_le x)

def rightBy (a : CrossedProduct β) : L1Vectors G E.hilbert.V →L[𝕜] L1Vectors G E.hilbert.V :=
  ({ toFun := fun x => E.rightL1 x a
     map_add' := fun x y => by
       apply lp.ext
       funext k
       change E.rightCoefficient (x + y) a k = E.rightCoefficient x a k + E.rightCoefficient y a k
       change (∑' h, E.hilbert.right (β h (a (h⁻¹ * k))) (x h + y h)) = _
       simp only [rightCoefficient, map_add]
       exact (E.summable_right x a k).tsum_add (E.summable_right y a k)
     map_smul' := fun r x => by
       apply lp.ext
       funext k
       change E.rightCoefficient (r • x) a k = r • E.rightCoefficient x a k
       change (∑' h, E.hilbert.right (β h (a (h⁻¹ * k))) (r • x h)) = _
       simp only [rightCoefficient, map_smul]
       exact (E.summable_right x a k).tsum_const_smul r } :
      L1Vectors G E.hilbert.V →ₗ[𝕜] L1Vectors G E.hilbert.V).mkContinuous ‖a‖
        (fun x => (E.rightL1_norm_le x a).trans_eq (mul_comm _ _))

theorem rightL1_single (x : L1Vectors G E.hilbert.V) (g : G) (a : B) (k : G) :
    E.rightL1 x (single (α := β) g a) k = E.hilbert.right (β (k * g⁻¹) a) (x (k * g⁻¹)) := by
  rw [E.rightL1_apply, rightCoefficient, tsum_eq_single (k * g⁻¹)]
  · simp
  · intro h hh
    have hh' : h⁻¹ * k ≠ g := by
      intro e
      exact hh (by calc h = h * g * g⁻¹ := by simp
                        _ = k * g⁻¹ := by rw [← e, mul_inv_cancel_left])
    simp [single_apply_of_ne hh']

variable [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

omit [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
private theorem rightL1_single_assoc (x : L1Vectors G E.hilbert.V) (g h : G) (a b : B) :
    E.rightL1 (E.rightL1 x (single (α := β) g a)) (single h b) =
      E.rightL1 x (single g a * single h b) := by
  apply lp.ext
  funext k
  simp only [E.rightL1_single, single_mul_single, mul_inv_rev, ← mul_assoc]
  have he : β (k * h⁻¹ * g⁻¹) (a * β g b) = β (k * h⁻¹ * g⁻¹) a * β (k * h⁻¹) b := by
    rw [(β (k * h⁻¹ * g⁻¹)).map_mul, ← β.mul_apply, inv_mul_cancel_right]
  rw [he, E.hilbert.right_mul]

private theorem rightL1_assoc_single (x : L1Vectors G E.hilbert.V) (g : G) (a : B)
    (b : CrossedProduct β) :
    E.rightL1 (E.rightL1 x (single (α := β) g a)) b = E.rightL1 x (single g a * b) := by
  let L := E.rightOn (E.rightL1 x (single (α := β) g a))
  let R := (E.rightOn x).comp (ContinuousLinearMap.mul 𝕜 (CrossedProduct β) (single g a))
  exact CovariantRepresentation.continuousLinear_eq_of_single L R
    (fun h z => E.rightL1_single_assoc x g h a z) b

theorem rightL1_assoc (x : L1Vectors G E.hilbert.V) (a b : CrossedProduct β) :
    E.rightL1 (E.rightL1 x a) b = E.rightL1 x (a * b) := by
  let L := (E.rightBy b).comp (E.rightOn x)
  let R := (E.rightOn x).comp ((ContinuousLinearMap.mul 𝕜 (CrossedProduct β)).flip b)
  exact CovariantRepresentation.continuousLinear_eq_of_single L R
    (fun g v => E.rightL1_assoc_single x g v b) a

end Bost.Analytic.EquivariantHilbertModule
