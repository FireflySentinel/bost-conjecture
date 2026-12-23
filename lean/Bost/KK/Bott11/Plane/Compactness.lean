module

public import Bost.KK.Bott11.Plane.Operator

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Plane

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type) [RCLike 𝕜]

theorem opMatrix_compact {T : Spin → Spin → Op 𝕜} (hT : ∀ i j, IsCompactOperator (T i j)) :
    IsCompactOperator (opMatrix T : SOp 𝕜) := by
  let p (j : Spin) : HS 𝕜 →L[𝕜] EucL2 𝕜 := PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Spin => EucL2 𝕜) j
  let e : (Spin → EucL2 𝕜) →L[𝕜] HS 𝕜 :=
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Spin => EucL2 𝕜)).symm.toContinuousLinearMap
  let ι (i : Spin) : EucL2 𝕜 →L[𝕜] HS 𝕜 :=
    e.comp (ContinuousLinearMap.single 𝕜 (fun _ : Spin => EucL2 𝕜) i)
  have h : (opMatrix T : SOp 𝕜) = ∑ i, ∑ j, (ι i).comp ((T i j).comp (p j)) := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun k => ?_
    rw [opMatrix_apply]
    simp only [sum_apply]
    change _ = p k (∑ i, ∑ j, ι i (T i j (p j x)))
    simp only [map_sum]
    change _ = ∑ i, ∑ j, Pi.single (M := fun _ : Spin => EucL2 𝕜) i (T i j (x j)) k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_pi_single]
    simp
  rw [h]
  change _ ∈ compactOperator (RingHom.id 𝕜) (HS 𝕜) (HS 𝕜)
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    ((hT i j).comp_clm (p j)).clm_comp (ι i)

theorem tensorMat_compact (A : Matrix Spin Spin 𝕜) {T : Op 𝕜} (hT : IsCompactOperator T) :
    IsCompactOperator (tensorMat 𝕜 A T : SOp 𝕜) :=
  opMatrix_compact 𝕜 fun i j => hT.smul (A i j)

theorem neg_commutator_compact (x m : Op 𝕜) (h : IsCompactOperator (x * m - m * x : Op 𝕜)) :
    IsCompactOperator ((-x) * m - m * (-x) : Op 𝕜) := by
  have e : (-x) * m - m * (-x) = -(x * m - m * x) :=
    ContinuousLinearMap.ext fun v => by
      change -x (m v) - m (-x v) = -(x (m v) - m (x v))
      rw [map_neg]
      abel
  rw [e]
  exact h.neg

theorem entry_commutator_even (f : Euc →ᵇ 𝕜) (hf : Vanishes f) (he : mirrored 𝕜 f = f)
    (x : Op 𝕜) (hx : IsCompactOperator (x * mulOp f - mulOp f * x : Op 𝕜)) :
    IsCompactOperator ((x + coord 𝕜 1 * reflect 𝕜) * mulOp f -
      mulOp f * (x + coord 𝕜 1 * reflect 𝕜) : Op 𝕜) := by
  have hm : reflect 𝕜 * mulOp f = mulOp f * reflect 𝕜 :=
    (reflect_mul_mulOp 𝕜 f).trans (by rw [he])
  rw [even_identity x (coord 𝕜 1) (reflect 𝕜) (mulOp f) hm]
  exact hx.add ((coord_commutator_compact 𝕜 1 f hf).comp_clm (reflect 𝕜))

theorem entry_commutator_odd (f : Euc →ᵇ 𝕜) (hf : Vanishes f) (ho : mirrored 𝕜 f = -f)
    (x : Op 𝕜) (hr : reflect 𝕜 * x = x * reflect 𝕜)
    (hx : IsCompactOperator (x * mulOp f - mulOp f * x : Op 𝕜)) :
    IsCompactOperator ((x + coord 𝕜 1 * reflect 𝕜) * (mulOp f * reflect 𝕜) -
      mulOp f * reflect 𝕜 * (x + coord 𝕜 1 * reflect 𝕜) : Op 𝕜) := by
  have hm : reflect 𝕜 * mulOp f = -(mulOp f * reflect 𝕜) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change reflect 𝕜 (mulOp f v) = -mulOp f (reflect 𝕜 v)
    rw [reflect_mulOp, ho, show mulOp (-f) = -mulOp f from map_neg mulOpCLM f]
    rfl
  rw [odd_identity x (coord 𝕜 1) (reflect 𝕜) (mulOp f) (reflect_square 𝕜) hm hr
    (reflect_mul_one 𝕜)]
  exact (hx.comp_clm (reflect 𝕜)).sub (coord_commutator_compact 𝕜 1 f hf)

theorem reflect_mul_neg_zero : reflect 𝕜 * -coord 𝕜 0 = -coord 𝕜 0 * reflect 𝕜 :=
  ContinuousLinearMap.ext fun v => by
    change reflect 𝕜 (-coord 𝕜 0 v) = -coord 𝕜 0 (reflect 𝕜 v)
    rw [map_neg, reflect_coord_zero]

theorem F_commutator (A : Op 𝕜) :
    F 𝕜 * tensorMat 𝕜 1 A - tensorMat 𝕜 1 A * F 𝕜 =
      tensorMat 𝕜 (lowerUnit 𝕜) (lowerEntry 𝕜 * A - A * lowerEntry 𝕜) +
        tensorMat 𝕜 (upperUnit 𝕜) (upperEntry 𝕜 * A - A * upperEntry 𝕜) := by
  rw [F, add_mul, mul_add, tensorMat_mul, tensorMat_mul, tensorMat_mul, tensorMat_mul, mul_one,
    one_mul, mul_one, one_mul, tensorMat_sub_right, tensorMat_sub_right]
  abel

theorem F_commutator_compact (A : Op 𝕜)
    (hl : IsCompactOperator (lowerEntry 𝕜 * A - A * lowerEntry 𝕜 : Op 𝕜))
    (hu : IsCompactOperator (upperEntry 𝕜 * A - A * upperEntry 𝕜 : Op 𝕜)) :
    IsCompactOperator (F 𝕜 * tensorMat 𝕜 1 A - tensorMat 𝕜 1 A * F 𝕜 : SOp 𝕜) := by
  rw [F_commutator]
  exact (tensorMat_compact 𝕜 _ hl).add (tensorMat_compact 𝕜 _ hu)

theorem rep_defect_compact (f : Euc →ᵇ 𝕜) (hf : Vanishes f) :
    IsCompactOperator (rep 𝕜 f * (1 - F 𝕜 * F 𝕜) : SOp 𝕜) := by
  rw [F_square, sub_sub_cancel, rep, tensorMat_mul, one_mul]
  exact tensorMat_compact 𝕜 1 (qCoord_local_compact 𝕜 1 zero_lt_one f hf)

theorem rep_reflection_defect_compact (f : Euc →ᵇ 𝕜) (hf : Vanishes f) :
    IsCompactOperator (rep 𝕜 f * reflection 𝕜 * (1 - F 𝕜 * F 𝕜) : SOp 𝕜) := by
  have h : reflect 𝕜 * qCoord 𝕜 1 zero_lt_one = qCoord 𝕜 1 zero_lt_one * reflect 𝕜 :=
    ContinuousLinearMap.ext fun x => reflect_qCoord 𝕜 1 zero_lt_one x
  rw [F_square, sub_sub_cancel, rep, reflection, tensorMat_mul, tensorMat_mul, one_mul, one_mul,
    mul_assoc, h, ← mul_assoc]
  exact tensorMat_compact 𝕜 1
    ((qCoord_local_compact 𝕜 1 zero_lt_one f hf).comp_clm (reflect 𝕜))

theorem F_rep_compact (f : Euc →ᵇ 𝕜) (hf : Vanishes f) (he : mirrored 𝕜 f = f) :
    IsCompactOperator (F 𝕜 * rep 𝕜 f - rep 𝕜 f * F 𝕜 : SOp 𝕜) :=
  have h := coord_commutator_compact 𝕜 0 f hf
  F_commutator_compact 𝕜 _ (entry_commutator_even 𝕜 f hf he _ h)
    (entry_commutator_even 𝕜 f hf he _ (neg_commutator_compact 𝕜 _ _ h))

theorem F_rep_reflection_compact (f : Euc →ᵇ 𝕜) (hf : Vanishes f) (ho : mirrored 𝕜 f = -f) :
    IsCompactOperator
      (F 𝕜 * (rep 𝕜 f * reflection 𝕜) - rep 𝕜 f * reflection 𝕜 * F 𝕜 : SOp 𝕜) := by
  have e : rep 𝕜 f * reflection 𝕜 = tensorMat 𝕜 1 (mulOp f * reflect 𝕜) := by
    rw [rep, reflection, tensorMat_mul, one_mul]
  have h := coord_commutator_compact 𝕜 0 f hf
  rw [e]
  exact F_commutator_compact 𝕜 _
    (entry_commutator_odd 𝕜 f hf ho _ (reflect_mul_zero 𝕜) h)
    (entry_commutator_odd 𝕜 f hf ho _ (reflect_mul_neg_zero 𝕜) (neg_commutator_compact 𝕜 _ _ h))

end Bost.KK.Bott11.Plane
