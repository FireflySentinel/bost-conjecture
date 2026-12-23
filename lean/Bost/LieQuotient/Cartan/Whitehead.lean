module

public import Bost.LieQuotient.Cartan.Bracket
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

@[expose] public section

open Matrix

namespace Bost.LieQuotient.Cartan

variable {n : ℕ}

private noncomputable def kf (c : Br n) : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => LinearMap.trace ℝ (Vec n) ((c u).toLinearMap * (c v).toLinearMap))
    (fun u u' v => by simp [add_mul]) (fun a u v => by simp)
    (fun u v v' => by simp [mul_add]) (fun a u v => by simp)

private theorem kf_apply (c : Br n) (u v : Vec n) :
    kf c u v = LinearMap.trace ℝ (Vec n) ((c u).toLinearMap * (c v).toLinearMap) := rfl

private theorem kf_comm (c : Br n) (u v : Vec n) : kf c u v = kf c v u := by
  rw [kf_apply, kf_apply, LinearMap.trace_mul_comm]

private theorem kf_eq (c : Br n) (u v : Vec n) : kf c u v = u ⬝ᵥ (killingMat c *ᵥ v) := by
  have h : LinearMap.toMatrix₂' ℝ (kf c) = killingMat c := by
    ext i j
    rfl
  rw [← h, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']

private noncomputable def dv (c : Br n) (i : Fin n) : Vec n :=
  (killingMat c)⁻¹ *ᵥ Pi.single i 1

private theorem kf_dv (c : Br n) (hK : (killingMat c).det ≠ 0) (v : Vec n) (i : Fin n) :
    kf c v (dv c i) = v i := by
  rw [kf_eq, dv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK),
    Matrix.one_mulVec, dotProduct_single, mul_one]

private theorem eq_of_kf (c : Br n) (hK : (killingMat c).det ≠ 0) {w w' : Vec n}
    (h : ∀ z, kf c w z = kf c w' z) : w = w' := by
  funext i
  rw [← kf_dv c hK w i, ← kf_dv c hK w' i, h]

private theorem sum_single (v : Vec n) : ∑ k, v k • (Pi.single k 1 : Vec n) = v := by
  simpa using (Pi.basisFun ℝ (Fin n)).sum_repr v

private theorem trace_eq_sum (T : Module.End ℝ (Vec n)) :
    LinearMap.trace ℝ (Vec n) T = ∑ i, T (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix']
  simp [Matrix.trace]

private theorem anti {c : Br n} (hc : ∀ x, c x x = 0) (a b : Vec n) : c a b = -c b a := by
  have h := hc (a + b)
  simp only [map_add, _root_.add_apply, hc, zero_add, add_zero] at h
  linear_combination (norm := module) h

private theorem kf_inv {c : Br n} (hc : IsLieBr c) (x u v : Vec n) :
    kf c (c x u) v = -kf c u (c x v) := by
  have had : ∀ w, (c (c x w)).toLinearMap =
      (c x).toLinearMap * (c w).toLinearMap - (c w).toLinearMap * (c x).toLinearMap := by
    intro w
    refine LinearMap.ext fun z => ?_
    simp only [ContinuousLinearMap.coe_coe, LinearMap.sub_apply, Module.End.mul_apply]
    rw [hc.2 x w z]
    abel
  have hcyc : LinearMap.trace ℝ (Vec n) ((c u).toLinearMap * ((c v).toLinearMap * (c x).toLinearMap)) =
      LinearMap.trace ℝ (Vec n) ((c x).toLinearMap * ((c u).toLinearMap * (c v).toLinearMap)) := by
    rw [← mul_assoc, LinearMap.trace_mul_comm]
  rw [kf_apply, kf_apply, had, had, sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc,
    hcyc]
  ring

private theorem sum_kf_dv (c : Br n) (hK : (killingMat c).det ≠ 0) (v : Vec n) :
    ∑ k, kf c v (Pi.single k 1) • dv c k = v := by
  refine eq_of_kf c hK fun z => ?_
  conv_rhs => rw [← sum_single z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [kf_comm c (dv c k), kf_dv c hK, mul_comm]

private theorem casimir {c : Br n} (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0) (y : Vec n) :
    ∑ i, c (Pi.single i 1) (c (dv c i) y) = y := by
  refine eq_of_kf c hK fun z => ?_
  have h : ∀ i, kf c (c (Pi.single i 1) (c (dv c i) y)) z = c y (c z (Pi.single i 1)) i := by
    intro i
    rw [kf_inv hc, anti hc.1 (dv c i) y, LinearMap.map_neg₂, kf_inv hc, kf_comm c (dv c i),
      kf_dv c hK, anti hc.1 (Pi.single i 1) z, map_neg, Pi.neg_apply]
    simp only [neg_neg]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => h i,
    kf_apply, trace_eq_sum]
  rfl

private theorem casimir_inv {c : Br n} (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0)
    (L : Vec n →L[ℝ] Vec n) (x : Vec n) :
    ∑ i, c (c x (Pi.single i 1)) (L (dv c i)) + ∑ i, c (Pi.single i 1) (L (c x (dv c i))) = 0 := by
  have h1 : ∀ i, c (c x (Pi.single i 1)) (L (dv c i)) =
      ∑ k, c x (Pi.single i 1) k • c (Pi.single k 1) (L (dv c i)) := by
    intro i
    conv_lhs => rw [← sum_single (c x (Pi.single i 1))]
    simp only [map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply]
  have h2 : ∀ i, c (Pi.single i 1) (L (c x (dv c i))) =
      ∑ k, kf c (c x (dv c i)) (Pi.single k 1) • c (Pi.single i 1) (L (dv c k)) := by
    intro i
    conv_lhs => rw [← sum_kf_dv c hK (c x (dv c i))]
    simp only [map_sum, map_smul]
  have h3 : ∑ i, ∑ k, kf c (c x (dv c i)) (Pi.single k 1) • c (Pi.single i 1) (L (dv c k)) =
      ∑ i, ∑ k, (-c x (Pi.single i 1) k) • c (Pi.single k 1) (L (dv c i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [kf_inv hc, kf_comm, kf_dv c hK]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i, h3,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [neg_smul, add_neg_cancel]

theorem exists_infAct_eq (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0) (φ : Br n)
    (hφ : ∀ x, φ x x = 0)
    (hcoc : ∀ x y z, φ x (c y z) + c x (φ y z) - φ (c x y) z - c (φ x y) z - φ y (c x z) -
      c y (φ x z) = 0) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, infAct X c = φ := by
  let f : Vec n →ₗ[ℝ] Vec n :=
    ∑ i, (c (Pi.single i 1)).toLinearMap ∘ₗ (φ (dv c i)).toLinearMap
  have hM : ∀ v, (-LinearMap.toMatrix' f) *ᵥ v = -∑ i, c (Pi.single i 1) (φ (dv c i) v) := by
    intro v
    rw [Matrix.neg_mulVec, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    simp [f]
  refine ⟨-LinearMap.toMatrix' f, ?_⟩
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  rw [infAct_apply, hM, hM, hM]
  simp only [map_neg, _root_.neg_apply, map_sum, _root_.sum_apply]
  have hA1 : ∑ i, c x (c (Pi.single i 1) (φ (dv c i) y)) =
      ∑ i, c (c x (Pi.single i 1)) (φ (dv c i) y) +
        ∑ i, c (Pi.single i 1) (c x (φ (dv c i) y)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hc.2 _ _ _
  have hA2 : ∑ i, c (c (Pi.single i 1) (φ (dv c i) x)) y =
      -∑ i, c (c y (Pi.single i 1)) (φ (dv c i) x) +
        ∑ i, c (Pi.single i 1) (c (φ (dv c i) x) y) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [anti hc.1 (c (Pi.single i 1) (φ (dv c i) x)) y, hc.2 y, anti hc.1 (φ (dv c i) x) y,
      map_neg]
    abel
  have hT3 : ∑ i, c (c x (Pi.single i 1)) (φ (dv c i) y) =
      ∑ i, c (Pi.single i 1) (φ (c (dv c i) x) y) := by
    have h := casimir_inv hc hK (φ.flip y) x
    simp only [ContinuousLinearMap.flip_apply] at h
    have h' : ∑ i, c (Pi.single i 1) (φ (c (dv c i) x) y) =
        -∑ i, c (Pi.single i 1) (φ (c x (dv c i)) y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [anti hc.1 (dv c i) x, map_neg, _root_.neg_apply, map_neg]
    rw [h']
    linear_combination (norm := module) h
  have hT5 : -∑ i, c (c y (Pi.single i 1)) (φ (dv c i) x) =
      ∑ i, c (Pi.single i 1) (φ x (c (dv c i) y)) := by
    have h := casimir_inv hc hK (φ.flip x) y
    simp only [ContinuousLinearMap.flip_apply] at h
    have h' : ∑ i, c (Pi.single i 1) (φ x (c (dv c i) y)) =
        ∑ i, c (Pi.single i 1) (φ (c y (dv c i)) x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [anti hφ x (c (dv c i) y), anti hc.1 (dv c i) y]
      simp only [map_neg, _root_.neg_apply, neg_neg]
    rw [h']
    linear_combination (norm := module) -h
  have H0 : ∑ i, c (Pi.single i 1) (φ (dv c i) (c x y)) +
      ∑ i, c (Pi.single i 1) (c (dv c i) (φ x y)) -
      ∑ i, c (Pi.single i 1) (φ (c (dv c i) x) y) -
      ∑ i, c (Pi.single i 1) (c (φ (dv c i) x) y) -
      ∑ i, c (Pi.single i 1) (φ x (c (dv c i) y)) -
      ∑ i, c (Pi.single i 1) (c x (φ (dv c i) y)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (c (Pi.single i 1)) (hcoc (dv c i) x y)
    simpa only [map_add, map_sub, map_zero] using h
  have C1 := casimir hc hK (φ x y)
  linear_combination (norm := module) hA1 + hA2 + hT3 + hT5 - H0 + C1

theorem exists_adMat_eq (c : Br n) (hc : IsLieBr c) (hK : (killingMat c).det ≠ 0)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : infAct X c = 0) : ∃ y : Vec n, adMat c y = X := by
  have hD : ∀ u v, X *ᵥ c u v = c (X *ᵥ u) v + c u (X *ᵥ v) := by
    intro u v
    have h := congrArg (fun f : Br n => f u v) hX
    simp only [infAct_apply, _root_.zero_apply] at h
    linear_combination (norm := module) h
  have key : ∀ v, c v (∑ i, c (Pi.single i 1) (X *ᵥ dv c i)) = X *ᵥ v := by
    intro v
    have hJ : ∀ i, c v (c (Pi.single i 1) (X *ᵥ dv c i)) =
        c (c v (Pi.single i 1)) (X *ᵥ dv c i) + c (Pi.single i 1) (X *ᵥ c v (dv c i)) +
          c (Pi.single i 1) (c (dv c i) (X *ᵥ v)) := by
      intro i
      have h := hD v (dv c i)
      rw [anti hc.1 (X *ᵥ v) (dv c i)] at h
      have h' : c v (X *ᵥ dv c i) = X *ᵥ c v (dv c i) + c (dv c i) (X *ᵥ v) := by
        linear_combination (norm := module) -h
      rw [hc.2 v (Pi.single i 1) (X *ᵥ dv c i), h', map_add]
      abel
    have hC2 := casimir_inv hc hK (mulL X) v
    simp only [mulL_apply] at hC2
    rw [map_sum, Finset.sum_congr rfl fun i _ => hJ i, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hC2, zero_add, casimir hc hK]
  refine ⟨-∑ i, c (Pi.single i 1) (X *ᵥ dv c i), ?_⟩
  have h : (c (-∑ i, c (Pi.single i 1) (X *ᵥ dv c i))).toLinearMap = Matrix.toLin' X := by
    refine LinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.coe_coe, map_neg, _root_.neg_apply,
      ← anti hc.1, key, Matrix.toLin'_apply]
  rw [adMat, h, LinearMap.toMatrix'_toLin']

end Bost.LieQuotient.Cartan
