module

public import Bost.RealComplex.ClutchCube

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] {M : Type}

def rotU (c s : ℂ) (h : c * c + s * s = 1) : Gm (J ⊕ J) where
  val := fromBlocks (c • 1) (-(s • 1)) (s • 1) (c • 1)
  inv := fromBlocks (c • 1) (s • 1) (-(s • 1)) (c • 1)
  val_inv := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul] <;>
      match_scalars <;> first | linear_combination h | linear_combination -h | ring1
  inv_val := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul] <;>
      match_scalars <;> first | linear_combination h | linear_combination -h | ring1

def rot (θ : I) : Gm (J ⊕ J) :=
  rotU (Real.cos (Real.pi / 2 * θ)) (Real.sin (Real.pi / 2 * θ)) (by
    exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * θ)] :
      Real.cos (Real.pi / 2 * θ) * Real.cos (Real.pi / 2 * θ) +
        Real.sin (Real.pi / 2 * θ) * Real.sin (Real.pi / 2 * θ) = 1))

theorem continuous_rot : Continuous (rot (J := J)) := by
  have hc : Continuous fun θ : I => (Real.cos (Real.pi / 2 * θ) : ℂ) := by fun_prop
  have hs : Continuous fun θ : I => (Real.sin (Real.pi / 2 * θ) : ℂ) := by fun_prop
  exact Units.continuous_iff.mpr
    ⟨(hc.smul continuous_const).matrix_fromBlocks (hs.smul continuous_const).neg
        (hs.smul continuous_const) (hc.smul continuous_const),
      (hc.smul continuous_const).matrix_fromBlocks (hs.smul continuous_const)
        (hs.smul continuous_const).neg (hc.smul continuous_const)⟩

theorem rot_zero : rot (J := J) 0 = 1 := by
  apply Units.ext
  simp [rot, rotU, fromBlocks_one]

theorem rot_one_conj (v : Gm J) :
    rot (1 : I) * blockUnit v 1 * (rot (1 : I))⁻¹ = blockUnit 1 v := by
  apply Units.ext
  change fromBlocks _ _ _ _ * fromBlocks v.val 0 0 (1 : Matrix J J ℂ) * fromBlocks _ _ _ _ =
    fromBlocks (1 : Matrix J J ℂ) 0 0 v.val
  simp [fromBlocks_multiply]

theorem delta_mul (F V : C((M → I), Gm J)) (hF : ∀ x ∈ Cube.boundary M, F x = 1)
    (H : ∀ x ∈ Cube.boundary M, (F * V) x = V x) :
    Stably (delta (F * V) V H) (delta F 1 hF) := by
  have h₁ : ∀ x ∈ Cube.boundary M, blockMap (F * V) 1 x = blockMap V (1 : C((M → I), Gm J)) x :=
    fun x hx => congrArg (fun g => blockUnit g (1 : Gm J)) (H x hx)
  have h₂ : ∀ x ∈ Cube.boundary M, blockMap F V x = blockMap (1 : C((M → I), Gm J)) V x :=
    fun x hx => congrArg (fun g => blockUnit g (V x)) (hF x hx)
  refine ((delta_sum (F * V) V 1 H h₁).symm.trans
    (Stably.of_homotopic ?_)).trans (delta_sum F 1 V hF h₂)
  let R : C(I × (M → I), Gm (J ⊕ J)) := ⟨fun z => rot z.1, continuous_rot.comp continuous_fst⟩
  let A : C(I × (M → I), Gm (J ⊕ J)) := ⟨fun z => blockUnit (F z.2) 1,
    continuous_blockUnit (F.continuous.comp continuous_snd) continuous_const⟩
  let B : C(I × (M → I), Gm (J ⊕ J)) := ⟨fun z => blockUnit (V z.2) 1,
    continuous_blockUnit (V.continuous.comp continuous_snd) continuous_const⟩
  let Ri : C(I × (M → I), Gm (J ⊕ J)) :=
    ⟨fun z => (rot z.1)⁻¹, (continuous_rot.comp continuous_fst).inv⟩
  have hA (t : I) (x : M → I) (hx : x ∈ Cube.boundary M) : A (t, x) = 1 := by
    change blockUnit (F x) 1 = 1
    rw [hF x hx]
    exact Units.ext fromBlocks_one
  have e₀ (x : M → I) : (A * (R * B * Ri)) (0, x) = blockMap (F * V) 1 x := by
    change blockUnit (F x) 1 * (rot 0 * blockUnit (V x) 1 * (rot 0)⁻¹) = blockUnit (F x * V x) 1
    rw [rot_zero, one_mul, inv_one, mul_one]
    apply Units.ext
    change fromBlocks (F x).val 0 0 1 * fromBlocks (V x).val 0 0 1 = fromBlocks _ 0 0 1
    simp [fromBlocks_multiply]
  have f₀ (x : M → I) : (R * B * Ri) (0, x) = blockMap V 1 x := by
    change rot 0 * blockUnit (V x) 1 * (rot 0)⁻¹ = blockUnit (V x) 1
    rw [rot_zero, one_mul, inv_one, mul_one]
  have e₁ (x : M → I) : (A * (R * B * Ri)) (1, x) = blockMap F V x := by
    change blockUnit (F x) 1 * (rot 1 * blockUnit (V x) 1 * (rot 1)⁻¹) = blockUnit (F x) (V x)
    rw [rot_one_conj]
    apply Units.ext
    change fromBlocks (F x).val 0 0 1 * fromBlocks 1 0 0 (V x).val = fromBlocks _ 0 0 _
    simp [fromBlocks_multiply]
  have f₁ (x : M → I) : (R * B * Ri) (1, x) = blockMap 1 V x := rot_one_conj (V x)
  refine delta_hom (A * (R * B * Ri)) (R * B * Ri) (fun t x hx => ?_) (fun x => ?_) (fun x => ?_)
  · change A (t, x) * (R * B * Ri) (t, x) = (R * B * Ri) (t, x)
    rw [hA t x hx, one_mul]
  · change difference (bd (blockMap (F * V) 1 (fstCoords x)).val
        (blockMap (F * V) 1 (fstCoords x))⁻¹.val _)
      (bd (blockMap V 1 (fstCoords x)).val (blockMap V 1 (fstCoords x))⁻¹.val _) =
      difference (bd ((A * (R * B * Ri)) (0, fstCoords x)).val
        ((A * (R * B * Ri)) (0, fstCoords x))⁻¹.val _)
      (bd ((R * B * Ri) (0, fstCoords x)).val ((R * B * Ri) (0, fstCoords x))⁻¹.val _)
    rw [e₀, f₀]
    rfl
  · change difference (bd (blockMap F V (fstCoords x)).val (blockMap F V (fstCoords x))⁻¹.val _)
      (bd (blockMap 1 V (fstCoords x)).val (blockMap 1 V (fstCoords x))⁻¹.val _) =
      difference (bd ((A * (R * B * Ri)) (1, fstCoords x)).val
        ((A * (R * B * Ri)) (1, fstCoords x))⁻¹.val _)
      (bd ((R * B * Ri) (1, fstCoords x)).val ((R * B * Ri) (1, fstCoords x))⁻¹.val _)
    rw [e₁, f₁]
    rfl

def swapB (J : Type) [DecidableEq J] : Matrix (J ⊕ J) (J ⊕ J) ℂ := fromBlocks 0 1 1 0

theorem swapB_sq : swapB J * swapB J = 1 := by
  simp [swapB, fromBlocks_multiply, fromBlocks_one]

theorem swapB_conj : swapB J * base J ℂ * swapB J = 1 - base J ℂ := by
  simp only [swapB, base, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, add_zero]
  rw [← fromBlocks_one]
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero, add_neg_cancel]

theorem delta_one (F : C((M → I), Gm J)) (hF : ∀ x ∈ Cube.boundary M, F x = 1) :
    Stably (delta F 1 hF) (dcube F hF) := by
  let e := base J ℂ
  let il := interleave J J
  let P : Matrix ((J ⊕ J) ⊕ (J ⊕ J)) ((J ⊕ J) ⊕ (J ⊕ J)) ℂ :=
    (1 : Matrix ((J ⊕ J) ⊕ (J ⊕ J)) ((J ⊕ J) ⊕ (J ⊕ J)) ℂ).submatrix il.symm id
  let Pi : Matrix ((J ⊕ J) ⊕ (J ⊕ J)) ((J ⊕ J) ⊕ (J ⊕ J)) ℂ :=
    (1 : Matrix ((J ⊕ J) ⊕ (J ⊕ J)) ((J ⊕ J) ⊕ (J ⊕ J)) ℂ).submatrix id il.symm
  have hPPi : Pi * P = 1 := by
    change (1 : Matrix _ _ ℂ).submatrix id il.symm * (1 : Matrix _ _ ℂ).submatrix il.symm id = 1
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  have hPPi' : P * Pi = 1 := mul_eq_one_comm.mp hPPi
  have hconj (R : Matrix ((J ⊕ J) ⊕ (J ⊕ J)) ((J ⊕ J) ⊕ (J ⊕ J)) ℂ) :
      P * R * Pi = R.submatrix il.symm il.symm := by
    change (1 : Matrix _ _ ℂ).submatrix il.symm (Equiv.refl _) * R *
      (1 : Matrix _ _ ℂ).submatrix (Equiv.refl _) il.symm = _
    rw [one_submatrix_mul, mul_submatrix_one]
    rfl
  let S : Matrix ((J ⊕ J) ⊕ (J ⊕ J)) ((J ⊕ J) ⊕ (J ⊕ J)) ℂ := fromBlocks 1 0 0 (swapB J)
  have hS : S * S = 1 := by simp [S, fromBlocks_multiply, swapB_sq, fromBlocks_one]
  let T := turn (1 - e)
  let Ti := turn (-(1 - e))
  have hT : T * Ti = 1 := (turn_inv _).1
  let G := T * S * P
  let Gi := Pi * S * Ti
  have hG : G * Gi = 1 := by
    change T * S * P * (Pi * S * Ti) = 1
    calc
      _ = T * S * (P * Pi) * S * Ti := by simp only [Matrix.mul_assoc]
      _ = T * (S * S) * Ti := by rw [hPPi', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS, Matrix.mul_one, hT]
  have hb (b : Matrix (J ⊕ J) (J ⊕ J) ℂ) :
      G * ((fromBlocks b 0 0 e).submatrix il il) * Gi = difference b e := by
    have h1 : P * ((fromBlocks b 0 0 e).submatrix il il) * Pi = fromBlocks b 0 0 e := by
      rw [hconj, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    have h2 : S * fromBlocks b 0 0 e * S = fromBlocks b 0 0 (1 - e) := by
      simp only [S, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
        Matrix.mul_one, add_zero, zero_add]
      rw [swapB_conj]
    calc
      _ = T * (S * (P * ((fromBlocks b 0 0 e).submatrix il il) * Pi) * S) * Ti := by
        simp only [G, Gi, Matrix.mul_assoc]
      _ = _ := by rw [h1, h2]; rfl
  have he : e * e = e := base_idem' J ℂ
  have hcomm : G * base (J ⊕ J) ℂ = base (J ⊕ J) ℂ * G := by
    have hr : (fromBlocks e 0 0 e).submatrix il il = base (J ⊕ J) ℂ :=
      congrArg Subtype.val (blockSum_ref (A := ℂ) (ι := J) (κ := J))
    have h : G * base (J ⊕ J) ℂ * Gi = base (J ⊕ J) ℂ := by
      have h' := hb e
      rw [hr, difference_self e he] at h'
      exact h'
    calc
      _ = G * base (J ⊕ J) ℂ * (Gi * G) := by rw [mul_eq_one_comm.mp hG, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h]
  refine (Stably.of_homotopic (conj_const (D := ℂ)
    (p := Cubes.right J (dcube F hF)) (q := delta F 1 hF) G Gi hG hcomm (fun x => ?_))).symm.trans
    (Stably.of_expands (Cubes.Expands.right_block _)).symm
  change difference (bmc F x) (bmc 1 x) = G * ((fromBlocks (bmc F x) 0 0 e).submatrix il il) * Gi
  rw [bmc_one, hb]

end Bost.RealComplex
