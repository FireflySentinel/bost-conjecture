module

public import Bost.RealComplex.Octonion
public import Bost.KK.BottMatrix

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [NormedAlgebra ℝ D]
    [IsScalarTower ℝ ℂ D]
    {ι : Type} [Fintype ι] [DecidableEq ι] {N : Type}

def gB (c : ℕ) : Fin 2 × Fin c ≃ Fin c ⊕ Fin c :=
  (Equiv.prodCongr finTwoEquiv (Equiv.refl _)).trans (Equiv.boolProdEquivSum _)

theorem comp_gB {c : ℕ} (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin c) (Fin c) ℂ)) :
    (Matrix.comp _ _ _ _ _ M).submatrix (gB c).symm (gB c).symm =
      fromBlocks (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> rfl

theorem cl_comp {c : ℕ} (a a' : Matrix (Fin c) (Fin c) ℂ) :
    (Matrix.comp _ _ _ _ _ (Bost.clutch a a')).submatrix (gB c).symm (gB c).symm = cl a a' := by
  let φ : Matrix (Fin 2) (Fin 2) (Matrix (Fin c) (Fin c) ℂ) →+*
      Matrix (Fin c ⊕ Fin c) (Fin c ⊕ Fin c) ℂ :=
    (Matrix.reindexAlgEquiv ℂ ℂ (gB c)).toRingEquiv.toRingHom.comp
      (Matrix.compRingEquiv (Fin 2) (Fin c) ℂ).toRingHom
  have hφ (x y z w : Matrix (Fin c) (Fin c) ℂ) : φ !![x, y; z, w] = fromBlocks x y z w := by
    change (Matrix.comp _ _ _ _ _ !![x, y; z, w]).submatrix (gB c).symm (gB c).symm = _
    rw [comp_gB]
    rfl
  have hw : φ (wMat a a') = wm a a' := by
    unfold wMat wm
    simp only [map_mul, hφ, fromBlocks_multiply, two_smul]
    congr 1 <;> noncomm_ring
  have hwi : φ (wInv a a') = wi a a' := by
    unfold wInv wi
    simp only [map_mul, hφ, fromBlocks_multiply, two_smul]
    congr 1 <;> noncomm_ring
  change φ (Bost.clutch a a') = cl a a'
  rw [Bost.clutch, map_mul, map_mul, hw, hwi, hφ]
  rfl

omit [NormedAlgebra ℝ D] [IsScalarTower ℝ ℂ D] in
theorem susp_of {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NormedAlgebra 𝕜 D] {c : ℕ}
    (g : BI 𝕜 ≃ Fin c ⊕ Fin c) (Y : Cubes ℂ (Fin c) (B 𝕜))
    (h : ∀ (x : N ⊕ B 𝕜 → I) (q : Matrix (ι ⊕ ι) (ι ⊕ ι) D),
      productMat (expand 1 fun i => x (.inr i)) q =
        (mix q (Y (fun i => x (.inr i))).val (base (Fin c) ℂ)).submatrix
          ((Equiv.refl (ι ⊕ ι)).prodCongr g) ((Equiv.refl (ι ⊕ ι)).prodCongr g))
    (p : Cubes D ι N) :
    Cubes.susp (𝕜 := 𝕜) p =
      Cubes.inCoords ((Equiv.refl (ι ⊕ ι)).prodCongr g.symm) (tens p Y) := by
  refine GenLoop.ext _ _ fun x => Subtype.ext ?_
  change difference (productMat (expand 1 fun i => x (.inr i)) (p fun i => x (.inl i)).val)
      (productMat (expand 1 fun i => x (.inr i)) (base ι D)) =
    (difference (mix (p fun i => x (.inl i)).val (Y (fun i => x (.inr i))).val (base (Fin c) ℂ))
      (mix (base ι D) (Y (fun i => x (.inr i))).val (base (Fin c) ℂ))).submatrix
        (pair ((Equiv.refl (ι ⊕ ι)).prodCongr g)) (pair ((Equiv.refl (ι ⊕ ι)).prodCongr g))
  rw [h x, h x, difference_reindex]

def yOne : Cubes ℂ (Fin 1) (B ℂ) := qcube oneL isCliff_one

def yOct : Cubes ℂ (Fin 8) (B ℝ) := qcube Loct isCliff_oct

theorem oct_sum (a : ℝ) (b : Fin 7 → ℝ) :
    (Bott.oct a b).map Complex.ofRealHom = (a : ℂ) • 1 + lin Loct b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bott.oct, lin, Loct, octG, Fin.sum_univ_seven]

omit [NormedAlgebra ℝ D] [IsScalarTower ℝ ℂ D] in
theorem susp_complex (p : Cubes D ι N) :
    Cubes.susp (𝕜 := ℂ) p =
      Cubes.inCoords ((Equiv.refl (ι ⊕ ι)).prodCongr (gB 1).symm) (tens p yOne) := by
  refine susp_of (𝕜 := ℂ) (gB 1) yOne (fun x q => ?_) p
  let v : B ℂ → ℝ := expand 1 fun i => x (.inr i)
  let w : Fin 1 → I := fstCoords fun i => x (.inr i)
  let l := lam (x (.inr (.inr ())))
  have hr : (coord ℂ v).1 = cubeVec w := by
    funext i
    change 2 * ((2 * (x (.inr (.inl i)) : ℝ) - 1) * 1) = 2 * (2 * (x (.inr (.inl i)) : ℝ) - 1)
    rw [mul_one]
  have ht : ramp (-(coord ℂ v).2) = l := by
    change ramp (-(2 * ((2 * (x (.inr (.inr ())) : ℝ) - 1) * 1))) = _
    rw [mul_one]
    rfl
  have hU : (BottData.Y (𝕜 := ℂ) (cubeVec w) : Matrix (Fin 1) (Fin 1) ℂ) =
      (cunit oneL isCliff_one w).val := by
    ext (i : Fin 1) (j : Fin 1)
    obtain rfl := Subsingleton.elim i j
    change Bott.circle (cubeVec w) =
      ((Bott.u (cubeVec w) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
        lin oneL (Bott.y (cubeVec w))) i i
    simp [Bott.circle, lin, oneL]
  have hV : (BottData.Y' (𝕜 := ℂ) (cubeVec w) : Matrix (Fin 1) (Fin 1) ℂ) =
      (cunit oneL isCliff_one w)⁻¹.val := by
    ext (i : Fin 1) (j : Fin 1)
    obtain rfl := Subsingleton.elim i j
    change star (Bott.circle (cubeVec w)) =
      ((Bott.u (cubeVec w) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        lin oneL (Bott.y (cubeVec w))) i i
    simp [Bott.circle, lin, oneL, sub_eq_add_neg]
  have hE : bottE ℂ (coord ℂ v) =
      ((yOne fun i => x (.inr i)).val).submatrix (gB 1) (gB 1) := by
    have h : (yOne fun i => x (.inr i)).val =
        (bottE ℂ (coord ℂ v)).submatrix (gB 1).symm (gB 1).symm := by
      change cl (1 + (l : ℂ) • ((cunit oneL isCliff_one w).val - 1))
          (1 + (l : ℂ) • ((cunit oneL isCliff_one w)⁻¹.val - 1)) = _
      unfold bottE
      rw [hr, ht, hU, hV]
      exact (cl_comp _ _).symm
    rw [h, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have h0 : bottE0 ℂ = (base (Fin 1) ℂ).submatrix (gB 1) (gB 1) := by
    apply Matrix.ext
    rintro ⟨a, i⟩ ⟨b, j⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i j
    fin_cases a <;> fin_cases b <;> rfl
  change skron q (bottE ℂ (coord ℂ v)) + skron (1 - q) (bottE0 ℂ) = _
  rw [hE, h0]
  rfl

theorem susp_real (p : Cubes D ι N) :
    Cubes.susp (𝕜 := ℝ) p =
      Cubes.inCoords ((Equiv.refl (ι ⊕ ι)).prodCongr (gB 8).symm) (tens p yOct) := by
  refine susp_of (𝕜 := ℝ) (gB 8) yOct (fun x q => ?_) p
  let v : B ℝ → ℝ := expand 1 fun i => x (.inr i)
  let w : Fin 7 → I := fstCoords fun i => x (.inr i)
  let l := lam (x (.inr (.inr ())))
  let E : Matrix (BI ℝ) (BI ℝ) ℂ := (bottE ℝ (coord ℝ v)).map Complex.ofRealHom
  have hr : (coord ℝ v).1 = cubeVec w := by
    funext i
    change 2 * ((2 * (x (.inr (.inl i)) : ℝ) - 1) * 1) = 2 * (2 * (x (.inr (.inl i)) : ℝ) - 1)
    rw [mul_one]
  have ht : ramp (-(coord ℝ v).2) = l := by
    change ramp (-(2 * ((2 * (x (.inr (.inr ())) : ℝ) - 1) * 1))) = _
    rw [mul_one]
    rfl
  let Y : Matrix (Fin 8) (Fin 8) ℝ := Bott.oct (Bott.u (cubeVec w)) (Bott.y (cubeVec w))
  have hU : Y.map Complex.ofRealHom = (cunit Loct isCliff_oct w).val := oct_sum _ _
  have hV : Y.transpose.map Complex.ofRealHom = (cunit Loct isCliff_oct w)⁻¹.val := by
    change (Bott.oct (Bott.u (cubeVec w)) (Bott.y (cubeVec w))).transpose.map
      Complex.ofRealHom = (Bott.u (cubeVec w) : ℂ) • 1 - lin Loct (Bott.y (cubeVec w))
    rw [Bost.KK.BottMatrix.oct_transpose, oct_sum, lin_neg, sub_eq_add_neg]
  have hm (Z : Matrix (Fin 8) (Fin 8) ℝ) :
      (1 + l • (Z - 1)).map Complex.ofRealHom =
        1 + (l : ℂ) • (Z.map Complex.ofRealHom - 1) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hc (a a' : Matrix (Fin 8) (Fin 8) ℝ) :
      (Bost.clutch a a').map (Matrix.map · Complex.ofRealHom) =
        Bost.clutch (a.map Complex.ofRealHom) (a'.map Complex.ofRealHom) := by
    change (Complex.ofRealHom.mapMatrix (m := Fin 8)).mapMatrix (Bost.clutch a a') =
      Bost.clutch (Complex.ofRealHom.mapMatrix a) (Complex.ofRealHom.mapMatrix a')
    have h2 (x y z u : Matrix (Fin 8) (Fin 8) ℝ) :
        (Complex.ofRealHom.mapMatrix (m := Fin 8)).mapMatrix !![x, y; z, u] =
          !![Complex.ofRealHom.mapMatrix x, Complex.ofRealHom.mapMatrix y;
            Complex.ofRealHom.mapMatrix z, Complex.ofRealHom.mapMatrix u] := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [Bost.clutch, wMat, wInv, map_mul, h2, map_one, map_zero, map_neg]
  have hE : E = ((yOct fun i => x (.inr i)).val).submatrix (gB 8) (gB 8) := by
    have h : (yOct fun i => x (.inr i)).val = E.submatrix (gB 8).symm (gB 8).symm := by
      change cl (1 + (l : ℂ) • ((cunit Loct isCliff_oct w).val - 1))
          (1 + (l : ℂ) • ((cunit Loct isCliff_oct w)⁻¹.val - 1)) = _
      have hE' : E = Matrix.comp _ _ _ _ _ (Bost.clutch
          (1 + (l : ℂ) • ((cunit Loct isCliff_oct w).val - 1))
          (1 + (l : ℂ) • ((cunit Loct isCliff_oct w)⁻¹.val - 1))) := by
        have hb : bottE ℝ (coord ℝ v) = Matrix.comp _ _ _ _ _
            (Bost.clutch (1 + l • (Y - 1)) (1 + l • (Y.transpose - 1))) := by
          change Matrix.comp _ _ _ _ _ (Bost.clutch
              (1 + ramp (-(coord ℝ v).2) • (Bott.oct (Bott.u (coord ℝ v).1)
                (Bott.y (coord ℝ v).1) - 1))
              (1 + ramp (-(coord ℝ v).2) • ((Bott.oct (Bott.u (coord ℝ v).1)
                (Bott.y (coord ℝ v).1)).transpose - 1))) = _
          rw [hr, ht]
        unfold E
        rw [hb, ← hU, ← hV, ← hm, ← hm, ← hc]
        rfl
      rw [hE']
      exact (cl_comp _ _).symm
    rw [h, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have h0 : (bottE0 ℝ).map Complex.ofRealHom =
      (base (Fin 8) ℂ).submatrix (gB 8) (gB 8) := by
    apply Matrix.ext
    rintro ⟨a, i⟩ ⟨b, j⟩
    have key : ∀ (i j : Fin 8),
        Complex.ofRealHom (bottE0 ℝ (a, i) (b, j)) =
          base (Fin 8) ℂ (gB 8 (a, i)) (gB 8 (b, j)) := by
      intro i j
      fin_cases a <;> fin_cases b
      · change Complex.ofRealHom ((1 : Matrix (Fin 8) (Fin 8) ℝ) i j) =
          (1 : Matrix (Fin 8) (Fin 8) ℂ) i j
        simp [Matrix.one_apply]
      · exact map_zero Complex.ofRealHom
      · exact map_zero Complex.ofRealHom
      · exact map_zero Complex.ofRealHom
    exact key i j
  have hs (e : Matrix (BI ℝ) (BI ℝ) ℝ) (P : Matrix (ι ⊕ ι) (ι ⊕ ι) D) :
      skron P e = skron P (e.map Complex.ofRealHom) := by
    ext a b
    change e a.2 b.2 • P a.1 b.1 = ((e a.2 b.2 : ℝ) : ℂ) • P a.1 b.1
    rw [← smul_one_smul ℂ (e a.2 b.2) (P a.1 b.1), Complex.real_smul, mul_one]
  change skron q (bottE ℝ (coord ℝ v)) + skron (1 - q) (bottE0 ℝ) = _
  rw [hs, hs, show (bottE ℝ (coord ℝ v)).map Complex.ofRealHom = E from rfl, hE, h0]
  rfl

end Bost.RealComplex
