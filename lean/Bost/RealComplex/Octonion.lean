module

public import Bost.RealComplex.StepThree
public import Bost.RealComplex.OctData

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

def L3 : Fin 7 → Matrix K3 K3 ℂ := dblL (dblL (dblL oneL))

theorem isCliff_L3 : IsCliff L3 := isCliff_dbl (isCliff_dbl (isCliff_dbl isCliff_one))

theorem gaussian_i : GaussianInt.toComplex gi = Complex.I := by
  simp [gi, GaussianInt.toComplex_def]

theorem L3_eq (j : Fin 7) : L3 j = (L3G j).map GaussianInt.toComplex := by
  have h0 (k : Fin 1) : oneL k = (gi • (1 : Matrix (Fin 1) (Fin 1) GaussianInt)).map
      GaussianInt.toComplex := by
    ext a b
    simp [oneL, Matrix.one_apply, gaussian_i, apply_ite GaussianInt.toComplex]
  have hd {κ : Type} [DecidableEq κ] {n : ℕ} (M : Fin n → Matrix κ κ ℂ) :
      dblL M = dblR Complex.I M := rfl
  unfold L3 L3G
  rw [dblR_map, gaussian_i, hd]
  congr 1
  funext k
  rw [dblR_map, gaussian_i, hd]
  congr 1
  funext l
  rw [dblR_map, gaussian_i, hd]
  congr 1
  funext m
  exact h0 m

def Loct (j : Fin 7) : Matrix (Fin 8) (Fin 8) ℂ := (octG j).map (Int.castRingHom ℂ)

def Um : Matrix (Fin 8) (Fin 8) ℂ := UG.map GaussianInt.toComplex

def Umi : Matrix (Fin 8) (Fin 8) ℂ := (1 / 2 : ℂ) • VG.map GaussianInt.toComplex

theorem Um_Umi : Um * Umi = 1 := by
  unfold Um Umi
  have h : UG.map GaussianInt.toComplex * VG.map GaussianInt.toComplex = (2 : ℂ) • 1 := by
    rw [← Matrix.map_mul, UG_VG]
    ext a b
    simp [Matrix.one_apply, apply_ite GaussianInt.toComplex, map_ofNat]
  rw [Matrix.mul_smul, h, smul_smul]
  norm_num

theorem Umi_Um : Umi * Um = 1 := mul_eq_one_comm.mp Um_Umi

theorem Loct_conj (j : Fin 7) : Loct j = Um * (L3 j).submatrix e3 e3 * Umi := by
  have h : Loct j * Um = Um * (L3 j).submatrix e3 e3 := by
    have hm : Loct j = ((octG j).map (Int.castRingHom GaussianInt)).map GaussianInt.toComplex := by
      ext a b
      simp [Loct]
    rw [hm, L3_eq, submatrix_map, Um, ← Matrix.map_mul, ← Matrix.map_mul, intertwine]
  rw [← h, Matrix.mul_assoc, Um_Umi, Matrix.mul_one]

def cj (M : Matrix K3 K3 ℂ) : Matrix (Fin 8) (Fin 8) ℂ := Um * M.submatrix e3 e3 * Umi

theorem cj_mul (A B : Matrix K3 K3 ℂ) : cj (A * B) = cj A * cj B := by
  unfold cj
  calc
    _ = Um * (A.submatrix e3 e3 * B.submatrix e3 e3) * Umi := by rw [submatrix_mul_equiv]
    _ = Um * A.submatrix e3 e3 * (Umi * Um) * B.submatrix e3 e3 * Umi := by
      rw [Umi_Um, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem cj_one : cj 1 = 1 := by
  rw [cj, submatrix_one_equiv, Matrix.mul_one, Um_Umi]

def cjHom : Matrix K3 K3 ℂ →+* Matrix (Fin 8) (Fin 8) ℂ where
  toFun := cj
  map_one' := cj_one
  map_mul' := cj_mul
  map_zero' := by simp [cj]
  map_add' A B := by
    change Um * (A.submatrix e3 e3 + B.submatrix e3 e3) * Umi = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl

theorem cj_smul (c : ℂ) (A : Matrix K3 K3 ℂ) : cj (c • A) = c • cj A := by
  change Um * (c • A.submatrix e3 e3) * Umi = c • (Um * A.submatrix e3 e3 * Umi)
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem lin_oct (y : Fin 7 → ℝ) : lin Loct y = cj (lin L3 y) := by
  unfold lin
  change _ = cjHom (∑ j, (y j : ℂ) • L3 j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    change _ = cj ((y j : ℂ) • L3 j)
    rw [cj_smul, Loct_conj]
    rfl

theorem isCliff_oct : IsCliff Loct := by
  intro y
  rw [lin_oct, ← cj_mul, isCliff_L3 y]
  change cjHom (-((∑ j, (y j : ℂ) ^ 2) • 1)) = _
  rw [map_neg]
  change -cj ((∑ j, (y j : ℂ) ^ 2) • 1) = _
  rw [cj_smul, cj_one]

def cg : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ := fromBlocks Um 0 0 Um

def cgi : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ := fromBlocks Umi 0 0 Umi

theorem cl_cj (a a' : Matrix K3 K3 ℂ) :
    cl (cj a) (cj a') = cg * (cl a a').submatrix (pair e3) (pair e3) * cgi := by
  have h : cl (cj a) (cj a') = fromBlocks
      (cj (((2 : ℂ) • a - a * a' * a) * a')) (cj (((2 : ℂ) • a - a * a' * a) * (1 - a' * a)))
      (cj ((1 - a' * a) * a')) (cj ((1 - a' * a) * (1 - a' * a))) := by
    change cl (cjHom a) (cjHom a') = fromBlocks (cjHom _) (cjHom _) (cjHom _) (cjHom _)
    rw [cl_eq]
    simp only [two_smul, map_mul, map_sub, map_add, map_one]
  have hs (A B C D : Matrix K3 K3 ℂ) :
      (fromBlocks A B C D).submatrix (pair e3) (pair e3) =
        fromBlocks (A.submatrix e3 e3) (B.submatrix e3 e3) (C.submatrix e3 e3)
          (D.submatrix e3 e3) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  rw [h, cl_eq, hs, cg, cgi, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rfl

theorem cg_cgi : cg * cgi = 1 := by
  simp [cg, cgi, fromBlocks_multiply, Um_Umi, fromBlocks_one]

theorem cg_base : cg * base (Fin 8) ℂ = base (Fin 8) ℂ * cg := by
  simp [cg, base, fromBlocks_multiply]

theorem qcube_oct :
    Stably (qcube L3 isCliff_L3) (qcube Loct isCliff_oct) := by
  refine (Stably.of_expands (expands_relabel (qcube L3 isCliff_L3) e3.symm)).trans
    (Stably.of_homotopic (conj_const (D := ℂ) cg cgi cg_cgi cg_base fun x => ?_))
  let v := fstCoords x
  let l := lam (lastCoord x)
  have h₁ : (cunit Loct isCliff_oct v).val = cj (cunit L3 isCliff_L3 v).val := by
    change (Bott.u (cubeVec v) : ℂ) • 1 + lin Loct (Bott.y (cubeVec v)) =
      cjHom ((Bott.u (cubeVec v) : ℂ) • 1 + lin L3 (Bott.y (cubeVec v)))
    rw [map_add, lin_oct]
    change _ = cj ((Bott.u (cubeVec v) : ℂ) • 1) + cj _
    rw [cj_smul, cj_one]
  have h₂ : (cunit Loct isCliff_oct v)⁻¹.val = cj (cunit L3 isCliff_L3 v)⁻¹.val := by
    change (Bott.u (cubeVec v) : ℂ) • 1 - lin Loct (Bott.y (cubeVec v)) =
      cjHom ((Bott.u (cubeVec v) : ℂ) • 1 - lin L3 (Bott.y (cubeVec v)))
    rw [map_sub, lin_oct]
    change _ = cj ((Bott.u (cubeVec v) : ℂ) • 1) - cj _
    rw [cj_smul, cj_one]
  have h₃ (a : Matrix K3 K3 ℂ) : 1 + (l : ℂ) • (cj a - 1) = cj (1 + (l : ℂ) • (a - 1)) := by
    change _ = cjHom (1 + (l : ℂ) • (a - 1))
    rw [map_add, map_one]
    change _ = 1 + cj ((l : ℂ) • (a - 1))
    rw [cj_smul]
    change _ = 1 + (l : ℂ) • cjHom (a - 1)
    rw [map_sub, map_one]
    rfl
  change bd (cunit Loct isCliff_oct v).val (cunit Loct isCliff_oct v)⁻¹.val l =
    cg * (bd (cunit L3 isCliff_L3 v).val (cunit L3 isCliff_L3 v)⁻¹.val l).submatrix
      (pair e3) (pair e3) * cgi
  unfold bd
  rw [h₁, h₂, h₃, h₃, cl_cj]

end Bost.RealComplex
