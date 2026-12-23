module

public import Bost.RealComplex.Sphere
public import Bost.RealComplex.ClutchAdd

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

def pathS (t : I) : ℝ := max 0 (2 * lam t - 1)

def pathM (t : I) : ℝ := max 0 (1 - 2 * lam t)

theorem continuous_pathS : Continuous pathS := by
  unfold pathS
  exact continuous_const.max ((continuous_const.mul continuous_lam).sub continuous_const)

theorem continuous_pathM : Continuous pathM := by
  unfold pathM
  exact continuous_const.max (continuous_const.sub (continuous_const.mul continuous_lam))

theorem lam_mem (t : I) : 0 ≤ lam t ∧ lam t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem pathS_mem (t : I) : 0 ≤ pathS t ∧ pathS t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [(lam_mem t).2])⟩

def rootD (t : I) : ℝ := Real.sqrt (2 - pathS t ^ 2)

theorem continuous_rootD : Continuous rootD :=
  (continuous_const.sub (continuous_pathS.pow 2)).sqrt

theorem rootD_sq (t : I) : rootD t ^ 2 = 2 - pathS t ^ 2 :=
  Real.sq_sqrt (by nlinarith [(pathS_mem t).1, (pathS_mem t).2])

theorem one_le_rootD (t : I) : 1 ≤ rootD t :=
  Real.le_sqrt_of_sq_le (by nlinarith [(pathS_mem t).1, (pathS_mem t).2])

def turnP : C(I, ℝ) :=
  ⟨fun t => 2 * pathS t * rootD t * (1 - pathS t ^ 2),
    ((continuous_const.mul continuous_pathS).mul continuous_rootD).mul
      (continuous_const.sub (continuous_pathS.pow 2))⟩

def turnQ : C(I, ℝ) :=
  ⟨fun t => 2 * pathS t ^ 2 * (2 - pathS t ^ 2) - 1,
    ((continuous_const.mul (continuous_pathS.pow 2)).mul
      (continuous_const.sub (continuous_pathS.pow 2))).sub continuous_const⟩

theorem turnPQ (t : I) : turnP t ^ 2 + turnQ t ^ 2 = 1 := by
  change (2 * pathS t * rootD t * (1 - pathS t ^ 2)) ^ 2 +
    (2 * pathS t ^ 2 * (2 - pathS t ^ 2) - 1) ^ 2 = 1
  linear_combination 4 * pathS t ^ 2 * (1 - pathS t ^ 2) ^ 2 * rootD_sq t

theorem turnP_nonneg (t : I) : 0 ≤ turnP t := by
  have hs := pathS_mem t
  have h1 : 0 ≤ 1 - pathS t ^ 2 := by nlinarith [hs.1, hs.2]
  have h2 : 0 ≤ rootD t := Real.sqrt_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hs.1) h2) h1

theorem pathS_zero : pathS 0 = 1 := by norm_num [pathS, lam_zero]

theorem pathS_one : pathS 1 = 0 := by norm_num [pathS, lam_one]

theorem turnP_zero : turnP 0 = 0 := by
  change 2 * pathS 0 * rootD 0 * (1 - pathS 0 ^ 2) = 0
  rw [pathS_zero]
  ring

theorem turnP_one : turnP 1 = 0 := by
  change 2 * pathS 1 * rootD 1 * (1 - pathS 1 ^ 2) = 0
  rw [pathS_one]
  ring

theorem turn_sign (t : I) (_ : turnP t = 0) (ht : 1 ≤ |tcoord t|) :
    turnQ t * (1 * tcoord t) ≤ 0 := by
  rw [one_mul]
  change (2 * pathS t ^ 2 * (2 - pathS t ^ 2) - 1) * tcoord t ≤ 0
  rcases le_abs.mp ht with h | h
  · have hl : lam t = 0 := by
      change max 0 (min 1 (1 / 2 + -tcoord t)) = 0
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have hs : pathS t = 0 := by norm_num [pathS, hl]
    rw [hs]
    norm_num
    linarith
  · have hl : lam t = 1 := by
      change max 0 (min 1 (1 / 2 + -tcoord t)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hs : pathS t = 1 := by norm_num [pathS, hl]
    rw [hs]
    norm_num
    linarith

variable {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L)

def cubeW : C((Fin n → I), Fin n → ℝ) := ⟨cubeVec, continuous_cubeVec⟩

theorem cubeW_outer : ∀ x ∈ Cube.boundary (Fin n), 1 ≤ ‖cubeW (n := n) x‖ := fun _ hx =>
  cubeVec_outer hx

def oneW : C((Fin n ⊕ Unit → I), Fin (n + 1) → ℝ) := extv cubeW 1

theorem oneW_outer : ∀ x ∈ Cube.boundary (Fin n ⊕ Unit), 1 ≤ ‖oneW (n := n) x‖ :=
  extv_outer cubeW cubeW_outer 1 abs_one

def susOne : GenLoop (Fin n ⊕ Unit) (Sph (n + 1)) (north (n + 1)) :=
  susCube cubeW turnP turnQ cubeW_outer turnPQ turnP_zero turnP_one

theorem susOne_homotopic :
    GenLoop.Homotopic (susOne (n := n)) (stdCube oneW oneW_outer) :=
  susCube_homotopic cubeW turnP turnQ cubeW_outer turnPQ turnP_nonneg turnP_zero turnP_one 1
    abs_one turn_sign

def mixA (μ t : I) : ℝ := (1 - (μ : ℝ)) * (1 - lam t) + μ * pathM t

def mixB (μ t : I) : ℝ := (1 - (μ : ℝ)) * lam t + μ * pathS t

theorem continuous_mixA : Continuous fun z : I × I => mixA z.1 z.2 := by
  have h1 : Continuous fun z : I × I => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub h1).mul
    (continuous_const.sub (continuous_lam.comp continuous_snd))).add
    (h1.mul (continuous_pathM.comp continuous_snd))

theorem continuous_mixB : Continuous fun z : I × I => mixB z.1 z.2 := by
  have h1 : Continuous fun z : I × I => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub h1).mul (continuous_lam.comp continuous_snd)).add
    (h1.mul (continuous_pathS.comp continuous_snd))

def frameW (f : ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := wm ((f : ℂ) • 1) ((f : ℂ) • 1)

def frameWi (f : ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := wi ((f : ℂ) • 1) ((f : ℂ) • 1)

def pathP (a b : ℝ) (U V : Matrix κ κ ℂ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  frameWi (a + b) * cl ((a : ℂ) • 1 + (b : ℂ) • U) ((a : ℂ) • 1 + (b : ℂ) • V) * frameW (a + b)

theorem pathP_idem (a b : ℝ) (U V : Matrix κ κ ℂ) :
    pathP a b U V * pathP a b U V = pathP a b U V := by
  have h : frameW (κ := κ) (a + b) * frameWi (a + b) = 1 := wm_wi _ _
  unfold pathP
  calc
    _ = frameWi (a + b) * cl ((a : ℂ) • 1 + (b : ℂ) • U) ((a : ℂ) • 1 + (b : ℂ) • V) *
        (frameW (a + b) * frameWi (a + b)) *
        cl ((a : ℂ) • 1 + (b : ℂ) • U) ((a : ℂ) • 1 + (b : ℂ) • V) * frameW (a + b) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h, Matrix.mul_one, Matrix.mul_assoc (frameWi (a + b)), cl_idem]

theorem continuous_pathP {Z : Type*} [TopologicalSpace Z] {a b : Z → ℝ} {U V : Z → Matrix κ κ ℂ}
    (ha : Continuous a) (hb : Continuous b) (hU : Continuous U) (hV : Continuous V) :
    Continuous fun z => pathP (a z) (b z) (U z) (V z) := by
  have ca : Continuous fun z => ((a z : ℝ) : ℂ) := Complex.continuous_ofReal.comp ha
  have cb : Continuous fun z => ((b z : ℝ) : ℂ) := Complex.continuous_ofReal.comp hb
  have cf : Continuous fun z => (((a z + b z : ℝ)) : ℂ) • (1 : Matrix κ κ ℂ) :=
    (Complex.continuous_ofReal.comp (ha.add hb)).smul continuous_const
  have ch (W : Z → Matrix κ κ ℂ) (hW : Continuous W) :
      Continuous fun z => ((a z : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) + ((b z : ℝ) : ℂ) • W z :=
    (ca.smul continuous_const).add (cb.smul hW)
  exact ((continuous_wi cf cf).matrix_mul (continuous_cl (ch U hU) (ch V hV))).matrix_mul
    (continuous_wm cf cf)

theorem pathP_outer (a b : ℝ) : pathP a b (1 : Matrix κ κ ℂ) 1 = base κ ℂ := by
  have h : (a : ℂ) • (1 : Matrix κ κ ℂ) + (b : ℂ) • 1 = ((a + b : ℝ) : ℂ) • 1 := by
    rw [Complex.ofReal_add, add_smul]
  have h1 : frameWi (κ := κ) (a + b) * frameW (a + b) = 1 := wi_wm _ _
  unfold pathP
  rw [h]
  change frameWi (a + b) * (frameW (a + b) * base κ ℂ * frameWi (a + b)) * frameW (a + b) = _
  calc
    _ = (frameWi (a + b) * frameW (a + b)) * base κ ℂ *
        (frameWi (a + b) * frameW (a + b)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]

theorem pathP_end (a b : ℝ) (U V : Matrix κ κ ℂ) (hUV : U * V = 1) (hVU : V * U = 1)
    (h : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) : pathP a b U V = base κ ℂ := by
  have h1 : frameW (κ := κ) 1 = 1 ∧ frameWi (κ := κ) 1 = 1 := by
    constructor <;>
      simp [frameW, frameWi, wm, wi, two_smul, fromBlocks_one]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · subst ha hb
    simp only [pathP, add_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
      h1.1, h1.2, Matrix.one_mul, Matrix.mul_one]
    exact cl_one (Matrix.one_mul _) (Matrix.one_mul _)
  · subst ha hb
    simp only [pathP, zero_add, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
      h1.1, h1.2, Matrix.one_mul, Matrix.mul_one]
    exact cl_one hUV hVU

theorem mix_end (μ t : I) (h : t = 0 ∨ t = 1) :
    (mixA μ t = 1 ∧ mixB μ t = 0) ∨ (mixA μ t = 0 ∧ mixB μ t = 1) := by
  rcases h with rfl | rfl
  · right
    constructor <;> norm_num [mixA, mixB, pathM, pathS, lam_zero]
  · left
    constructor <;> simp [mixA, mixB, pathM, pathS, lam_one]

def pathCube (μ : I) (x : Fin n ⊕ Unit → I) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  pathP (mixA μ (x (.inr ()))) (mixB μ (x (.inr ()))) (cunit L hL (fstCoords x)).val
    (cunit L hL (fstCoords x))⁻¹.val

theorem continuous_pathCube :
    Continuous fun z : I × (Fin n ⊕ Unit → I) => pathCube hL z.1 z.2 := by
  have ht : Continuous fun z : I × (Fin n ⊕ Unit → I) => (z.1, z.2 (.inr ())) :=
    continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)
  have hc : Continuous fun z : I × (Fin n ⊕ Unit → I) => cunit L hL (fstCoords z.2) :=
    (cunit L hL).continuous.comp (fstCoords.continuous.comp continuous_snd)
  exact continuous_pathP (continuous_mixA.comp ht) (continuous_mixB.comp ht)
    (continuous_val hc) (continuous_inv_val hc)

theorem pathCube_outer (μ : I) (x : Fin n ⊕ Unit → I) (hx : x ∈ Cube.boundary (Fin n ⊕ Unit)) :
    pathCube hL μ x = base κ ℂ := by
  obtain ⟨i | ⟨⟩, hi⟩ := hx
  · have h : cunit L hL (fstCoords x) = 1 := cunit_boundary L hL (fstCoords x) ⟨i, hi⟩
    unfold pathCube
    rw [h, inv_one, Units.val_one]
    exact pathP_outer _ _
  · exact pathP_end _ _ _ _ (Units.mul_inv _) (Units.inv_mul _) (mix_end μ _ hi)

def pathEnd : Cubes ℂ κ (Fin n ⊕ Unit) :=
  ⟨⟨fun x => ⟨pathCube hL 1 x, pathP_idem _ _ _ _⟩,
    ((continuous_pathCube hL).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun x hx => Subtype.ext (pathCube_outer hL 1 x hx)⟩

theorem qcube_path : GenLoop.Homotopic (qcube L hL) (pathEnd hL) := by
  refine post_hom (fun z => ⟨pathCube hL z.1 z.2, pathP_idem _ _ _ _⟩)
    ((continuous_pathCube hL).subtype_mk _) (fun x => Subtype.ext ?_) (fun x => rfl)
    (fun t x hx => Subtype.ext (pathCube_outer hL t x hx))
  have h1 : mixA 0 (x (.inr ())) = 1 - lam (x (.inr ())) := by simp [mixA]
  have h2 : mixB 0 (x (.inr ())) = lam (x (.inr ())) := by simp [mixB]
  have hf : frameW (κ := κ) 1 = 1 ∧ frameWi (κ := κ) 1 = 1 := by
    constructor <;>
      simp [frameW, frameWi, wm, wi, two_smul, fromBlocks_one]
  have he (W : Matrix κ κ ℂ) :
      (((1 - lam (x (.inr ())) : ℝ)) : ℂ) • (1 : Matrix κ κ ℂ) +
          ((lam (x (.inr ())) : ℝ) : ℂ) • W =
        1 + ((lam (x (.inr ())) : ℝ) : ℂ) • (W - 1) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    module
  change pathCube hL 0 x = bd (cunit L hL (fstCoords x)).val (cunit L hL (fstCoords x))⁻¹.val
    (lam (x (.inr ())))
  unfold pathCube pathP
  rw [h1, h2, sub_add_cancel, hf.1, hf.2, Matrix.one_mul, Matrix.mul_one, he, he]
  rfl

def stretch (d : ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks 1 0 0 ((d : ℂ) • 1)

theorem stretch_mul (d e : ℝ) : stretch (κ := κ) d * stretch e = stretch (d * e) := by
  unfold stretch
  rw [fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
  congr 2
  push_cast
  ring

omit [Fintype κ] in
theorem stretch_one : stretch (κ := κ) 1 = 1 := by
  simp [stretch, fromBlocks_one]

theorem cl_scaled (s : ℂ) (U V : Matrix κ κ ℂ) (h : U * V = 1) (h' : V * U = 1) :
    cl (s • U) (s • V) = fromBlocks ((s ^ 2 * (2 - s ^ 2)) • 1)
      ((s * (2 - s ^ 2) * (1 - s ^ 2)) • U) ((s * (1 - s ^ 2)) • V)
      (((1 - s ^ 2) ^ 2) • 1) := by
  have h3 : s • U * (s • V) * (s • U) = s ^ 3 • U := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, Matrix.one_mul]
    match_scalars
    ring
  have h4 : s • V * (s • U) = s ^ 2 • 1 := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h', sq]
  rw [cl_eq, h3, h4]
  congr 1 <;> simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, h] <;> module

def rotated (s d u : ℝ) (Λ : Matrix κ κ ℂ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  fromBlocks (((1 - (1 - u) * (2 * s * d * (1 - s ^ 2)) ^ 2 / 2 : ℝ) : ℂ) • 1)
    (((-((1 - u) * (2 * s * d * (1 - s ^ 2)) * (2 * s ^ 2 * (2 - s ^ 2) - 1)) / 2 : ℝ) : ℂ) • 1 +
      ((2 * s * d * (1 - s ^ 2) / 2 : ℝ) : ℂ) • Λ)
    (((-((1 - u) * (2 * s * d * (1 - s ^ 2)) * (2 * s ^ 2 * (2 - s ^ 2) - 1)) / 2 : ℝ) : ℂ) • 1 -
      ((2 * s * d * (1 - s ^ 2) / 2 : ℝ) : ℂ) • Λ)
    ((((1 - u) * (2 * s * d * (1 - s ^ 2)) ^ 2 / 2 : ℝ) : ℂ) • 1)

theorem path_algebra (s d u : ℝ) (hd : (d : ℂ) ^ 2 = 2 - (s : ℂ) ^ 2)
    (U V Λ : Matrix κ κ ℂ) (hU : U = (u : ℂ) • 1 + Λ) (hV : V = (u : ℂ) • 1 - Λ)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    frameWi s * cl ((s : ℂ) • U) ((s : ℂ) • V) * frameW s * stretch d =
      stretch d * rotated s d u Λ := by
  let D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks ((d : ℂ) • 1) 0 0 1
  let R : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
    fromBlocks (((s : ℂ) * d) • 1) (-((1 - (s : ℂ) ^ 2) • 1))
      ((1 - (s : ℂ) ^ 2) • 1) (((s : ℂ) * d) • 1)
  have hw : frameW (κ := κ) s = fromBlocks (((s : ℂ) * (2 - (s : ℂ) ^ 2)) • 1)
      (((s : ℂ) ^ 2 - 1) • 1) ((1 - (s : ℂ) ^ 2) • 1) ((s : ℂ) • 1) := by
    unfold frameW wm
    congr 1 <;> simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] <;>
      module
  have hsd : frameW (κ := κ) s * stretch d = D * R := by
    rw [hw]
    simp only [stretch, D, R, fromBlocks_multiply, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_one, Matrix.mul_smul, smul_smul, Matrix.mul_neg]
    congr 1 <;> match_scalars
    · linear_combination -(s : ℂ) * hd
    · ring
    · ring
    · ring
  let P : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
    fromBlocks (((s : ℂ) ^ 2 * (2 - (s : ℂ) ^ 2)) • 1) (((s : ℂ) * d * (1 - (s : ℂ) ^ 2)) • U)
      (((s : ℂ) * d * (1 - (s : ℂ) ^ 2)) • V) (((1 - (s : ℂ) ^ 2) ^ 2) • 1)
  have hcl : cl ((s : ℂ) • U) ((s : ℂ) • V) * D = D * P := by
    rw [cl_scaled _ U V hUV hVU]
    simp only [D, P, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1 <;> match_scalars
    · ring
    · linear_combination -((s : ℂ) * (1 - (s : ℂ) ^ 2)) * hd
    · ring
    · ring
  have hPR : P * R = R * rotated s d u Λ := by
    subst hU hV
    simp only [P, R, rotated, fromBlocks_multiply, Matrix.mul_add,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, smul_add, smul_sub, Matrix.neg_mul, Matrix.mul_neg, smul_neg]
    congr 1 <;> push_cast <;> match_scalars <;> first
    | ring1
    | linear_combination (2 * (s : ℂ) ^ 3 * d - 2 * (s : ℂ) ^ 3 * d * u - 4 * (s : ℂ) ^ 5 * d +
        4 * (s : ℂ) ^ 5 * d * u + 2 * (s : ℂ) ^ 7 * d - 2 * (s : ℂ) ^ 7 * d * u) * hd
    | linear_combination -(2 * (s : ℂ) ^ 3 * d - 2 * (s : ℂ) ^ 3 * d * u - 4 * (s : ℂ) ^ 5 * d +
        4 * (s : ℂ) ^ 5 * d * u + 2 * (s : ℂ) ^ 7 * d - 2 * (s : ℂ) ^ 7 * d * u) * hd
    | linear_combination ((s : ℂ) ^ 2 - (s : ℂ) ^ 4) * hd
  calc
    _ = frameWi s * cl ((s : ℂ) • U) ((s : ℂ) • V) * (frameW s * stretch d) := by
      simp only [Matrix.mul_assoc]
    _ = frameWi s * (cl ((s : ℂ) • U) ((s : ℂ) • V) * D) * R := by
      rw [hsd]
      simp only [Matrix.mul_assoc]
    _ = frameWi s * D * (P * R) := by
      rw [hcl]
      simp only [Matrix.mul_assoc]
    _ = frameWi s * (D * R) * rotated s d u Λ := by
      rw [hPR]
      simp only [Matrix.mul_assoc]
    _ = (frameWi s * frameW s) * (stretch d * rotated s d u Λ) := by
      rw [← hsd]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      have h : frameWi (κ := κ) s * frameW s = 1 := wi_wm _ _
      rw [h, Matrix.one_mul]

theorem pathP_one (t : I) (U V : Matrix κ κ ℂ) :
    pathP (mixA 1 t) (mixB 1 t) U V =
      frameWi (pathS t) * cl ((pathS t : ℂ) • U) ((pathS t : ℂ) • V) * frameW (pathS t) := by
  have ha : mixA 1 t = pathM t := by simp [mixA]
  have hb : mixB 1 t = pathS t := by simp [mixB]
  rw [ha, hb]
  have base_case (a : ℝ) (U V : Matrix κ κ ℂ) :
      frameWi a * cl ((a : ℂ) • 1 + ((0 : ℝ) : ℂ) • U) ((a : ℂ) • 1 + ((0 : ℝ) : ℂ) • V) *
        frameW a = base κ ℂ := by
    have h := pathP_outer (κ := κ) a 0
    unfold pathP at h
    simpa only [add_zero, Complex.ofReal_zero, zero_smul] using h
  rcases le_total (lam t) (1 / 2) with h | h
  · have hs : pathS t = 0 := max_eq_left (by linarith)
    rw [hs]
    have h1 := base_case (pathM t) U V
    have h2 := base_case 0 U V
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h1 h2 ⊢
    unfold pathP
    simp only [add_zero, Complex.ofReal_zero, zero_smul]
    rw [h1, h2]
  · have hm : pathM t = 0 := max_eq_left (by linarith)
    rw [hm]
    unfold pathP
    simp only [zero_add, Complex.ofReal_zero, zero_smul]

theorem rotated_eq (x : Fin n ⊕ Unit → I) :
    (prCube hL (susOne (n := n)) x).val =
      rotated (pathS (x (.inr ()))) (rootD (x (.inr ())))
        (Bott.u (cubeVec (fstCoords x))) (lin L (Bott.y (cubeVec (fstCoords x)))) := by
  have hv := susCube_val cubeW turnP turnQ cubeW_outer turnPQ turnP_zero turnP_one x
  let t := x (.inr ())
  let y := Bott.y (cubeVec (fstCoords x))
  have hl : lin L (fun i => turnP t * y i) = (turnP t : ℂ) • lin L y := by
    unfold lin
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Complex.ofReal_mul]
  change (1 / 2 : ℂ) • (1 + phi L (susOne x)) = _
  unfold phi susOne
  rw [hv]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change (1 / 2 : ℂ) • (1 + fromBlocks _ (_ + lin L (fun i => turnP t * y i))
    (_ - lin L (fun i => turnP t * y i)) _) = _
  rw [hl, rotated, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
  congr 1 <;> simp only [t, y, cubeW, ContinuousMap.coe_mk, turnP, turnQ] <;> push_cast <;>
    module

theorem pathCube_one (x : Fin n ⊕ Unit → I) :
    pathCube hL 1 x = stretch (rootD (x (.inr ()))) * (prCube hL (susOne (n := n)) x).val *
      stretch (rootD (x (.inr ())))⁻¹ := by
  let t := x (.inr ())
  let w := cubeVec (fstCoords x)
  let U := (cunit L hL (fstCoords x)).val
  let V := (cunit L hL (fstCoords x))⁻¹.val
  have hd : (rootD t : ℂ) ^ 2 = 2 - (pathS t : ℂ) ^ 2 := by exact_mod_cast rootD_sq t
  have h := path_algebra (pathS t) (rootD t) (Bott.u w) hd U V (lin L (Bott.y w)) rfl rfl
    (Units.mul_inv _) (Units.inv_mul _)
  have hne : rootD t ≠ 0 := (zero_lt_one.trans_le (one_le_rootD t)).ne'
  have hi : stretch (κ := κ) (rootD t) * stretch (rootD t)⁻¹ = 1 := by
    rw [stretch_mul, mul_inv_cancel₀ hne, stretch_one]
  rw [rotated_eq]
  change pathP (mixA 1 t) (mixB 1 t) U V = _
  rw [pathP_one]
  calc
    _ = frameWi (pathS t) * cl ((pathS t : ℂ) • U) ((pathS t : ℂ) • V) * frameW (pathS t) *
        (stretch (rootD t) * stretch (rootD t)⁻¹) := by rw [hi, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h]

theorem susOne_path : GenLoop.Homotopic (prCube hL (susOne (n := n))) (pathEnd hL) := by
  let c (z : I × (Fin n ⊕ Unit → I)) : ℝ := 1 + (z.1 : ℝ) * (rootD (z.2 (.inr ())) - 1)
  have h1 : Continuous fun z : I × (Fin n ⊕ Unit → I) => rootD (z.2 (.inr ())) :=
    continuous_rootD.comp ((continuous_apply _).comp continuous_snd)
  have hc : Continuous c :=
    continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
      (h1.sub continuous_const))
  have hpos (z) : c z ≠ 0 := by
    have h1 := one_le_rootD (z.2 (.inr ()))
    have h2 : 0 ≤ (z.1 : ℝ) * (rootD (z.2 (.inr ())) - 1) :=
      mul_nonneg z.1.2.1 (sub_nonneg.mpr h1)
    exact (by linarith : 0 < c z).ne'
  have hst {f : I × (Fin n ⊕ Unit → I) → ℝ} (hf : Continuous f) :
      Continuous fun z => stretch (κ := κ) (f z) :=
    continuous_const.matrix_fromBlocks continuous_const continuous_const
      ((Complex.continuous_ofReal.comp hf).smul continuous_const)
  refine conj_homotopic (D := ℂ) ⟨fun z => stretch (c z), hst hc⟩
    ⟨fun z => stretch (c z)⁻¹, hst (hc.inv₀ hpos)⟩ (fun z => ?_) (fun z => ?_) (fun z => ?_)
    (fun x => ?_) (fun x => ?_)
  · change stretch (c z) * stretch (c z)⁻¹ = 1
    rw [stretch_mul, mul_inv_cancel₀ (hpos z), stretch_one]
  · change stretch (c z)⁻¹ * stretch (c z) = 1
    rw [stretch_mul, inv_mul_cancel₀ (hpos z), stretch_one]
  · change stretch (c z) * base κ ℂ = base κ ℂ * stretch (c z)
    simp [stretch, base, fromBlocks_multiply]
  · change stretch (c (0, x)) = 1
    have h : c (0, x) = 1 := by simp [c]
    rw [h, stretch_one]
  · have h : c (1, x) = rootD (x (.inr ())) := by simp [c]
    change pathCube hL 1 x = stretch (c (1, x)) * (prCube hL susOne x).val * stretch (c (1, x))⁻¹
    rw [h]
    exact pathCube_one hL x

theorem qcube_proj :
    GenLoop.Homotopic (qcube L hL) (prCube hL (stdCube (oneW (n := n)) oneW_outer)) :=
  (qcube_path hL).trans ((susOne_path hL).symm.trans
    (post_congr (pr hL) (continuous_pr hL) (pr_north hL) susOne_homotopic))

end Bost.RealComplex
