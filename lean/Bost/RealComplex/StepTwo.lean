module

public import Bost.RealComplex.Step

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} {M : Type}

def lineV (t : I) : Fin 1 → ℝ := fun _ => tcoord t

theorem continuous_lineV : Continuous lineV := continuous_pi fun _ => continuous_tcoord

def halfDen (t : I) : ℝ := Bott.b (lineV t) + Bott.a (lineV t) ^ 2

theorem continuous_halfDen : Continuous halfDen := by
  refine Continuous.add ?_ ((continuous_a.comp continuous_lineV).pow 2)
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_lineV).pow 2

theorem halfDen_pos (t : I) : 0 < halfDen t := den_pos _

theorem halfDen_eq (t : I) : halfDen t = tcoord t ^ 2 + Bott.a (lineV t) ^ 2 := by
  simp [halfDen, Bott.b, lineV]

def halfP : C(I, ℝ) :=
  ⟨fun t => Bott.a (lineV t) / Real.sqrt (halfDen t),
    (continuous_a.comp continuous_lineV).div continuous_halfDen.sqrt fun t =>
      (Real.sqrt_pos.mpr (halfDen_pos t)).ne'⟩

def halfQ : C(I, ℝ) :=
  ⟨fun t => tcoord t / Real.sqrt (halfDen t),
    continuous_tcoord.div continuous_halfDen.sqrt fun t =>
      (Real.sqrt_pos.mpr (halfDen_pos t)).ne'⟩

theorem halfPQ (t : I) : halfP t ^ 2 + halfQ t ^ 2 = 1 := by
  change (Bott.a (lineV t) / Real.sqrt (halfDen t)) ^ 2 +
    (tcoord t / Real.sqrt (halfDen t)) ^ 2 = 1
  rw [div_pow, div_pow, Real.sq_sqrt (halfDen_pos t).le, ← add_div,
    div_eq_one_iff_eq (halfDen_pos t).ne', halfDen_eq, add_comm]

theorem halfPQ' (t : I) : halfP t ^ 2 + (-halfQ) t ^ 2 = 1 := by
  rw [ContinuousMap.neg_apply, neg_sq, halfPQ]

theorem halfP_nonneg (t : I) : 0 ≤ halfP t := div_nonneg (a_nonneg _) (Real.sqrt_nonneg _)

theorem halfP_end {t : I} (h : t = 0 ∨ t = 1) : halfP t = 0 := by
  have ha : Bott.a (lineV t) = 0 := by
    refine a_outer _ (le_trans ?_ (norm_le_pi_norm _ 0))
    change 1 ≤ |tcoord t|
    rw [abs_tcoord h]
    exact one_le_two
  change Bott.a (lineV t) / _ = 0
  rw [ha, zero_div]

def halfZ (t : I) : ℂ := (halfQ t : ℂ) + (halfP t : ℂ) * Complex.I

def halfZc (t : I) : ℂ := (halfQ t : ℂ) - (halfP t : ℂ) * Complex.I

theorem continuous_halfZ : Continuous halfZ :=
  (Complex.continuous_ofReal.comp halfQ.continuous).add
    ((Complex.continuous_ofReal.comp halfP.continuous).mul continuous_const)

theorem continuous_halfZc : Continuous halfZc :=
  (Complex.continuous_ofReal.comp halfQ.continuous).sub
    ((Complex.continuous_ofReal.comp halfP.continuous).mul continuous_const)

theorem halfZ_mul (t : I) : halfZ t * halfZc t = 1 := by
  have h : (halfP t : ℂ) ^ 2 + (halfQ t : ℂ) ^ 2 = 1 := by exact_mod_cast halfPQ t
  unfold halfZ halfZc
  linear_combination h - (halfP t : ℂ) ^ 2 * Complex.I_sq

theorem halfZ_end {t : I} (h : t = 0 ∨ t = 1) : halfZ t ^ 2 = 1 ∧ halfZc t ^ 2 = 1 := by
  have hp := halfP_end h
  have hq : (halfQ t : ℂ) ^ 2 = 1 := by
    have := halfPQ t
    rw [hp] at this
    have h' : halfQ t ^ 2 = 1 := by simpa using this
    exact_mod_cast h'
  simp [halfZ, halfZc, hp, hq]

def gm (P : Matrix κ κ ℂ) (z : ℂ) : Matrix κ κ ℂ := 1 + (z - 1) • P

theorem gm_mul {P : Matrix κ κ ℂ} (hP : P * P = P) (a b : ℂ) : gm P a * gm P b = gm P (a * b) := by
  unfold gm
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hP]
  module

omit [Fintype κ] in
theorem gm_one (P : Matrix κ κ ℂ) : gm P 1 = 1 := by simp [gm]

def gunit (P : Matrix κ κ ℂ) (hP : P * P = P) (z z' : ℂ) (h : z * z' = 1) : Gm κ where
  val := gm P z
  inv := gm P z'
  val_inv := by rw [gm_mul hP, h, gm_one]
  inv_val := by rw [gm_mul hP, mul_comm, h, gm_one]

omit [Fintype κ] in
theorem continuous_gm {Z : Type*} [TopologicalSpace Z] {P : Z → Matrix κ κ ℂ} {z : Z → ℂ}
    (hP : Continuous P) (hz : Continuous z) : Continuous fun x => gm (P x) (z x) :=
  continuous_const.add ((hz.sub continuous_const).smul hP)

theorem sq_mul (t : I) : halfZ t ^ 2 * halfZc t ^ 2 = 1 := by
  rw [← mul_pow, halfZ_mul, one_pow]

def projMap (q : Cubes ℂ κ M) : C((M ⊕ Unit → I), Gm (κ ⊕ κ)) :=
  have hP : Continuous fun x : M ⊕ Unit → I => (q (fstCoords x)).val :=
    q.val.continuous.subtype_val.comp fstCoords.continuous
  have ht : Continuous fun x : M ⊕ Unit → I => x (.inr ()) := continuous_apply _
  ⟨fun x => gunit (q (fstCoords x)).val (q (fstCoords x)).property (halfZ (x (.inr ())) ^ 2)
      (halfZc (x (.inr ())) ^ 2) (sq_mul _),
    Units.continuous_iff.mpr ⟨continuous_gm hP ((continuous_halfZ.comp ht).pow 2),
      continuous_gm hP ((continuous_halfZc.comp ht).pow 2)⟩⟩

def baseMap : C((M ⊕ Unit → I), Gm (κ ⊕ κ)) :=
  have ht : Continuous fun x : M ⊕ Unit → I => x (.inr ()) := continuous_apply _
  ⟨fun x => gunit (base κ ℂ) (base_idem' κ ℂ) (halfZ (x (.inr ())) ^ 2)
      (halfZc (x (.inr ())) ^ 2) (sq_mul _),
    Units.continuous_iff.mpr ⟨continuous_gm continuous_const ((continuous_halfZ.comp ht).pow 2),
      continuous_gm continuous_const ((continuous_halfZc.comp ht).pow 2)⟩⟩

def fmap (q : Cubes ℂ κ M) : C((M ⊕ Unit → I), Gm (κ ⊕ κ)) := projMap q * (baseMap)⁻¹

theorem proj_base (q : Cubes ℂ κ M) :
    ∀ x ∈ Cube.boundary (M ⊕ Unit), projMap q x = baseMap x := by
  rintro x ⟨i | ⟨⟩, hi⟩
  · have h : (q (fstCoords x)).val = base κ ℂ :=
      congrArg Subtype.val (q.property (fstCoords x) ⟨i, hi⟩)
    apply Units.ext
    change gm (q (fstCoords x)).val _ = gm (base κ ℂ) _
    rw [h]
  · apply Units.ext
    change gm (q (fstCoords x)).val (halfZ (x (.inr ())) ^ 2) =
      gm (base κ ℂ) (halfZ (x (.inr ())) ^ 2)
    rw [(halfZ_end hi).1, gm_one, gm_one]

theorem fmap_boundary (q : Cubes ℂ κ M) : ∀ x ∈ Cube.boundary (M ⊕ Unit), fmap q x = 1 :=
  fun x hx => by
    change projMap q x * (baseMap x)⁻¹ = 1
    rw [proj_base q x hx, mul_inv_cancel]

theorem fmap_hom {q q' : Cubes ℂ κ M} (h : GenLoop.Homotopic q q') :
    (fmap q).HomotopicRel (fmap q') (Cube.boundary (M ⊕ Unit)) := by
  obtain ⟨H⟩ := h
  have hP : Continuous fun z : I × (M ⊕ Unit → I) => (H (z.1, fstCoords z.2)).val :=
    continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (fstCoords.continuous.comp continuous_snd)))
  have ht : Continuous fun z : I × (M ⊕ Unit → I) => z.2 (.inr ()) :=
    (continuous_apply _).comp continuous_snd
  let G : C(I × (M ⊕ Unit → I), Gm (κ ⊕ κ)) :=
    ⟨fun z => gunit (H (z.1, fstCoords z.2)).val (H (z.1, fstCoords z.2)).property
        (halfZ (z.2 (.inr ())) ^ 2) (halfZc (z.2 (.inr ())) ^ 2) (sq_mul _),
      Units.continuous_iff.mpr ⟨continuous_gm hP ((continuous_halfZ.comp ht).pow 2),
        continuous_gm hP ((continuous_halfZc.comp ht).pow 2)⟩⟩
  have hb : Continuous fun z : I × (M ⊕ Unit → I) => (baseMap (κ := κ) z.2)⁻¹ :=
    (baseMap.continuous.comp continuous_snd).inv
  refine ⟨{ toFun := fun z => G z * (baseMap z.2)⁻¹
            continuous_toFun := G.continuous.mul hb
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun t x hx => ?_ }⟩
  · change G (0, x) * _ = projMap q x * _
    congr 1
    apply Units.ext
    change gm (H (0, fstCoords x)).val _ = gm (q (fstCoords x)).val _
    rw [H.apply_zero]
    rfl
  · change G (1, x) * _ = projMap q' x * _
    congr 1
    apply Units.ext
    change gm (H (1, fstCoords x)).val _ = gm (q' (fstCoords x)).val _
    rw [H.apply_one]
    rfl
  · change G (t, x) * (baseMap x)⁻¹ = fmap q x
    rw [fmap_boundary q x hx, mul_inv_eq_one]
    obtain ⟨i | ⟨⟩, hi⟩ := hx
    · have h : (H (t, fstCoords x)).val = base κ ℂ :=
        congrArg Subtype.val ((H.prop' t (fstCoords x) ⟨i, hi⟩).trans
          (q.property (fstCoords x) ⟨i, hi⟩))
      apply Units.ext
      change gm (H (t, fstCoords x)).val _ = gm (base κ ℂ) _
      rw [h]
    · apply Units.ext
      change gm (H (t, fstCoords x)).val (halfZ (x (.inr ())) ^ 2) =
        gm (base κ ℂ) (halfZ (x (.inr ())) ^ 2)
      rw [(halfZ_end hi).1, gm_one, gm_one]

def oneL : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => Complex.I • 1

theorem isCliff_one : IsCliff oneL := by
  intro y
  simp only [lin, oneL, Fin.sum_univ_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul]
  match_scalars
  linear_combination (y 0 : ℂ) ^ 2 * Complex.I_sq

theorem sunit_line (t : I) (x : Fin 1 → I) (hx : x = fun _ => t) :
    (cunit oneL isCliff_one x).val = halfZ t ^ 2 • 1 ∧
      (cunit oneL isCliff_one x)⁻¹.val = halfZc t ^ 2 • 1 := by
  have hv : cubeVec x = lineV t := by
    subst hx
    rfl
  have hD : Real.sqrt (halfDen t) ^ 2 = halfDen t := Real.sq_sqrt (halfDen_pos t).le
  have hD0 : (halfDen t : ℂ) ≠ 0 := by exact_mod_cast (halfDen_pos t).ne'
  have hDc : (Real.sqrt (halfDen t) : ℂ) ^ 2 = halfDen t := by exact_mod_cast hD
  have hs0 : (Real.sqrt (halfDen t) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (halfDen_pos t)).ne'
  have hu : Bott.u (lineV t) = halfQ t ^ 2 - halfP t ^ 2 := by
    change (Bott.b (lineV t) - Bott.a (lineV t) ^ 2) / halfDen t =
      (tcoord t / Real.sqrt (halfDen t)) ^ 2 - (Bott.a (lineV t) / Real.sqrt (halfDen t)) ^ 2
    rw [div_pow, div_pow, hD, ← sub_div]
    simp [Bott.b, lineV]
  have hy : Bott.y (lineV t) 0 = 2 * halfQ t * halfP t := by
    change 2 * Bott.a (lineV t) / halfDen t * tcoord t =
      2 * (tcoord t / Real.sqrt (halfDen t)) * (Bott.a (lineV t) / Real.sqrt (halfDen t))
    conv_lhs => rw [← hD]
    ring
  have hl : lin oneL (Bott.y (lineV t)) =
      (Bott.y (lineV t) 0 : ℂ) • (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    simp [lin, oneL]
  constructor
  · change (Bott.u (cubeVec x) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
      lin oneL (Bott.y (cubeVec x)) = _
    rw [hv, hl, hu, hy]
    unfold halfZ
    push_cast
    match_scalars
    linear_combination -(halfP t : ℂ) ^ 2 * Complex.I_sq
  · change (Bott.u (cubeVec x) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      lin oneL (Bott.y (cubeVec x)) = _
    rw [hv, hl, hu, hy]
    unfold halfZc
    push_cast
    match_scalars
    linear_combination -(halfP t : ℂ) ^ 2 * Complex.I_sq

def oneE (κ : Type) : κ × (Fin 1 ⊕ Fin 1) ≃ κ ⊕ κ :=
  (Equiv.prodSumDistrib κ (Fin 1) (Fin 1)).trans
    (Equiv.sumCongr (Equiv.prodUnique κ (Fin 1)) (Equiv.prodUnique κ (Fin 1)))

omit [Fintype κ] in
theorem mix_scalar {P : Matrix κ κ ℂ} (a b c d : ℂ) :
    mix P (fromBlocks (a • 1) (b • 1) (c • 1) (d • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
        (base (Fin 1) ℂ) =
      (fromBlocks (gm P a) (b • P) (c • P) (d • P)).submatrix (oneE κ) (oneE κ) := by
  ext ⟨i, k | k⟩ ⟨j, l | l⟩ <;>
  · obtain rfl := Subsingleton.elim k l
    simp [mix, skron, base, gm, oneE, Matrix.one_apply]
    all_goals ring

theorem cl_gm {P : Matrix κ κ ℂ} (hP : P * P = P) (a b : ℂ) :
    cl (gm P a) (gm P b) = fromBlocks (gm P ((2 * a - a * b * a) * b))
      (((2 * a - a * b * a) * (1 - b * a)) • P) (((1 - b * a) * b) • P)
      (((1 - b * a) * (1 - b * a)) • P) := by
  have h₁ : (2 : ℂ) • gm P a - gm P a * gm P b * gm P a = gm P (2 * a - a * b * a) := by
    rw [gm_mul hP, gm_mul hP]
    unfold gm
    module
  have h₂ : 1 - gm P b * gm P a = (1 - b * a) • P := by
    rw [gm_mul hP]
    unfold gm
    module
  have h₃ (x y : ℂ) : gm P x * (y • P) = (x * y) • P := by
    unfold gm
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, hP]
    module
  have h₄ (x y : ℂ) : (x • P) * gm P y = (x * y) • P := by
    unfold gm
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
    module
  have h₅ (x y : ℂ) : (x • P) * (y • P) = (x * y) • P := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, mul_comm]
  rw [cl_eq, h₁, h₂, gm_mul hP, h₃, h₄, h₅]

theorem cl_scalar (a b : ℂ) :
    cl (a • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (b • 1) =
      fromBlocks (((2 * a - a * b * a) * b) • 1) (((2 * a - a * b * a) * (1 - b * a)) • 1)
        (((1 - b * a) * b) • 1) (((1 - b * a) * (1 - b * a)) • 1) := by
  have h (x : ℂ) : x • (1 : Matrix (Fin 1) (Fin 1) ℂ) = gm 1 x := by
    unfold gm
    module
  rw [h a, h b, cl_gm (Matrix.one_mul 1), ← h]

theorem mix_bd {P : Matrix κ κ ℂ} (hP : P * P = P) (z z' : ℂ) (l : ℝ) :
    mix P (bd (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (z' • 1) l) (base (Fin 1) ℂ) =
      (bd (gm P z) (gm P z') l).submatrix (oneE κ) (oneE κ) := by
  have h₁ (w : ℂ) : 1 + (l : ℂ) • (w • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1) =
      (1 + (l : ℂ) * (w - 1)) • 1 := by module
  have h₂ (w : ℂ) : 1 + (l : ℂ) • (gm P w - 1) = gm P (1 + (l : ℂ) * (w - 1)) := by
    unfold gm
    module
  unfold bd
  rw [h₁, h₁, h₂, h₂, cl_scalar, cl_gm hP, mix_scalar]

def assocE (M : Type) : (M ⊕ Unit) ⊕ Unit ≃ M ⊕ (Fin 1 ⊕ Unit) :=
  (Equiv.sumAssoc M Unit Unit).trans
    (Equiv.sumCongr (Equiv.refl M) (Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1)) (Equiv.refl Unit)))

theorem tens_line (q : Cubes ℂ κ M) :
    Stably (tens q (qcube oneL isCliff_one))
      (Bost.Period.changeAxes (assocE M) (dcube (fmap q) (fmap_boundary q))) := by
  let b : C((M ⊕ Unit → I), Gm (κ ⊕ κ)) := baseMap
  have hF (x : M ⊕ Unit → I) : (fmap q * b) x = projMap q x := by
    change projMap q x * (baseMap x)⁻¹ * baseMap x = projMap q x
    rw [inv_mul_cancel_right]
  have hb : ∀ x ∈ Cube.boundary (M ⊕ Unit), (fmap q * b) x = b x := fun x hx =>
    (hF x).trans (proj_base q x hx)
  have e : tens q (qcube oneL isCliff_one) =
      Bost.Period.changeAxes (assocE M)
        (Cubes.inCoords (oneE (κ ⊕ κ)).symm (delta (fmap q * b) b hb)) := by
    refine GenLoop.ext _ _ fun x => Subtype.ext ?_
    let y : (M ⊕ Unit) ⊕ Unit → I := x ∘ assocE M
    let t := y (.inl (.inr ()))
    have hm : (fstCoords (fun i => x (.inr i)) : Fin 1 → I) = fun _ => t := by
      funext k
      obtain rfl := Subsingleton.elim k 0
      rfl
    have hu := sunit_line t _ hm
    let P := (q (fstCoords (fstCoords y))).val
    have hP : P * P = P := (q _).property
    have hQ : (qcube oneL isCliff_one (fun i => x (.inr i))).val =
        bd (halfZ t ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (halfZc t ^ 2 • 1)
          (lam (y (.inr ()))) := by
      change bd (cunit oneL isCliff_one (fstCoords (fun i => x (.inr i)))).val
        (cunit oneL isCliff_one (fstCoords (fun i => x (.inr i))))⁻¹.val _ = _
      rw [hu.1, hu.2]
      rfl
    change difference
        (mix P (qcube oneL isCliff_one (fun i => x (.inr i))).val (base (Fin 1) ℂ))
        (mix (base κ ℂ) (qcube oneL isCliff_one (fun i => x (.inr i))).val (base (Fin 1) ℂ)) =
      (difference (bd ((fmap q * b) (fstCoords y)).val
          ((fmap q * b) (fstCoords y))⁻¹.val (lam (y (.inr ()))))
        (bd (b (fstCoords y)).val (b (fstCoords y))⁻¹.val
          (lam (y (.inr ()))))).submatrix (pair (oneE (κ ⊕ κ))) (pair (oneE (κ ⊕ κ)))
    rw [hQ, mix_bd hP, mix_bd (base_idem' κ ℂ), difference_reindex, hF]
    rfl
  rw [e]
  have h₁ : Stably (delta (fmap q * b) b hb) (dcube (fmap q) (fmap_boundary q)) :=
    (delta_mul (fmap q) b (fmap_boundary q) hb).trans
      (delta_one (fmap q) (fmap_boundary q))
  exact (Stably.changeAxes (Stably.of_expands
    (expands_relabel (delta (fmap q * b) b hb) (oneE (κ ⊕ κ)).symm)).symm
      (assocE M)).trans (Stably.changeAxes h₁ (assocE M))

end Bost.RealComplex
