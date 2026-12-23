module

public import Bost.RealComplex.StepTwo

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

variable {L : Fin n → Matrix κ κ ℂ} (hL : IsCliff L)

def rotK : GenLoop ((Fin n ⊕ Unit) ⊕ Unit) (Sph (n + 2)) (north (n + 2)) :=
  susCube oneW halfP (-halfQ) oneW_outer halfPQ' (halfP_end (.inl rfl)) (halfP_end (.inr rfl))

def rotUnit : C((((Fin n ⊕ Unit) ⊕ Unit) → I), Gm (κ ⊕ κ)) :=
  ⟨fun x => sunit (dblL L) (isCliff_dbl hL) (rotK x),
    (continuous_sunit _ _).comp (rotK (n := n)).val.continuous⟩

def stdUnit : C((((Fin n ⊕ Unit) ⊕ Unit) → I), Gm (κ ⊕ κ)) :=
  ⟨fun x => sunit (dblL L) (isCliff_dbl hL) (sph (extv oneW 1 x)),
    (continuous_sunit _ _).comp (continuous_sph.comp (extv (oneW (n := n)) 1).continuous)⟩

theorem rotUnit_boundary : ∀ x ∈ Cube.boundary ((Fin n ⊕ Unit) ⊕ Unit), rotUnit hL x = 1 :=
  fun x hx => by
    change sunit (dblL L) (isCliff_dbl hL) (rotK x) = 1
    rw [show rotK (n := n) x = north (n + 2) from (rotK (n := n)).property x hx, sunit_north]

theorem stdUnit_boundary : ∀ x ∈ Cube.boundary ((Fin n ⊕ Unit) ⊕ Unit), stdUnit hL x = 1 :=
  fun x hx => by
    change sunit (dblL L) (isCliff_dbl hL) (sph (extv oneW 1 x)) = 1
    rw [sph_outer _ (extv_outer oneW oneW_outer 1 abs_one x hx), sunit_north]

theorem rot_std : (rotUnit hL).HomotopicRel (stdUnit hL)
    (Cube.boundary ((Fin n ⊕ Unit) ⊕ Unit)) := by
  have h : GenLoop.Homotopic (rotK (n := n)) (stdCube (extv oneW 1)
      (extv_outer oneW oneW_outer 1 abs_one)) := by
    refine susCube_homotopic oneW halfP (-halfQ) oneW_outer halfPQ' halfP_nonneg
      (halfP_end (.inl rfl)) (halfP_end (.inr rfl)) 1 abs_one fun t _ _ => ?_
    change -(tcoord t / Real.sqrt (halfDen t)) * (1 * tcoord t) ≤ 0
    have h : 0 ≤ tcoord t ^ 2 / Real.sqrt (halfDen t) :=
      div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have he : -(tcoord t / Real.sqrt (halfDen t)) * (1 * tcoord t) =
        -(tcoord t ^ 2 / Real.sqrt (halfDen t)) := by ring
    rw [he]
    exact neg_nonpos.mpr h
  obtain ⟨H⟩ := h
  let f : C(Sph (n + 2), Gm (κ ⊕ κ)) :=
    ⟨sunit (dblL L) (isCliff_dbl hL), continuous_sunit _ _⟩
  exact ⟨{ toFun := fun z => f (H z)
           continuous_toFun := f.continuous.comp H.continuous
           map_zero_left := fun x => congrArg f (H.apply_zero x)
           map_one_left := fun x => congrArg f (H.apply_one x)
           prop' := fun t x hx => congrArg f (H.prop' t x hx) }⟩

def angle (t : I) : ℝ := Real.arccos (halfQ t)

theorem continuous_angle : Continuous angle := Real.continuous_arccos.comp halfQ.continuous

theorem exp_angle (t : I) : Complex.exp ((angle t : ℂ) * Complex.I) = halfZ t := by
  have h1 : halfQ t ^ 2 ≤ 1 := by nlinarith [halfPQ t, sq_nonneg (halfP t)]
  have h2 : -1 ≤ halfQ t ∧ halfQ t ≤ 1 := abs_le_one_iff_mul_self_le_one.mp
    (abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact h1)) |> abs_le.mp ∘
      abs_le_one_iff_mul_self_le_one.mpr
  have hc : Real.cos (angle t) = halfQ t := Real.cos_arccos h2.1 h2.2
  have hs : Real.sin (angle t) = halfP t := by
    unfold angle
    rw [Real.sin_arccos, show 1 - halfQ t ^ 2 = halfP t ^ 2 by linear_combination -halfPQ t,
      Real.sqrt_sq (halfP_nonneg t)]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rfl

def twist (w w' : ℂ) (h : w * w' = 1) : Gm (κ ⊕ κ) where
  val := fromBlocks 1 0 0 (w • 1)
  inv := fromBlocks 1 0 0 (w' • 1)
  val_inv := by simp [fromBlocks_multiply, smul_smul, mul_comm w' w, h, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, smul_smul, h, fromBlocks_one]

theorem rot_identity (t : I) (o y0 : ℝ) (Λ : Matrix κ κ ℂ) :
    fromBlocks (1 : Matrix κ κ ℂ) 0 0 (halfZ t • 1) *
        ((1 + (halfZ t ^ 2 - 1) • fromBlocks ((((1 + o) / 2 : ℝ) : ℂ) • 1)
            (((y0 / 2 : ℝ) : ℂ) • 1 + (1 / 2 : ℂ) • Λ)
            (((y0 / 2 : ℝ) : ℂ) • 1 - (1 / 2 : ℂ) • Λ) ((((1 - o) / 2 : ℝ) : ℂ) • 1)) *
          fromBlocks (halfZc t ^ 2 • 1) 0 0 1) =
      fromBlocks
          ((((1 - (1 - o) * halfP t ^ 2 : ℝ)) : ℂ) • 1 -
            (Complex.I * (((1 - o) * halfP t * halfQ t : ℝ) : ℂ)) • 1)
          ((Complex.I * ((halfP t * y0 : ℝ) : ℂ)) • 1 + (Complex.I * (halfP t : ℂ)) • Λ)
          ((Complex.I * ((halfP t * y0 : ℝ) : ℂ)) • 1 - (Complex.I * (halfP t : ℂ)) • Λ)
          ((((1 - (1 - o) * halfP t ^ 2 : ℝ)) : ℂ) • 1 +
            (Complex.I * (((1 - o) * halfP t * halfQ t : ℝ) : ℂ)) • 1) *
        fromBlocks (1 : Matrix κ κ ℂ) 0 0 (halfZ t • 1) := by
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq, neg_add_cancel]
  have hpq : (halfP t : ℂ) ^ 2 + (halfQ t : ℂ) ^ 2 - 1 = 0 := by
    rw [sub_eq_zero]
    exact_mod_cast halfPQ t
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one]
  congr 1 <;>
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add,
      smul_sub, smul_smul] <;>
    simp only [halfZ, halfZc] <;> push_cast <;> match_scalars <;> first
    | linear_combination ((1 / 2) * (halfP t : ℂ) ^ 2 + (-1 / 2) * (halfP t : ℂ) ^ 2 * (o : ℂ)
        + (-1) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ) ^ 2
        + (-1) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ) ^ 2 * (o : ℂ)
        + (-1 / 2) * (halfP t : ℂ) ^ 4 + (-1 / 2) * (halfP t : ℂ) ^ 4 * (o : ℂ)
        + (1 / 2) * (halfP t : ℂ) ^ 4 * Complex.I ^ 2
        + (1 / 2) * (halfP t : ℂ) ^ 4 * Complex.I ^ 2 * (o : ℂ)) * hI +
        ((1) + (1 / 2) * (halfQ t : ℂ) ^ 2 + (1 / 2) * (halfQ t : ℂ) ^ 2 * (o : ℂ)
        + (1 / 2) * (halfP t : ℂ) ^ 2 + (1 / 2) * (halfP t : ℂ) ^ 2 * (o : ℂ)) * hpq
    | linear_combination ((-1 / 2) * (halfP t : ℂ) ^ 2 * (y0 : ℂ)) * hI +
        ((1 / 2) * (y0 : ℂ)) * hpq
    | linear_combination ((-1 / 2) * (halfP t : ℂ) ^ 2) * hI + (1 / 2) * hpq
    | linear_combination ((1 / 2) * (halfP t : ℂ) ^ 2 * (y0 : ℂ)) * hI +
        ((-1 / 2) * (y0 : ℂ)) * hpq
    | linear_combination ((1 / 2) * (halfP t : ℂ) ^ 2) * hI + (-1 / 2) * hpq
    | linear_combination ((1 / 2) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ) * (y0 : ℂ)
        + (-1) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ) ^ 3 * (y0 : ℂ)
        + (-1 / 2) * (halfP t : ℂ) ^ 3 * Complex.I * (y0 : ℂ)
        + (-1) * (halfP t : ℂ) ^ 3 * (halfQ t : ℂ) ^ 2 * Complex.I * (y0 : ℂ)
        + (-1 / 2) * (halfP t : ℂ) ^ 4 * (halfQ t : ℂ) * (y0 : ℂ)
        + (1 / 2) * (halfP t : ℂ) ^ 4 * (halfQ t : ℂ) * Complex.I ^ 2 * (y0 : ℂ)
        + (-1 / 2) * (halfP t : ℂ) ^ 5 * Complex.I * (y0 : ℂ)
        + (1 / 2) * (halfP t : ℂ) ^ 5 * Complex.I ^ 3 * (y0 : ℂ)) * hI +
        ((1 / 2) * (halfQ t : ℂ) ^ 3 * (y0 : ℂ) + (1) * (halfP t : ℂ) * Complex.I * (y0 : ℂ)
        + (1 / 2) * (halfP t : ℂ) * (halfQ t : ℂ) ^ 2 * Complex.I * (y0 : ℂ)
        + (1 / 2) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ) * (y0 : ℂ)
        + (1 / 2) * (halfP t : ℂ) ^ 3 * Complex.I * (y0 : ℂ)) * hpq
    | linear_combination ((-1 / 2) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ)
        + (1) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ) ^ 3
        + (1 / 2) * (halfP t : ℂ) ^ 3 * Complex.I
        + (1) * (halfP t : ℂ) ^ 3 * (halfQ t : ℂ) ^ 2 * Complex.I
        + (1 / 2) * (halfP t : ℂ) ^ 4 * (halfQ t : ℂ)
        + (-1 / 2) * (halfP t : ℂ) ^ 4 * (halfQ t : ℂ) * Complex.I ^ 2
        + (1 / 2) * (halfP t : ℂ) ^ 5 * Complex.I
        + (-1 / 2) * (halfP t : ℂ) ^ 5 * Complex.I ^ 3) * hI +
        ((-1 / 2) * (halfQ t : ℂ) ^ 3 + (-1) * (halfP t : ℂ) * Complex.I
        + (-1 / 2) * (halfP t : ℂ) * (halfQ t : ℂ) ^ 2 * Complex.I
        + (-1 / 2) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ)
        + (-1 / 2) * (halfP t : ℂ) ^ 3 * Complex.I) * hpq
    | linear_combination ((1 / 2) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ)
        + (-1 / 2) * (halfP t : ℂ) ^ 2 * (halfQ t : ℂ) * (o : ℂ)
        + (1 / 2) * (halfP t : ℂ) ^ 3 * Complex.I
        + (-1 / 2) * (halfP t : ℂ) ^ 3 * Complex.I * (o : ℂ)) * hI +
        ((1 / 2) * (halfQ t : ℂ) + (-1 / 2) * (halfQ t : ℂ) * (o : ℂ)
        + (1 / 2) * (halfP t : ℂ) * Complex.I
        + (-1 / 2) * (halfP t : ℂ) * Complex.I * (o : ℂ)) * hpq

theorem fmap_eq (x : ((Fin n ⊕ Unit) ⊕ Unit) → I) :
    twist (κ := κ) (halfZ (x (.inr ()))) (halfZc (x (.inr ()))) (halfZ_mul _) *
        fmap (prCube hL (stdCube (oneW (n := n)) oneW_outer)) x =
      rotUnit hL x * twist (halfZ (x (.inr ()))) (halfZc (x (.inr ()))) (halfZ_mul _) := by
  let t := x (.inr ())
  let w := oneW (n := n) (fstCoords x)
  let o := Bott.u w
  let y := Bott.y w
  let Λ := lin L (fun j => y j.succ)
  have hP : (prCube hL (stdCube (oneW (n := n)) oneW_outer) (fstCoords x)).val =
      fromBlocks ((((1 + o) / 2 : ℝ) : ℂ) • 1)
        (((y 0 / 2 : ℝ) : ℂ) • 1 + (1 / 2 : ℂ) • Λ)
        (((y 0 / 2 : ℝ) : ℂ) • 1 - (1 / 2 : ℂ) • Λ) ((((1 - o) / 2 : ℝ) : ℂ) • 1) := by
    change (1 / 2 : ℂ) • (1 + fromBlocks ((o : ℂ) • 1) ((y 0 : ℂ) • 1 + Λ)
      ((y 0 : ℂ) • 1 - Λ) (-((o : ℂ) • 1))) = _
    rw [← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
    congr 1 <;> push_cast <;> module
  have hE : gm (base κ ℂ) (halfZc t ^ 2) = fromBlocks (halfZc t ^ 2 • 1) 0 0 1 := by
    unfold gm base
    rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp only [smul_zero, add_zero]
    congr 1
    module
  have hk := susCube_val oneW halfP (-halfQ) oneW_outer halfPQ' (halfP_end (.inl rfl))
    (halfP_end (.inr rfl)) x
  have hl : lin L (fun j => halfP t * y j.succ) = (halfP t : ℂ) • Λ := by
    unfold Λ lin
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, Complex.ofReal_mul]
  have hR : (rotUnit hL x).val =
      fromBlocks
        ((((1 - (1 - o) * halfP t ^ 2 : ℝ)) : ℂ) • 1 -
          (Complex.I * (((1 - o) * halfP t * halfQ t : ℝ) : ℂ)) • 1)
        ((Complex.I * ((halfP t * y 0 : ℝ) : ℂ)) • 1 + (Complex.I * (halfP t : ℂ)) • Λ)
        ((Complex.I * ((halfP t * y 0 : ℝ) : ℂ)) • 1 - (Complex.I * (halfP t : ℂ)) • Λ)
        ((((1 - (1 - o) * halfP t ^ 2 : ℝ)) : ℂ) • 1 +
          (Complex.I * (((1 - o) * halfP t * halfQ t : ℝ) : ℂ)) • 1) := by
    have h0 : (rotK (n := n) x).1.2 0 = (1 - o) * halfP t * halfQ t := by
      change (susCube oneW halfP (-halfQ) oneW_outer halfPQ' (halfP_end (.inl rfl))
        (halfP_end (.inr rfl)) x).1.2 0 = _
      rw [hk]
      change -((1 - o) * halfP t * (-halfQ t)) = _
      ring
    have h1 : (rotK (n := n) x).1.2 1 = halfP t * y 0 := by
      change (susCube oneW halfP (-halfQ) oneW_outer halfPQ' (halfP_end (.inl rfl))
        (halfP_end (.inr rfl)) x).1.2 1 = _
      rw [hk]
      rfl
    have h2 : (fun j : Fin n => (rotK (n := n) x).1.2 j.succ.succ) =
        fun j => halfP t * y j.succ := by
      funext j
      change (susCube oneW halfP (-halfQ) oneW_outer halfPQ' (halfP_end (.inl rfl))
        (halfP_end (.inr rfl)) x).1.2 j.succ.succ = _
      rw [hk]
      rfl
    have h3 : (rotK (n := n) x).1.1 = 1 - (1 - o) * halfP t ^ 2 := by
      change (susCube oneW halfP (-halfQ) oneW_outer halfPQ' (halfP_end (.inl rfl))
        (halfP_end (.inr rfl)) x).1.1 = _
      rw [hk]
    change ((rotK (n := n) x).1.1 : ℂ) • (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) +
      lin (dblL L) (rotK (n := n) x).1.2 = _
    rw [lin_dbl, h0, h1, h2, h3, hl, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp only [smul_zero, zero_add, smul_smul, sub_eq_add_neg]
  apply Units.ext
  change fromBlocks 1 0 0 (halfZ t • 1) *
      (gm (prCube hL (stdCube (oneW (n := n)) oneW_outer) (fstCoords x)).val (halfZ t ^ 2) *
        gm (base κ ℂ) (halfZc t ^ 2)) =
    (rotUnit hL x).val * fromBlocks 1 0 0 (halfZ t • 1)
  rw [hP, hE, hR]
  exact rot_identity t o (y 0) Λ

theorem fmap_rot : (rotUnit hL).HomotopicRel
    (fmap (prCube hL (stdCube (oneW (n := n)) oneW_outer)))
    (Cube.boundary ((Fin n ⊕ Unit) ⊕ Unit)) := by
  have hm (w w' : ℂ) (h : w * w' = 1) : w' * w = 1 := by rw [mul_comm, h]
  let e (z : I × (((Fin n ⊕ Unit) ⊕ Unit) → I)) : ℂ :=
    Complex.exp ((((z.1 : ℝ) * angle (z.2 (.inr ())) : ℝ) : ℂ) * Complex.I)
  let e' (z : I × (((Fin n ⊕ Unit) ⊕ Unit) → I)) : ℂ :=
    Complex.exp (-((((z.1 : ℝ) * angle (z.2 (.inr ())) : ℝ) : ℂ) * Complex.I))
  have hee (z) : e z * e' z = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1 : Continuous fun z : I × (((Fin n ⊕ Unit) ⊕ Unit) → I) => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun z : I × (((Fin n ⊕ Unit) ⊕ Unit) → I) => angle (z.2 (.inr ())) :=
    continuous_angle.comp ((continuous_apply _).comp continuous_snd)
  have h3 : Continuous fun z : I × (((Fin n ⊕ Unit) ⊕ Unit) → I) =>
      (((z.1 : ℝ) * angle (z.2 (.inr ())) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (h1.mul h2)
  have ha : Continuous fun z : I × (((Fin n ⊕ Unit) ⊕ Unit) → I) =>
      (((z.1 : ℝ) * angle (z.2 (.inr ())) : ℝ) : ℂ) * Complex.I := h3.mul continuous_const
  have ce : Continuous e := Complex.continuous_exp.comp ha
  have ce' : Continuous e' := Complex.continuous_exp.comp ha.neg
  have hblock {f : I × (((Fin n ⊕ Unit) ⊕ Unit) → I) → ℂ} (hf : Continuous f) :
      Continuous fun z => fromBlocks (1 : Matrix κ κ ℂ) 0 0 (f z • (1 : Matrix κ κ ℂ)) :=
    continuous_const.matrix_fromBlocks continuous_const continuous_const
      (hf.smul continuous_const)
  let W : C(I × (((Fin n ⊕ Unit) ⊕ Unit) → I), Gm (κ ⊕ κ)) :=
    ⟨fun z => twist (e z) (e' z) (hee z),
      Units.continuous_iff.mpr ⟨hblock ce, hblock ce'⟩⟩
  have hg : Continuous fun z : I × (((Fin n ⊕ Unit) ⊕ Unit) → I) => rotUnit hL z.2 :=
    (rotUnit hL).continuous.comp continuous_snd
  have hW0 (x) : W (0, x) = 1 := by
    apply Units.ext
    change fromBlocks 1 0 0 (e (0, x) • 1) = 1
    have h : e (0, x) = 1 := by simp [e]
    rw [h, one_smul, fromBlocks_one]
  have hW1 (x) : W (1, x) =
      twist (halfZ (x (.inr ()))) (halfZc (x (.inr ()))) (halfZ_mul _) := by
    apply Units.ext
    change fromBlocks 1 0 0 (e (1, x) • 1) = fromBlocks 1 0 0 (halfZ (x (.inr ())) • 1)
    have h : e (1, x) = halfZ (x (.inr ())) := by
      simp only [e, Set.Icc.coe_one, one_mul]
      exact exp_angle _
    rw [h]
  refine ⟨{ toFun := fun z => (W z)⁻¹ * rotUnit hL z.2 * W z
            continuous_toFun := (W.continuous.inv.mul hg).mul W.continuous
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun t x hx => ?_ }⟩
  · change (W (0, x))⁻¹ * rotUnit hL x * W (0, x) = rotUnit hL x
    rw [hW0, inv_one, one_mul, mul_one]
  · change (W (1, x))⁻¹ * rotUnit hL x * W (1, x) = _
    rw [hW1, mul_assoc, ← fmap_eq hL x, inv_mul_cancel_left]
  · change (W (t, x))⁻¹ * rotUnit hL x * W (t, x) = rotUnit hL x
    rw [rotUnit_boundary hL x hx, mul_one, inv_mul_cancel]

def stepE (n : ℕ) : Fin (n + 2) ⊕ Unit ≃ ((Fin n ⊕ Unit) ⊕ Unit) ⊕ Unit where
  toFun := Sum.elim
    (Fin.cons (α := fun _ => ((Fin n ⊕ Unit) ⊕ Unit) ⊕ Unit) (.inl (.inr ()))
      (Fin.cons (α := fun _ => ((Fin n ⊕ Unit) ⊕ Unit) ⊕ Unit) (.inl (.inl (.inr ())))
        fun j => .inl (.inl (.inl j))))
    fun _ => .inr ()
  invFun := Sum.elim (Sum.elim (Sum.elim (fun j => .inl j.succ.succ) fun _ => .inl 1)
    fun _ => .inl 0) fun _ => .inr ()
  left_inv := by
    rintro (i | ⟨⟩)
    · induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        induction i using Fin.cases with
        | zero => rfl
        | succ i => rfl
    · rfl
  right_inv := by rintro (((j | ⟨⟩) | ⟨⟩) | ⟨⟩) <;> rfl

theorem stdUnit_cube :
    dcube (stdUnit hL) (stdUnit_boundary hL) =
      Bost.Period.changeAxes (stepE n) (qcube (dblL L) (isCliff_dbl hL)) := by
  refine GenLoop.ext _ _ fun x => Subtype.ext ?_
  have h : extv (oneW (n := n)) 1 (fstCoords x) =
      cubeVec (fstCoords (fun i => x (stepE n i))) := by
    funext i
    induction i using Fin.cases with
    | zero => exact one_mul _
    | succ i =>
      induction i using Fin.cases with
      | zero => exact one_mul _
      | succ i => rfl
  change bd (sunit (dblL L) (isCliff_dbl hL) (sph (extv oneW 1 (fstCoords x)))).val
      (sunit (dblL L) (isCliff_dbl hL) (sph (extv oneW 1 (fstCoords x))))⁻¹.val _ =
    bd (sunit (dblL L) (isCliff_dbl hL) (sph (cubeVec (fstCoords (fun i => x (stepE n i)))))).val
      (sunit (dblL L) (isCliff_dbl hL)
        (sph (cubeVec (fstCoords (fun i => x (stepE n i))))))⁻¹.val _
  rw [h]
  rfl

def stepAxes (n : ℕ) : Fin (n + 2) ⊕ Unit ≃ (Fin n ⊕ Unit) ⊕ (Fin 1 ⊕ Unit) :=
  (stepE n).trans (assocE (Fin n ⊕ Unit))

theorem step_bott :
    Stably (tens (qcube L hL) (qcube oneL isCliff_one))
      (Bost.Period.changeAxes (stepAxes n) (qcube (dblL L) (isCliff_dbl hL))) := by
  have h₁ := dcube_hom (fmap_boundary (qcube L hL))
    (fmap_boundary (prCube hL (stdCube (oneW (n := n)) oneW_outer)))
    (fmap_hom (qcube_proj hL))
  have h₂ := dcube_hom (fmap_boundary (prCube hL (stdCube (oneW (n := n)) oneW_outer)))
    (stdUnit_boundary hL) ((fmap_rot hL).symm.trans (rot_std hL))
  have h := h₁.trans h₂
  rw [stdUnit_cube] at h
  exact (tens_line (qcube L hL)).trans
    (Stably.of_homotopic (Bost.Period.preservesHomotopy (assocE (Fin n ⊕ Unit)) h))

end Bost.RealComplex
