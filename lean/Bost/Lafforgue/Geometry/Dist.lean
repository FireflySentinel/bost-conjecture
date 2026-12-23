module

public import Bost.Lafforgue.Geometry.Frame
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Bost.Lafforgue.Geometry.Frob
open NormedSpace Set Filter Topology

namespace Bost.Lafforgue.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem neg_symm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : (-A)ᵀ = -A := by rw [Matrix.transpose_neg, hA]

omit [Fintype ι] [DecidableEq ι] in
theorem smul_symm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (c : ℝ) : (c • A)ᵀ = c • A := by
  rw [Matrix.transpose_smul, hA]

omit [Fintype ι] [DecidableEq ι] in
theorem two_smul_half (X : Matrix ι ι ℝ) : (2 : ℝ) • ((1 / 2 : ℝ) • X) = X := by
  rw [smul_smul]
  norm_num

noncomputable def act (g A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • logm (g * exp ((2 : ℝ) • A) * gᵀ)

theorem act_transpose (g A : Matrix ι ι ℝ) : (act g A)ᵀ = act g A := by
  rw [act, Matrix.transpose_smul, logm_transpose]

theorem isPosM_conj_exp {g A : Matrix ι ι ℝ} (hg : IsUnit g) (hA : Aᵀ = A) :
    IsPosM (g * exp ((2 : ℝ) • A) * gᵀ) :=
  (isPosM_exp (smul_symm hA 2)).congr hg

theorem exp_two_act {g A : Matrix ι ι ℝ} (hg : IsUnit g) (hA : Aᵀ = A) :
    exp ((2 : ℝ) • act g A) = g * exp ((2 : ℝ) • A) * gᵀ := by
  rw [act, two_smul_half, exp_logm (isPosM_conj_exp hg hA)]

theorem act_of_exp_eq {g A B : Matrix ι ι ℝ} (hB : Bᵀ = B)
    (h : exp ((2 : ℝ) • B) = g * exp ((2 : ℝ) • A) * gᵀ) : act g A = B := by
  rw [act, ← h, logm_exp (smul_symm hB 2), smul_smul]
  norm_num

theorem act_one {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : act 1 A = A :=
  act_of_exp_eq hA (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])

theorem act_mul {g h A : Matrix ι ι ℝ} (hg : IsUnit g) (hh : IsUnit h) (hA : Aᵀ = A) :
    act (g * h) A = act g (act h A) := by
  refine act_of_exp_eq (act_transpose _ _) ?_
  rw [exp_two_act hg (act_transpose _ _), exp_two_act hh hA, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem act_exp_zero {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : act (exp A) 0 = A :=
  act_of_exp_eq hA (by rw [smul_zero, exp_zero, Matrix.mul_one, exp_transpose_eq hA, exp_two_smul])

theorem act_exp_neg_self {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : act (exp (-A)) A = 0 :=
  act_of_exp_eq Matrix.transpose_zero (by
    rw [smul_zero, exp_zero, exp_transpose_eq (neg_symm hA), exp_two_smul]
    simp only [← Matrix.mul_assoc]
    rw [exp_neg_mul_exp, Matrix.one_mul, exp_mul_exp_neg])

theorem act_orth {O A : Matrix ι ι ℝ} (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1) (hA : Aᵀ = A) :
    act O A = O * A * Oᵀ :=
  act_of_exp_eq (transpose_conj hA) (by
    rw [show (2 : ℝ) • (O * A * Oᵀ) = O * ((2 : ℝ) • A) * Oᵀ by
      rw [Matrix.mul_smul, Matrix.smul_mul], exp_conj_orth h1 h2])

theorem exp_smul_add (A : Matrix ι ι ℝ) (a b : ℝ) :
    exp ((a + b) • A) = exp (a • A) * exp (b • A) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left a).smul_right b)]

theorem act_exp_smul {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (s t : ℝ) :
    act (exp (s • A)) (t • A) = (s + t) • A := by
  refine act_of_exp_eq (smul_symm hA _) ?_
  rw [exp_transpose_eq (smul_symm hA s), smul_smul, smul_smul, ← exp_smul_add, ← exp_smul_add]
  congr 2
  ring

theorem exp_neg_act_mul {g A : Matrix ι ι ℝ} :
    exp (-act g A) * g * exp A * exp (-A) = exp (-act g A) * g := by
  rw [Matrix.mul_assoc _ (exp A), exp_mul_exp_neg, Matrix.mul_one]

noncomputable def polar (g A : Matrix ι ι ℝ) : Matrix ι ι ℝ := exp (-act g A) * g * exp A

theorem polar_mul_transpose {g A : Matrix ι ι ℝ} (hg : IsUnit g) (hA : Aᵀ = A) :
    polar g A * (polar g A)ᵀ = 1 := by
  have hB := act_transpose g A
  have e := exp_two_act hg hA
  rw [exp_two_smul, exp_two_smul] at e
  simp only [polar, Matrix.transpose_mul, exp_transpose_eq hA, exp_transpose_eq (neg_symm hB)]
  calc _ = exp (-act g A) * (g * (exp A * exp A) * gᵀ) * exp (-act g A) := by
          simp only [Matrix.mul_assoc]
    _ = exp (-act g A) * (exp (act g A) * exp (act g A)) * exp (-act g A) := by rw [e]
    _ = 1 := by
      simp only [← Matrix.mul_assoc]
      rw [exp_neg_mul_exp, Matrix.one_mul, exp_mul_exp_neg]

theorem polar_transpose_mul {g A : Matrix ι ι ℝ} (hg : IsUnit g) (hA : Aᵀ = A) :
    (polar g A)ᵀ * polar g A = 1 :=
  mul_eq_one_comm.mp (polar_mul_transpose hg hA)

theorem polar_mul_exp_neg (g A : Matrix ι ι ℝ) :
    polar g A * exp (-A) = exp (-act g A) * g := by
  rw [polar, exp_neg_act_mul]

theorem conj_act {g A : Matrix ι ι ℝ} (hA : Aᵀ = A) (X : Matrix ι ι ℝ) :
    exp (-act g A) * (g * X * gᵀ) * exp (-act g A) =
      polar g A * (exp (-A) * X * exp (-A)) * (polar g A)ᵀ := by
  have h1 := polar_mul_exp_neg g A
  have h2 : gᵀ * exp (-act g A) = exp (-A) * (polar g A)ᵀ := by
    have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, exp_transpose_eq (neg_symm hA),
      exp_transpose_eq (neg_symm (act_transpose g A)), eq_comm] at this
  calc _ = (exp (-act g A) * g) * X * (gᵀ * exp (-act g A)) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← h1, h2]
      simp only [Matrix.mul_assoc]

theorem isPosM_sandwich {A X : Matrix ι ι ℝ} (hA : Aᵀ = A) (hX : IsPosM X) :
    IsPosM (exp (-A) * X * exp (-A)) := by
  have := hX.congr (isUnit_exp (-A))
  rwa [exp_transpose_eq (neg_symm hA)] at this

noncomputable def pdist (A B : Matrix ι ι ℝ) : ℝ :=
  ‖logm (exp (-A) * exp ((2 : ℝ) • B) * exp (-A))‖ / 2

noncomputable def vec (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ := act (exp (-A)) B

theorem vec_transpose (A B : Matrix ι ι ℝ) : (vec A B)ᵀ = vec A B := act_transpose _ _

theorem pdist_eq_norm_vec {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (B : Matrix ι ι ℝ) :
    pdist A B = ‖vec A B‖ := by
  rw [pdist, vec, act, exp_transpose_eq (neg_symm hA), norm_smul]
  norm_num
  ring

theorem pdist_act {g A C : Matrix ι ι ℝ} (hg : IsUnit g) (hA : Aᵀ = A) (hC : Cᵀ = C) :
    pdist (act g A) (act g C) = pdist A C := by
  rw [pdist, pdist, exp_two_act hg hC, conj_act hA,
    logm_conj_orth (polar_transpose_mul hg hA) (polar_mul_transpose hg hA)
      (isPosM_sandwich hA (isPosM_exp (smul_symm hC 2))),
    frob_norm_conj_orth (polar_transpose_mul hg hA)]

theorem pdist_zero_left {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : pdist 0 A = ‖A‖ := by
  rw [pdist, neg_zero, exp_zero, Matrix.one_mul, Matrix.mul_one, logm_exp (smul_symm hA 2),
    norm_smul]
  norm_num

theorem pdist_zero_right {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : pdist A 0 = ‖A‖ := by
  rw [pdist, smul_zero, exp_zero, Matrix.mul_one, ← exp_two_smul, logm_exp (smul_symm (neg_symm hA) 2),
    norm_smul, norm_neg]
  norm_num

theorem pdist_self (A : Matrix ι ι ℝ) : pdist A A = 0 := by
  rw [pdist, exp_two_smul]
  simp only [← Matrix.mul_assoc]
  rw [exp_neg_mul_exp, Matrix.one_mul, exp_mul_exp_neg, ← exp_zero, logm_exp Matrix.transpose_zero,
    norm_zero, zero_div]

theorem pdist_nonneg (A B : Matrix ι ι ℝ) : 0 ≤ pdist A B := div_nonneg (norm_nonneg _) zero_le_two

theorem act_exp_neg_eq_vec (A B : Matrix ι ι ℝ) : act (exp (-A)) B = vec A B := rfl

theorem pdist_comm {A C : Matrix ι ι ℝ} (hA : Aᵀ = A) (hC : Cᵀ = C) : pdist A C = pdist C A := by
  have hu := isUnit_exp (-A)
  rw [← pdist_act hu hA hC, ← pdist_act hu hC hA, act_exp_neg_self hA,
    pdist_zero_left (act_transpose _ _), pdist_zero_right (act_transpose _ _)]

theorem act_exp_inv {A B : Matrix ι ι ℝ} (_ : Aᵀ = A) (hB : Bᵀ = B) :
    act (exp A) (act (exp (-A)) B) = B := by
  rw [← act_mul (isUnit_exp A) (isUnit_exp (-A)) hB, exp_mul_exp_neg, act_one hB]

theorem eq_of_pdist_eq_zero {A C : Matrix ι ι ℝ} (hA : Aᵀ = A) (hC : Cᵀ = C)
    (h : pdist A C = 0) : A = C := by
  rw [pdist_eq_norm_vec hA, norm_eq_zero, vec] at h
  rw [← act_exp_inv hA hA, ← act_exp_inv hA hC, act_exp_neg_self hA, h]

theorem differentiableAt_logm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix ι ι ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hs : ∀ y, (f y)ᵀ = f y) (hx : IsPosM (f x)) :
    DifferentiableAt ℝ (fun y => logm (f y)) x := by
  have e : (fun y => logm (f y)) =
      fun y => (symSub ι).subtypeL (logS (symProj (f y))) := by
    funext y
    rw [symProj_of_symm (hs y)]
    rfl
  rw [e]
  have h1 : DifferentiableAt ℝ (⇑symProj ∘ f) x := symProj.differentiableAt.comp x hf
  have h2 : DifferentiableAt ℝ logS (symProj (f x)) := by
    rw [symProj_of_symm (hs x)]
    exact (contDiffAt_logS hx).differentiableAt (by simp)
  have h4 : DifferentiableAt ℝ (⇑(symSub ι).subtypeL ∘ (logS ∘ (⇑symProj ∘ f))) x :=
    (symSub ι).subtypeL.differentiableAt.comp x (h2.comp x h1)
  exact h4

theorem hasDerivAt_conj_exp {g : Matrix ι ι ℝ} {Y : ℝ → Matrix ι ι ℝ} {Y' : Matrix ι ι ℝ} {t : ℝ}
    (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => g * exp ((2 : ℝ) • Y s) * gᵀ)
      (g * dexp ((2 : ℝ) • Y t) ((2 : ℝ) • Y') * gᵀ) t := by
  have h1 : HasDerivAt (fun s => exp ((2 : ℝ) • Y s)) (dexp ((2 : ℝ) • Y t) ((2 : ℝ) • Y')) t :=
    HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_exp _) (hY.const_smul (2 : ℝ))
  exact (h1.const_mul g).mul_const gᵀ

theorem differentiableAt_act {g : Matrix ι ι ℝ} (hg : IsUnit g) {Y : ℝ → Matrix ι ι ℝ}
    {Y' : Matrix ι ι ℝ} {t : ℝ} (hY : HasDerivAt Y Y' t) (hs : ∀ s, (Y s)ᵀ = Y s) :
    DifferentiableAt ℝ (fun s => act g (Y s)) t := by
  have := differentiableAt_logm_comp (hasDerivAt_conj_exp (g := g) hY).differentiableAt
    (fun s => transpose_conj (exp_transpose_eq (smul_symm (hs s) 2))) (isPosM_conj_exp hg (hs t))
  exact this.const_smul (1 / 2 : ℝ)

theorem frameL_act {g : Matrix ι ι ℝ} (hg : IsUnit g) {Y : ℝ → Matrix ι ι ℝ} {Y' : Matrix ι ι ℝ}
    {t : ℝ} (hY : HasDerivAt Y Y' t) (hs : ∀ s, (Y s)ᵀ = Y s) :
    frameL (act g (Y t)) (deriv (fun s => act g (Y s)) t) =
      polar g (Y t) * frameL (Y t) Y' * (polar g (Y t))ᵀ := by
  have hD := (differentiableAt_act hg hY hs).hasDerivAt
  refine (frameL_of_exp_eq hD (hasDerivAt_conj_exp hY) (fun s => exp_two_act hg (hs s))).trans ?_
  rw [conj_act (hs t), map_smul, frameL_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num

theorem frameL_smul_self (A : Matrix ι ι ℝ) (t : ℝ) : frameL (t • A) A = A := by
  rw [frameL_apply, smul_smul, dexp_of_commute ((Commute.refl A).smul_left _),
    show (2 * t) • A = t • A + t • A by rw [← add_smul]; ring_nf,
    Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left _ |>.smul_right _)]
  have hc : Commute (exp (t • A)) A := ((Commute.refl A).smul_left t).exp_left
  rw [Matrix.mul_assoc (exp (t • A)), hc.eq]
  simp only [← Matrix.mul_assoc]
  rw [exp_neg_mul_exp, Matrix.one_mul, Matrix.mul_assoc, exp_mul_exp_neg, Matrix.mul_one]

noncomputable def geod (u : Matrix ι ι ℝ) (t : ℝ) (x : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  act (exp u) (t • vec u x)

theorem geod_transpose (u : Matrix ι ι ℝ) (t : ℝ) (x : Matrix ι ι ℝ) : (geod u t x)ᵀ = geod u t x :=
  act_transpose _ _

theorem geod_zero_left {x : Matrix ι ι ℝ} (hx : xᵀ = x) (t : ℝ) : geod 0 t x = t • x := by
  rw [geod, vec, neg_zero, exp_zero, act_one hx, act_one (smul_symm hx t)]

theorem geod_at_zero {u : Matrix ι ι ℝ} (hu : uᵀ = u) (x : Matrix ι ι ℝ) : geod u 0 x = u := by
  rw [geod, zero_smul, act_exp_zero hu]

theorem geod_at_one {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x) : geod u 1 x = x := by
  rw [geod, one_smul, vec, act_exp_inv hu hx]

omit [DecidableEq ι] in
theorem hasDerivAt_smul_const (c : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • c) c t := by
  have h := (hasDerivAt_id t).smul_const c
  simp only [id_eq, one_smul] at h
  exact h

theorem frameL_geod {u : Matrix ι ι ℝ} (x : Matrix ι ι ℝ) (t : ℝ) :
    frameL (geod u t x) (deriv (fun s => geod u s x) t) =
      polar (exp u) (t • vec u x) * vec u x * (polar (exp u) (t • vec u x))ᵀ := by
  have := frameL_act (isUnit_exp u) (hasDerivAt_smul_const (vec u x) t)
    (fun s => smul_symm (vec_transpose u x) s)
  rw [frameL_smul_self] at this
  exact this

theorem norm_frameL_geod {u : Matrix ι ι ℝ} (hu : uᵀ = u) (x : Matrix ι ι ℝ) (t : ℝ) :
    ‖frameL (geod u t x) (deriv (fun s => geod u s x) t)‖ = pdist u x := by
  rw [frameL_geod, frob_norm_conj_orth (polar_transpose_mul (isUnit_exp u)
    (smul_symm (vec_transpose u x) t)), pdist_eq_norm_vec hu]

theorem hasDerivAt_geod (u x : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s => geod u s x) (deriv (fun s => geod u s x) t) t :=
  (differentiableAt_act (isUnit_exp u) (hasDerivAt_smul_const (vec u x) t)
    (fun s => smul_symm (vec_transpose u x) s)).hasDerivAt

theorem norm_sub_le_pdist {u x : Matrix ι ι ℝ} (hu : uᵀ = u) (hx : xᵀ = x) :
    ‖x - u‖ ≤ pdist u x := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (fun s => geod u s x) t‖ ≤ pdist u x := fun t _ => by
    rw [← norm_frameL_geod hu x t]
    exact norm_le_frameL (geod_transpose u t x) _
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => geod u s x) (fun t _ => (hasDerivAt_geod u x t).hasDerivWithinAt)
    (fun t ht => hb t (Ico_subset_Icc_self ht)) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [geod_at_one hu hx, geod_at_zero hu, sub_zero, mul_one] at this
  exact this

theorem pdist_triangle {A B C : Matrix ι ι ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hC : Cᵀ = C) :
    pdist A C ≤ pdist A B + pdist B C := by
  have hu := isUnit_exp (-A)
  rw [← pdist_act hu hA hC, ← pdist_act hu hA hB, ← pdist_act hu hB hC, act_exp_neg_self hA,
    pdist_zero_left (act_transpose _ _), pdist_zero_left (act_transpose _ _)]
  have := norm_sub_le_pdist (act_transpose (exp (-A)) B) (act_transpose (exp (-A)) C)
  calc ‖act (exp (-A)) C‖ = ‖act (exp (-A)) B + (act (exp (-A)) C - act (exp (-A)) B)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖act (exp (-A)) B‖ + ‖act (exp (-A)) C - act (exp (-A)) B‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end Bost.Lafforgue.Geometry
