module

public import Bost.KK.Complexify.Data
public import Bost.KTheory.Complexification
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.CStarAlgebra.Module.Defs

@[expose] public section

noncomputable section

namespace Bost.KK.Complexify

open Complex Bost.Analytic Bost.KTheory

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] (D : CplxData B B') (M : HilbertModule ℝ B)

structure IsHForm (q : M.V → M.V → B) : Prop where
  add_right (x y z : M.V) : q x (y + z) = q x y + q x z
  smul_right (r : ℝ) (x y : M.V) : q x (r • y) = r • q x y
  right (x y : M.V) (b : B) : q x (M.right b y) = q x y * b
  star_eq (x y : M.V) : star (q x y) = q y x

namespace IsHForm

variable {M} {q : M.V → M.V → B} (hq : IsHForm M q)
include hq

def addHom (x : M.V) : M.V →+ B := AddMonoidHom.mk' (q x) (hq.add_right x)

theorem sub_right (x y z : M.V) : q x (y - z) = q x y - q x z :=
  map_sub (hq.addHom x) y z

theorem neg_right (x y : M.V) : q x (-y) = -q x y :=
  map_neg (hq.addHom x) y

theorem zero_right (x : M.V) : q x 0 = 0 :=
  map_zero (hq.addHom x)

theorem zero_left (x : M.V) : q 0 x = 0 := by
  rw [← hq.star_eq, hq.zero_right, star_zero]

end IsHForm

theorem isHForm_inner : IsHForm M M.inner where
  add_right := M.inner_add
  smul_right r x y := by simpa using M.inner_smul r x y
  right := M.inner_right
  star_eq := M.inner_star

variable {M}

def rightC (z : B') (u : Cplx M.V) : Cplx M.V :=
  ⟨M.right (D.re z) u.re - M.right (D.im z) u.im, M.right (D.im z) u.re + M.right (D.re z) u.im⟩

def formC (q : M.V → M.V → B) (u w : Cplx M.V) : B' :=
  D.j (q u.re w.re + q u.im w.im) + I • D.j (q u.re w.im - q u.im w.re)

variable {D}

theorem formC_add_right {q : M.V → M.V → B} (hq : IsHForm M q) (u w w' : Cplx M.V) :
    formC D q u (w + w') = formC D q u w + formC D q u w' := by
  simp only [formC, Cplx.add_re, Cplx.add_im, hq.add_right, map_add, map_sub, smul_add, smul_sub]
  abel

theorem formC_smul_right {q : M.V → M.V → B} (hq : IsHForm M q) (c : ℂ) (u w : Cplx M.V) :
    formC D q u (c • w) = c • formC D q u w := by
  rw [formC, formC, D.smul_mk]
  simp only [Cplx.smul_re, Cplx.smul_im, hq.add_right, hq.sub_right, hq.smul_right]
  congr 3 <;> module

theorem formC_right {q : M.V → M.V → B} (hq : IsHForm M q) (u w : Cplx M.V) (z : B') :
    formC D q u (rightC D z w) = formC D q u w * z := by
  conv_rhs => rw [← D.mk_re_im z]
  rw [formC, formC, D.mk_mul_mk]
  simp only [rightC, hq.add_right, hq.sub_right, hq.right, add_mul, sub_mul]
  congr 3 <;> abel

theorem formC_star {q : M.V → M.V → B} (hq : IsHForm M q) (u w : Cplx M.V) :
    star (formC D q u w) = formC D q w u := by
  rw [formC, D.star_mk, formC]
  simp only [star_add, star_sub, hq.star_eq, neg_sub]

theorem formC_right_left {q : M.V → M.V → B} (hq : IsHForm M q) (u w : Cplx M.V) (z : B') :
    formC D q (rightC D z u) w = star z * formC D q u w := by
  rw [← formC_star hq, formC_right hq, star_mul, formC_star hq]

theorem formC_add_conj (q : M.V → M.V → B) (u : Cplx M.V) :
    formC D q u u + D.conj (formC D q u u) = (2 : ℂ) • D.j (q u.re u.re + q u.im u.im) := by
  rw [D.add_conj, formC, D.re_mk]

section Order

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

theorem formC_nonneg {q : M.V → M.V → B} (hq : IsHForm M q)
    (hpos : ∀ x, ∃ c : B, q x x = star c * c) (u : Cplx M.V) : 0 ≤ formC D q u u := by
  apply D.nonneg_of_conj
  · exact formC_star hq u u
  · intro n
    rw [← formC_right_left hq, ← formC_right hq, formC_add_conj, two_smul, map_add]
    obtain ⟨c₁, h₁⟩ := hpos (rightC D n u).re
    obtain ⟨c₂, h₂⟩ := hpos (rightC D n u).im
    have := add_nonneg (D.j_nonneg_of_eq h₁) (D.j_nonneg_of_eq h₂)
    exact add_nonneg this this

end Order

def Cx (_D : CplxData B B') (M : HilbertModule ℝ B) : Type _ := Cplx M.V

instance : AddCommGroup (Cx D M) := inferInstanceAs (AddCommGroup (Cplx M.V))

instance : Module ℂ (Cx D M) := inferInstanceAs (Module ℂ (Cplx M.V))

namespace Cx

def mk (x y : M.V) : Cx D M := (⟨x, y⟩ : Cplx M.V)

def re (u : Cx D M) : M.V := Cplx.re u

def im (u : Cx D M) : M.V := Cplx.im u

@[simp] theorem re_mk (x y : M.V) : re (mk (D := D) x y) = x := rfl

@[simp] theorem im_mk (x y : M.V) : im (mk (D := D) x y) = y := rfl

@[simp] theorem mk_re_im (u : Cx D M) : mk u.re u.im = u := rfl

@[ext] theorem ext {u w : Cx D M} (h₁ : u.re = w.re) (h₂ : u.im = w.im) : u = w :=
  Cplx.ext h₁ h₂

@[simp] theorem add_re (u w : Cx D M) : (u + w).re = u.re + w.re := rfl
@[simp] theorem add_im (u w : Cx D M) : (u + w).im = u.im + w.im := rfl
@[simp] theorem neg_re (u : Cx D M) : (-u).re = -u.re := rfl
@[simp] theorem neg_im (u : Cx D M) : (-u).im = -u.im := rfl
@[simp] theorem sub_re (u w : Cx D M) : (u - w).re = u.re - w.re := rfl
@[simp] theorem sub_im (u w : Cx D M) : (u - w).im = u.im - w.im := rfl
@[simp] theorem zero_re : (0 : Cx D M).re = 0 := rfl
@[simp] theorem zero_im : (0 : Cx D M).im = 0 := rfl
@[simp] theorem smul_re (c : ℂ) (u : Cx D M) : (c • u).re = c.re • u.re - c.im • u.im := rfl
@[simp] theorem smul_im (c : ℂ) (u : Cx D M) : (c • u).im = c.re • u.im + c.im • u.re := rfl

theorem mk_add (x y x' y' : M.V) : mk (D := D) (x + x') (y + y') = mk x y + mk x' y' := rfl

theorem mk_zero_right_add_I (x y : M.V) : mk (D := D) x y = mk x 0 + I • mk y 0 := by
  ext <;> simp

def right (z : B') (u : Cx D M) : Cx D M := rightC D z u

def pair (u w : Cx D M) : B' := formC D M.inner u w

@[simp] theorem right_re (z : B') (u : Cx D M) :
    (right z u).re = M.right (D.re z) u.re - M.right (D.im z) u.im := rfl

@[simp] theorem right_im (z : B') (u : Cx D M) :
    (right z u).im = M.right (D.im z) u.re + M.right (D.re z) u.im := rfl

theorem pair_def (u w : Cx D M) : pair u w =
    D.j (M.inner u.re w.re + M.inner u.im w.im) + I • D.j (M.inner u.re w.im - M.inner u.im w.re) :=
  rfl

theorem pair_add (u w w' : Cx D M) : pair u (w + w') = pair u w + pair u w' :=
  formC_add_right (isHForm_inner M) u w w'

theorem pair_smul (c : ℂ) (u w : Cx D M) : pair u (c • w) = c • pair u w :=
  formC_smul_right (isHForm_inner M) c u w

theorem pair_right (u w : Cx D M) (z : B') : pair u (right z w) = pair u w * z :=
  formC_right (isHForm_inner M) u w z

theorem pair_star (u w : Cx D M) : star (pair u w) = pair w u :=
  formC_star (isHForm_inner M) u w

theorem pair_right_left (u w : Cx D M) (z : B') : pair (right z u) w = star z * pair u w :=
  formC_right_left (isHForm_inner M) u w z

theorem pair_add_conj (u : Cx D M) :
    pair u u + D.conj (pair u u) = (2 : ℂ) • D.j (M.inner u.re u.re + M.inner u.im u.im) :=
  formC_add_conj M.inner u

theorem re_pair (u : Cx D M) : D.re (pair u u) = M.inner u.re u.re + M.inner u.im u.im := by
  rw [pair_def, D.re_mk]

theorem right_add (z : B') (u w : Cx D M) : right z (u + w) = right z u + right z w := by
  ext <;> simp only [right_re, right_im, add_re, add_im, map_add] <;> abel

theorem right_smul (z : B') (c : ℂ) (u : Cx D M) : right z (c • u) = c • right z u := by
  ext <;> simp only [right_re, right_im, smul_re, smul_im, map_sub, map_add, map_smul] <;> module

theorem right_add_left (z z' : B') (u : Cx D M) : right (z + z') u = right z u + right z' u := by
  ext <;> simp only [right_re, right_im, add_re, add_im, map_add,
    add_apply] <;> abel

theorem right_smul_left (c : ℂ) (z : B') (u : Cx D M) : right (c • z) u = c • right z u := by
  ext <;> simp only [right_re, right_im, smul_re, smul_im, D.re_smul, D.im_smul, map_sub, map_add,
    map_smul, sub_apply, add_apply,
    smul_apply] <;> module

theorem right_mul (z z' : B') (u : Cx D M) : right (z * z') u = right z' (right z u) := by
  ext <;> simp only [right_re, right_im, D.re_mul, D.im_mul, map_sub, map_add,
    sub_apply, add_apply, M.right_mul] <;> abel

section Norm

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

theorem pair_nonneg (u : Cx D M) : 0 ≤ pair u u :=
  formC_nonneg (isHForm_inner M) M.inner_positive u

instance instSMulOp : SMul B'ᵐᵒᵖ (Cx D M) := ⟨fun b u => right b.unop u⟩

instance instInner : Inner B'ᵐᵒᵖ (Cx D M) := ⟨fun u w => MulOpposite.op (pair u w)⟩

instance instNorm : Norm (Cx D M) := CStarModule.norm B'ᵐᵒᵖ

theorem j_inner_le (u : Cx D M) : D.j (M.inner u.re u.re) ≤ D.j (M.inner u.re u.re + M.inner u.im u.im) := by
  rw [map_add]
  obtain ⟨c, hc⟩ := M.inner_positive u.im
  exact le_add_of_nonneg_right (D.j_nonneg_of_eq hc)

theorem j_inner_le' (u : Cx D M) : D.j (M.inner u.im u.im) ≤ D.j (M.inner u.re u.re + M.inner u.im u.im) := by
  rw [map_add]
  obtain ⟨c, hc⟩ := M.inner_positive u.re
  exact le_add_of_nonneg_left (D.j_nonneg_of_eq hc)

theorem norm_j_sum_le (u : Cx D M) :
    ‖D.j (M.inner u.re u.re + M.inner u.im u.im)‖ ≤ ‖pair u u‖ := by
  have h := congrArg norm (pair_add_conj u)
  rw [norm_smul] at h
  have h2 : ‖pair u u + D.conj (pair u u)‖ ≤ 2 * ‖pair u u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [D.norm_conj_eq]
    linarith
  rw [h] at h2
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

theorem norm_inner_re_le (u : Cx D M) : ‖M.inner u.re u.re‖ ≤ ‖pair u u‖ := by
  rw [← D.norm_j]
  obtain ⟨c, hc⟩ := M.inner_positive u.re
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (j_inner_le u) (D.j_nonneg_of_eq hc)).trans
    (norm_j_sum_le u)

theorem norm_inner_im_le (u : Cx D M) : ‖M.inner u.im u.im‖ ≤ ‖pair u u‖ := by
  rw [← D.norm_j]
  obtain ⟨c, hc⟩ := M.inner_positive u.im
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (j_inner_le' u) (D.j_nonneg_of_eq hc)).trans
    (norm_j_sum_le u)

theorem pair_eq_zero (u : Cx D M) (h : pair u u = 0) : u = 0 := by
  have h₁ := norm_inner_re_le u
  have h₂ := norm_inner_im_le u
  rw [h, norm_zero] at h₁ h₂
  have e₁ : ‖u.re‖ ^ 2 = 0 := by
    rw [← M.inner_norm]
    exact le_antisymm h₁ (norm_nonneg _)
  have e₂ : ‖u.im‖ ^ 2 = 0 := by
    rw [← M.inner_norm]
    exact le_antisymm h₂ (norm_nonneg _)
  ext
  · exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e₁)
  · exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp e₂)

instance instCStarModule : CStarModule B'ᵐᵒᵖ (Cx D M) where
  toInner := instInner
  inner_add_right := fun {u w w'} => congrArg MulOpposite.op (pair_add u w w')
  inner_self_nonneg := fun {u} => pair_nonneg u
  inner_self := fun {u} => by
    constructor
    · intro h
      exact pair_eq_zero u (MulOpposite.op_injective h)
    · rintro rfl
      apply congrArg MulOpposite.op
      simp [pair_def, M.inner_zero_left]
  inner_op_smul_right := fun {b u w} => congrArg MulOpposite.op (pair_right u w b.unop)
  inner_smul_right_complex := fun {c u w} => congrArg MulOpposite.op (pair_smul c u w)
  star_inner u w := congrArg MulOpposite.op (pair_star u w)
  norm_eq_sqrt_norm_inner_self _ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (Cx D M) :=
  NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore B'ᵐᵒᵖ)

instance instNormedSpace : NormedSpace ℂ (Cx D M) :=
  NormedSpace.ofCore (CStarModule.normedSpaceCore B'ᵐᵒᵖ)

theorem norm_sq (u : Cx D M) : ‖u‖ ^ 2 = ‖pair u u‖ :=
  CStarModule.norm_sq_eq (A := B'ᵐᵒᵖ) (x := u)

theorem norm_pair_le (u w : Cx D M) : ‖pair u w‖ ≤ ‖u‖ * ‖w‖ :=
  CStarModule.norm_inner_le (A := B'ᵐᵒᵖ) (Cx D M) (x := u) (y := w)

theorem norm_re_le (u : Cx D M) : ‖u.re‖ ≤ ‖u‖ := by
  have h : ‖u.re‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq, ← M.inner_norm]
    exact norm_inner_re_le u
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_im_le (u : Cx D M) : ‖u.im‖ ≤ ‖u‖ := by
  have h : ‖u.im‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq, ← M.inner_norm]
    exact norm_inner_im_le u
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_mk_zero (x : M.V) : ‖mk (D := D) x 0‖ = ‖x‖ := by
  have h : ‖mk (D := D) x 0‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq, pair_def, ← M.inner_norm]
    simp [M.inner_zero_left, M.inner_zero_right, D.norm_j]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_le_add (u : Cx D M) : ‖u‖ ≤ ‖u.re‖ + ‖u.im‖ := by
  rw [← mk_re_im u, mk_zero_right_add_I]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mk_zero, norm_mk_zero]
  simp

def toProdₗ : Cx D M ≃ₗ[ℝ] M.V × M.V where
  toFun u := (u.re, u.im)
  invFun p := mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r u := by
    change ((((r : ℂ) • u).re, ((r : ℂ) • u).im)) = (r • u.re, r • u.im)
    simp only [smul_re, smul_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero,
      add_zero]

def toProdL : Cx D M ≃L[ℝ] M.V × M.V :=
  toProdₗ.toContinuousLinearEquivOfBounds 1 2
    (fun u => by
      rw [one_mul]
      exact max_le (norm_re_le u) (norm_im_le u))
    (fun p => by
      change ‖mk (D := D) p.1 p.2‖ ≤ 2 * ‖p‖
      refine (norm_le_add _).trans ?_
      simp only [re_mk, im_mk]
      have h₁ := norm_fst_le p
      have h₂ := norm_snd_le p
      linarith)

instance instCompleteSpace : CompleteSpace (Cx D M) :=
  (completeSpace_congr (e := (toProdL (D := D) (M := M)).toEquiv)
    (toProdL (D := D) (M := M)).isUniformEmbedding).mpr inferInstance

theorem pair_nonneg' (u : Cx D M) : 0 ≤ pair u u := pair_nonneg u

theorem pair_eq_star_mul_self (u : Cx D M) : ∃ c : B', pair u u = star c * c :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (pair_nonneg u)

theorem norm_right_le (z : B') (u : Cx D M) : ‖right z u‖ ≤ ‖z‖ * ‖u‖ := by
  have h : ‖right z u‖ ^ 2 ≤ (‖z‖ * ‖u‖) ^ 2 := by
    rw [norm_sq, pair_right, pair_right_left, mul_pow, norm_sq]
    calc ‖star z * pair u u * z‖ ≤ ‖star z‖ * ‖pair u u‖ * ‖z‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖z‖ ^ 2 * ‖pair u u‖ := by rw [norm_star]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

end Norm

end Cx

variable (D M)

def rightLin : B' →ₗ[ℂ] Cx D M →ₗ[ℂ] Cx D M :=
  LinearMap.mk₂ ℂ Cx.right Cx.right_add_left (fun c z u => Cx.right_smul_left c z u)
    Cx.right_add (fun c z u => Cx.right_smul z c u)

def rightCLM : B' →L[ℂ] Cx D M →L[ℂ] Cx D M :=
  (rightLin D M).mkContinuous₂ 1 (fun z u => by
    rw [one_mul]
    exact Cx.norm_right_le z u)

@[simp] theorem rightCLM_apply (z : B') (u : Cx D M) : rightCLM D M z u = Cx.right z u := rfl

def hilbert : HilbertModule ℂ B' where
  V := Cx D M
  right := rightCLM D M
  right_mul z z' u := Cx.right_mul z z' u
  right_bound z u := Cx.norm_right_le z u
  inner := Cx.pair
  inner_add := Cx.pair_add
  inner_smul := Cx.pair_smul
  inner_right := Cx.pair_right
  inner_star := Cx.pair_star
  inner_positive := Cx.pair_eq_star_mul_self
  inner_norm u := (Cx.norm_sq u).symm
  inner_bound := Cx.norm_pair_le

variable {D M}

def hre (u : (hilbert D M).V) : M.V := Cx.re (D := D) u

def him (u : (hilbert D M).V) : M.V := Cx.im (D := D) u

def hmk (x y : M.V) : (hilbert D M).V := Cx.mk (D := D) x y

@[simp] theorem hre_hmk (x y : M.V) : hre (hmk (D := D) x y) = x := rfl
@[simp] theorem him_hmk (x y : M.V) : him (hmk (D := D) x y) = y := rfl
@[simp] theorem hmk_hre_him (u : (hilbert D M).V) : hmk (hre u) (him u) = u := rfl

theorem hext {u w : (hilbert D M).V} (h₁ : hre u = hre w) (h₂ : him u = him w) : u = w :=
  Cx.ext (D := D) h₁ h₂

@[simp] theorem hre_add (u w : (hilbert D M).V) : hre (u + w) = hre u + hre w := rfl
@[simp] theorem him_add (u w : (hilbert D M).V) : him (u + w) = him u + him w := rfl
@[simp] theorem hre_neg (u : (hilbert D M).V) : hre (-u) = -hre u := rfl
@[simp] theorem him_neg (u : (hilbert D M).V) : him (-u) = -him u := rfl
@[simp] theorem hre_sub (u w : (hilbert D M).V) : hre (u - w) = hre u - hre w := rfl
@[simp] theorem him_sub (u w : (hilbert D M).V) : him (u - w) = him u - him w := rfl
@[simp] theorem hre_zero : hre (0 : (hilbert D M).V) = 0 := rfl
@[simp] theorem him_zero : him (0 : (hilbert D M).V) = 0 := rfl
@[simp] theorem hre_smul (c : ℂ) (u : (hilbert D M).V) :
    hre (c • u) = c.re • hre u - c.im • him u := rfl
@[simp] theorem him_smul (c : ℂ) (u : (hilbert D M).V) :
    him (c • u) = c.re • him u + c.im • hre u := rfl

@[simp] theorem hre_real_smul (r : ℝ) (u : (hilbert D M).V) : hre (r • u) = r • hre u := by
  change hre ((r : ℂ) • u) = _
  rw [hre_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]

@[simp] theorem him_real_smul (r : ℝ) (u : (hilbert D M).V) : him (r • u) = r • him u := by
  change him ((r : ℂ) • u) = _
  rw [him_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]

@[simp] theorem hre_right (z : B') (u : (hilbert D M).V) :
    hre ((hilbert D M).right z u) = M.right (D.re z) (hre u) - M.right (D.im z) (him u) := rfl
@[simp] theorem him_right (z : B') (u : (hilbert D M).V) :
    him ((hilbert D M).right z u) = M.right (D.im z) (hre u) + M.right (D.re z) (him u) := rfl

theorem hinner_def (u w : (hilbert D M).V) : (hilbert D M).inner u w =
    D.j (M.inner (hre u) (hre w) + M.inner (him u) (him w)) +
      I • D.j (M.inner (hre u) (him w) - M.inner (him u) (hre w)) := rfl

theorem norm_hre_le (u : (hilbert D M).V) : ‖hre u‖ ≤ ‖u‖ := Cx.norm_re_le (D := D) u
theorem norm_him_le (u : (hilbert D M).V) : ‖him u‖ ≤ ‖u‖ := Cx.norm_im_le (D := D) u
theorem norm_le_hre_add (u : (hilbert D M).V) : ‖u‖ ≤ ‖hre u‖ + ‖him u‖ := Cx.norm_le_add (D := D) u

theorem hmk_eq (x y : M.V) : hmk (D := D) x y = hmk x 0 + I • hmk y 0 :=
  hext (by simp) (by simp)

theorem norm_hmk_zero (x : M.V) : ‖hmk (D := D) x 0‖ = ‖x‖ := Cx.norm_mk_zero (D := D) x

def htoProdL : (hilbert D M).V ≃L[ℝ] M.V × M.V := Cx.toProdL (D := D)

@[simp] theorem htoProdL_apply (u : (hilbert D M).V) : htoProdL u = (hre u, him u) := rfl

@[simp] theorem htoProdL_symm_apply (p : M.V × M.V) : htoProdL.symm p = hmk (D := D) p.1 p.2 := rfl

end Bost.KK.Complexify
