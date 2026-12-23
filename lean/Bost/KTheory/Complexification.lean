module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace Bost.KTheory

@[ext]
structure Cplx (E : Type*) where
  re : E
  im : E

namespace Cplx

variable {E F : Type*}

section Add

variable [AddCommGroup E]

instance : Zero (Cplx E) := ⟨⟨0, 0⟩⟩
instance : Add (Cplx E) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (Cplx E) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (Cplx E) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : SMul ℕ (Cplx E) := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩
instance : SMul ℤ (Cplx E) := ⟨fun n x => ⟨n • x.re, n • x.im⟩⟩

@[simp] theorem zero_re : (0 : Cplx E).re = 0 := rfl
@[simp] theorem zero_im : (0 : Cplx E).im = 0 := rfl
@[simp] theorem add_re (x y : Cplx E) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : Cplx E) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : Cplx E) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : Cplx E) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : Cplx E) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : Cplx E) : (x - y).im = x.im - y.im := rfl

def toProd (x : Cplx E) : E × E := (x.re, x.im)

omit [AddCommGroup E] in
theorem toProd_injective : Function.Injective (toProd (E := E)) := fun x y h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Cplx.ext h1 h2

instance : AddCommGroup (Cplx E) :=
  toProd_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

end Add

section Module

variable [AddCommGroup E] [Module ℝ E]

instance : SMul ℂ (Cplx E) :=
  ⟨fun z x => ⟨z.re • x.re - z.im • x.im, z.re • x.im + z.im • x.re⟩⟩

@[simp] theorem smul_re (z : ℂ) (x : Cplx E) : (z • x).re = z.re • x.re - z.im • x.im := rfl
@[simp] theorem smul_im (z : ℂ) (x : Cplx E) : (z • x).im = z.re • x.im + z.im • x.re := rfl

instance : Module ℂ (Cplx E) where
  one_smul x := by ext <;> simp
  mul_smul z w x := by
    ext <;> simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im] <;> module
  smul_zero z := by ext <;> simp
  smul_add z x y := by ext <;> simp only [smul_re, smul_im, add_re, add_im] <;> module
  add_smul z w x := by
    ext <;> simp only [smul_re, smul_im, add_re, add_im, Complex.add_re, Complex.add_im] <;> module
  zero_smul x := by ext <;> simp

@[simp] theorem real_smul_re (r : ℝ) (x : Cplx E) : (r • x).re = r • x.re := by
  change ((r : ℂ) • x).re = _
  simp only [smul_re, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]

@[simp] theorem real_smul_im (r : ℝ) (x : Cplx E) : (r • x).im = r • x.im := by
  change ((r : ℂ) • x).im = _
  simp only [smul_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]

def toProdₗ : Cplx E ≃ₗ[ℝ] E × E where
  toFun := toProd
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change ((r • x).re, (r • x).im) = (r • x.re, r • x.im)
    simp

end Module

section Ring

variable [NonUnitalRing E]

instance : Mul (Cplx E) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] theorem mul_re (x y : Cplx E) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : Cplx E) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : NonUnitalRing (Cplx E) :=
  { (inferInstance : AddCommGroup (Cplx E)) with
    left_distrib := fun x y z => by
      ext <;> simp only [mul_re, mul_im, add_re, add_im, mul_add] <;> abel
    right_distrib := fun x y z => by
      ext <;> simp only [mul_re, mul_im, add_re, add_im, add_mul] <;> abel
    zero_mul := fun x => by ext <;> simp
    mul_zero := fun x => by ext <;> simp
    mul_assoc := fun x y z => by
      ext <;> simp only [mul_re, mul_im] <;> noncomm_ring }

variable [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]

instance : IsScalarTower ℂ (Cplx E) (Cplx E) where
  smul_assoc z x y := by
    ext <;> simp only [smul_eq_mul, mul_re, mul_im, smul_re, smul_im, sub_mul, add_mul,
      smul_mul_assoc, smul_sub, smul_add] <;> abel

instance : SMulCommClass ℂ (Cplx E) (Cplx E) where
  smul_comm z x y := by
    ext <;> simp only [smul_eq_mul, mul_re, mul_im, smul_re, smul_im, mul_sub, mul_add,
      mul_smul_comm, smul_sub, smul_add] <;> abel

end Ring

section UnitalRing

variable [Ring E]

instance : One (Cplx E) := ⟨⟨1, 0⟩⟩

@[simp] theorem one_re : (1 : Cplx E).re = 1 := rfl
@[simp] theorem one_im : (1 : Cplx E).im = 0 := rfl

instance : Ring (Cplx E) :=
  { (inferInstance : NonUnitalRing (Cplx E)) with
    one_mul := fun x => by ext <;> simp
    mul_one := fun x => by ext <;> simp
    natCast := fun n => ⟨n, 0⟩
    natCast_zero := Cplx.ext Nat.cast_zero rfl
    natCast_succ := fun n => Cplx.ext (Nat.cast_succ (R := E) n) (add_zero (0 : E)).symm
    intCast := fun n => ⟨n, 0⟩
    intCast_ofNat := fun n => Cplx.ext (Int.cast_natCast (R := E) n) rfl
    intCast_negSucc := fun n => Cplx.ext (Int.cast_negSucc (R := E) n) neg_zero.symm }

variable [Algebra ℝ E]

instance : Algebra ℂ (Cplx E) := Algebra.ofModule smul_mul_assoc mul_smul_comm

end UnitalRing

section Norm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def l1 (x : Cplx E) : ℝ := ‖x.re‖ + ‖x.im‖

def rot (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

omit [NormedSpace ℝ E] in
theorem l1_nonneg (x : Cplx E) : 0 ≤ l1 x := add_nonneg (norm_nonneg _) (norm_nonneg _)

omit [NormedSpace ℝ E] in
theorem l1_add (x y : Cplx E) : l1 (x + y) ≤ l1 x + l1 y := by
  unfold l1
  simp only [add_re, add_im]
  linarith [norm_add_le x.re y.re, norm_add_le x.im y.im]

theorem l1_real_smul (r : ℝ) (x : Cplx E) : l1 ((r : ℂ) • x) = |r| * l1 x := by
  unfold l1
  simp [norm_smul, mul_add]

theorem norm_sub_smul_le (a b : E) (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    ‖s • a - t • b‖ ≤ ‖a‖ + ‖b‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg s, abs_nonneg t]

theorem norm_add_smul_le (a b : E) (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    ‖s • a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg s, abs_nonneg t]

theorem rot_re (θ : ℝ) : (rot θ).re = Real.cos θ := by
  simp [rot, Complex.exp_ofReal_mul_I_re]

theorem rot_im (θ : ℝ) : (rot θ).im = Real.sin θ := by
  simp [rot, Complex.exp_ofReal_mul_I_im]

theorem l1_rot_le (θ : ℝ) (x : Cplx E) : l1 (rot θ • x) ≤ 2 * l1 x := by
  unfold l1
  rw [smul_re, smul_im, rot_re, rot_im]
  have h1 := norm_sub_smul_le x.re x.im (Real.cos θ) (Real.sin θ) (Real.abs_cos_le_one θ)
    (Real.abs_sin_le_one θ)
  have h2 := norm_add_smul_le x.im x.re (Real.cos θ) (Real.sin θ) (Real.abs_cos_le_one θ)
    (Real.abs_sin_le_one θ)
  linarith

theorem bddAbove_l1 (x : Cplx E) : BddAbove (Set.range fun θ : ℝ => l1 (rot θ • x)) :=
  ⟨2 * l1 x, by rintro _ ⟨θ, rfl⟩; exact l1_rot_le θ x⟩

instance : Norm (Cplx E) := ⟨fun x => ⨆ θ : ℝ, l1 (rot θ • x)⟩

theorem norm_def (x : Cplx E) : ‖x‖ = ⨆ θ : ℝ, l1 (rot θ • x) := rfl

theorem l1_rot_le_norm (θ : ℝ) (x : Cplx E) : l1 (rot θ • x) ≤ ‖x‖ :=
  le_ciSup (bddAbove_l1 x) θ

theorem l1_le_norm (x : Cplx E) : l1 x ≤ ‖x‖ := by
  have h := l1_rot_le_norm 0 x
  simpa [rot] using h

theorem norm_le_l1 (x : Cplx E) : ‖x‖ ≤ 2 * l1 x :=
  ciSup_le fun θ => l1_rot_le θ x

theorem norm_re_le (x : Cplx E) : ‖x.re‖ ≤ ‖x‖ :=
  le_trans (by unfold l1; linarith [norm_nonneg x.im]) (l1_le_norm x)

theorem norm_im_le (x : Cplx E) : ‖x.im‖ ≤ ‖x‖ :=
  le_trans (by unfold l1; linarith [norm_nonneg x.re]) (l1_le_norm x)

theorem rot_add (θ φ : ℝ) : rot (θ + φ) = rot θ * rot φ := by
  rw [rot, rot, rot, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_rot_smul (φ : ℝ) (x : Cplx E) : ‖rot φ • x‖ = ‖x‖ := by
  rw [norm_def, norm_def]
  have h : ∀ θ, l1 (rot θ • rot φ • x) = l1 (rot (θ + φ) • x) := fun θ => by
    rw [smul_smul, rot_add]
  simp_rw [h]
  exact (Equiv.addRight φ).iSup_comp (g := fun θ => l1 (rot θ • x))

theorem norm_real_smul (r : ℝ) (x : Cplx E) : ‖(r : ℂ) • x‖ = |r| * ‖x‖ := by
  rw [norm_def, norm_def]
  have h : ∀ θ, l1 (rot θ • (r : ℂ) • x) = |r| * l1 (rot θ • x) := fun θ => by
    rw [smul_comm, l1_real_smul]
  simp_rw [h]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg r) _).symm

theorem norm_smul' (z : ℂ) (x : Cplx E) : ‖z • x‖ = ‖z‖ * ‖x‖ := by
  have hz : z = (‖z‖ : ℂ) * rot (Complex.arg z) := by
    rw [rot]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_lhs => rw [hz, mul_smul, norm_real_smul, norm_rot_smul]
  rw [abs_of_nonneg (norm_nonneg z)]

theorem norm_add_le' (x y : Cplx E) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  ciSup_le fun θ => by
    rw [smul_add]
    exact (l1_add _ _).trans (add_le_add (l1_rot_le_norm θ x) (l1_rot_le_norm θ y))

theorem norm_nonneg' (x : Cplx E) : 0 ≤ ‖x‖ := (l1_nonneg x).trans (l1_le_norm x)

theorem eq_zero_of_norm (x : Cplx E) (h : ‖x‖ = 0) : x = 0 := by
  have h1 := l1_le_norm x
  have hre : ‖x.re‖ = 0 := le_antisymm (by unfold l1 at h1; linarith [norm_nonneg x.im])
    (norm_nonneg _)
  have him : ‖x.im‖ = 0 := le_antisymm (by unfold l1 at h1; linarith [norm_nonneg x.re])
    (norm_nonneg _)
  exact Cplx.ext (norm_eq_zero.mp hre) (norm_eq_zero.mp him)

theorem normedSpaceCore : NormedSpace.Core ℂ (Cplx E) where
  norm_nonneg := norm_nonneg'
  norm_smul := norm_smul'
  norm_triangle := norm_add_le'
  norm_eq_zero_iff x := ⟨eq_zero_of_norm x, fun h => by
    subst h
    apply le_antisymm _ (norm_nonneg' _)
    refine (norm_le_l1 _).trans ?_
    simp [l1]⟩

instance : NormedAddCommGroup (Cplx E) := NormedAddCommGroup.ofCore normedSpaceCore

instance : NormedSpace ℂ (Cplx E) := NormedSpace.ofCore normedSpaceCore

theorem norm_toProd_le (x : Cplx E) : ‖toProd x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  exact max_le (norm_re_le x) (norm_im_le x)

theorem norm_le_toProd (x : Cplx E) : ‖x‖ ≤ 4 * ‖toProd x‖ := by
  refine (norm_le_l1 x).trans ?_
  have h1 : ‖x.re‖ ≤ ‖toProd x‖ := norm_fst_le (toProd x)
  have h2 : ‖x.im‖ ≤ ‖toProd x‖ := norm_snd_le (toProd x)
  unfold l1
  linarith

def toProdL : Cplx E ≃L[ℝ] E × E :=
  toProdₗ.toContinuousLinearEquivOfBounds 1 4
    (fun x => by rw [one_mul]; exact norm_toProd_le x)
    (fun p => by
      have h := norm_le_toProd (toProdₗ.symm p)
      rwa [show toProd (toProdₗ.symm p) = p from rfl] at h)

@[simp] theorem toProdL_apply (x : Cplx E) : toProdL x = (x.re, x.im) := rfl

theorem continuous_re : Continuous (re : Cplx E → E) :=
  continuous_fst.comp toProdL.continuous

theorem continuous_im : Continuous (im : Cplx E → E) :=
  continuous_snd.comp toProdL.continuous

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → E} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : Cplx E) :=
  toProdL.symm.continuous.comp (hf.prodMk hg)

instance [CompleteSpace E] : CompleteSpace (Cplx E) :=
  (toProdL.isUniformEmbedding.isUniformInducing.completeSpace_congr toProdL.surjective).mpr
    inferInstance

end Norm

section NormedRing

variable [NonUnitalNormedRing E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem l1_mul_le (x y : Cplx E) : l1 (x * y) ≤ l1 x * l1 y := by
  unfold l1
  rw [mul_re, mul_im]
  have h1 := norm_sub_le (x.re * y.re) (x.im * y.im)
  have h2 := norm_add_le (x.re * y.im) (x.im * y.re)
  have h3 := norm_mul_le x.re y.re
  have h4 := norm_mul_le x.im y.im
  have h5 := norm_mul_le x.re y.im
  have h6 := norm_mul_le x.im y.re
  nlinarith

variable [IsScalarTower ℝ E E]

theorem norm_mul_le' (x y : Cplx E) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ :=
  ciSup_le fun θ => by
    rw [← smul_mul_assoc]
    exact (l1_mul_le _ _).trans (mul_le_mul (l1_rot_le_norm θ x) (l1_le_norm y) (l1_nonneg _)
      (norm_nonneg' x))

instance : NonUnitalNormedRing (Cplx E) :=
  { (inferInstance : NormedAddCommGroup (Cplx E)), (inferInstance : NonUnitalRing (Cplx E)) with
    norm_mul_le := norm_mul_le' }

end NormedRing

section NormedUnitalRing

variable [NormedRing E] [NormedAlgebra ℝ E]

instance : NormedRing (Cplx E) :=
  { (inferInstance : NormedAddCommGroup (Cplx E)), (inferInstance : Ring (Cplx E)) with
    norm_mul_le := norm_mul_le' }

instance : NormedAlgebra ℂ (Cplx E) :=
  { (inferInstance : Algebra ℂ (Cplx E)) with
    norm_smul_le := fun z x => (norm_smul' z x).le }

end NormedUnitalRing

section Maps

variable [NonUnitalNormedRing E] [NormedSpace ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
  [NonUnitalNormedRing F] [NormedSpace ℝ F] [IsScalarTower ℝ F F] [SMulCommClass ℝ F F]

def incl : E →ₙₐ[ℝ] Cplx E where
  toFun a := ⟨a, 0⟩
  map_smul' r a := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp

omit [SMulCommClass ℝ E E] in
@[simp] theorem incl_re (a : E) : (incl a).re = a := rfl

omit [SMulCommClass ℝ E E] in
@[simp] theorem incl_im (a : E) : (incl a).im = 0 := rfl

omit [SMulCommClass ℝ E E] in
theorem continuous_incl : Continuous (incl (E := E)) :=
  continuous_mk continuous_id continuous_const

def map (f : E →ₙₐ[ℝ] F) : Cplx E →ₙₐ[ℂ] Cplx F where
  toFun x := ⟨f x.re, f x.im⟩
  map_smul' z x := by ext <;> simp [map_sub, map_add, map_smul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

omit [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [IsScalarTower ℝ F F] [SMulCommClass ℝ F F] in
@[simp] theorem map_re (f : E →ₙₐ[ℝ] F) (x : Cplx E) : (map f x).re = f x.re := rfl

omit [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [IsScalarTower ℝ F F] [SMulCommClass ℝ F F] in
@[simp] theorem map_im (f : E →ₙₐ[ℝ] F) (x : Cplx E) : (map f x).im = f x.im := rfl

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
theorem continuous_map (f : E →ₙₐ[ℝ] F) (hf : Continuous f) : Continuous (map f) :=
  continuous_mk (hf.comp continuous_re) (hf.comp continuous_im)

omit [SMulCommClass ℝ E E] [SMulCommClass ℝ F F] in
theorem map_incl (f : E →ₙₐ[ℝ] F) (a : E) : map f (incl a) = incl (f a) := by
  ext <;> simp

omit [SMulCommClass ℝ E E] in
theorem incl_injective : Function.Injective (incl (E := E)) := fun _ _ h =>
  congrArg Cplx.re h

omit [SMulCommClass ℝ E E] in
theorem incl_add_I_smul (x : Cplx E) : incl x.re + Complex.I • incl x.im = x := by
  ext <;> simp

omit [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] in
theorem map_id : map (NonUnitalAlgHom.id ℝ E) = NonUnitalAlgHom.id ℂ (Cplx E) := by
  ext x <;> rfl

omit [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [IsScalarTower ℝ F F] [SMulCommClass ℝ F F] in
theorem map_comp {G : Type*} [NonUnitalNormedRing G] [NormedSpace ℝ G] [IsScalarTower ℝ G G]
    [SMulCommClass ℝ G G] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [IsScalarTower ℝ F F]
    [SMulCommClass ℝ F F] (g : F →ₙₐ[ℝ] G) (f : E →ₙₐ[ℝ] F) :
    map (g.comp f) = (map g).comp (map f) := by
  ext x <;> rfl

def reL : Cplx E →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E).comp (toProdL (E := E)).toContinuousLinearMap

def imL : Cplx E →L[ℝ] E := (ContinuousLinearMap.snd ℝ E E).comp (toProdL (E := E)).toContinuousLinearMap

omit [SMulCommClass ℝ E E] in
@[simp] theorem reL_apply (x : Cplx E) : reL x = x.re := rfl
omit [SMulCommClass ℝ E E] in
@[simp] theorem imL_apply (x : Cplx E) : imL x = x.im := rfl

end Maps

end Cplx

end Bost.KTheory
