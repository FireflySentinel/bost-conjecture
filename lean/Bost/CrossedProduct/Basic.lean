module

public import Definitions.CrossedProduct.Basic

public import Bost.Ell1

@[expose] public section

open scoped ENNReal NNReal

noncomputable section

namespace Bost

namespace IsometricAction

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

@[simp] theorem one_apply (α : IsometricAction 𝕜 G A) (a : A) : α 1 a = a := by
  change α.toMonoidHom 1 a = a
  rw [map_one]
  rfl

theorem mul_apply (α : IsometricAction 𝕜 G A) (g h : G) (a : A) :
    α (g * h) a = α g (α h a) := by
  change α.toMonoidHom (g * h) a = _
  rw [map_mul]
  rfl

@[simp] theorem norm_apply (α : IsometricAction 𝕜 G A) (g : G) (a : A) :
    ‖α g a‖ = ‖a‖ := α.norm_toMonoidHom g a

@[simp] theorem map_smul (α : IsometricAction 𝕜 G A) (g : G) (c : 𝕜) (a : A) :
    α g (c • a) = c • α g a := α.smul_toMonoidHom g c a

theorem isometry (α : IsometricAction 𝕜 G A) (g : G) : Isometry (α g) :=
  AddMonoidHomClass.isometry_of_norm (α g) (α.norm_apply g)

theorem continuous (α : IsometricAction 𝕜 G A) (g : G) : Continuous (α g) :=
  (α.isometry g).continuous

def trivial : IsometricAction 𝕜 G A where
  toMonoidHom := 1
  norm_toMonoidHom _ _ := rfl
  smul_toMonoidHom _ _ _ := rfl

@[simp] theorem trivial_apply (g : G) (a : A) : (trivial : IsometricAction 𝕜 G A) g a = a :=
  rfl

end IsometricAction

def CrossedProduct {𝕜 G A : Type*} [NormedField 𝕜] [Group G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] (_α : IsometricAction 𝕜 G A) : Type _ :=
  lp (fun _ : G => A) 1

namespace CrossedProduct

variable {𝕜 G A : Type*} [NormedField 𝕜] [Group G]

section NonUnital

variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}

instance : NormedAddCommGroup (CrossedProduct α) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : G => A) 1))

instance [CompleteSpace A] : CompleteSpace (CrossedProduct α) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : G => A) 1))

instance : NormedSpace 𝕜 (CrossedProduct α) :=
  inferInstanceAs (NormedSpace 𝕜 (lp (fun _ : G => A) 1))

def toFun (a : CrossedProduct α) : G → A := (a : lp (fun _ : G => A) 1).1

instance : CoeFun (CrossedProduct α) (fun _ => G → A) := ⟨toFun⟩

@[ext] theorem ext {a b : CrossedProduct α} (h : ∀ g, a g = b g) : a = b :=
  lp.ext (funext h)

theorem summable_norm (a : CrossedProduct α) : Summable fun g => ‖a g‖ := by
  have h := (lp.memℓp (E := fun _ : G => A) a).summable
    (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact h

theorem norm_eq_tsum (a : CrossedProduct α) : ‖a‖ = ∑' g, ‖a g‖ := by
  have h := lp.norm_eq_tsum_rpow (p := 1) (by norm_num) (show lp (fun _ : G => A) 1 from a)
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at h
  exact h

theorem norm_apply_le (a : CrossedProduct α) (g : G) : ‖a g‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum]
  exact a.summable_norm.le_tsum g fun _ _ => norm_nonneg _

def mk (f : G → A) (hf : Summable fun g => ‖f g‖) : CrossedProduct α :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

@[simp] theorem mk_apply (f : G → A) (hf) (g : G) : mk (α := α) f hf g = f g := rfl

@[simp] theorem zero_apply (g : G) : (0 : CrossedProduct α) g = 0 := rfl
@[simp] theorem add_apply (a b : CrossedProduct α) (g : G) : (a + b) g = a g + b g := rfl
@[simp] theorem neg_apply (a : CrossedProduct α) (g : G) : (-a) g = -a g := rfl
@[simp] theorem sub_apply (a b : CrossedProduct α) (g : G) : (a - b) g = a g - b g := rfl
@[simp] theorem smul_apply (c : 𝕜) (a : CrossedProduct α) (g : G) :
    (c • a) g = c • a g := rfl

def eval (g : G) : CrossedProduct α →L[𝕜] A :=
  LinearMap.mkContinuous
    { toFun := fun a => a g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun a => by
      change ‖a g‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact norm_apply_le a g)

@[simp] theorem eval_apply (g : G) (a : CrossedProduct α) : eval g a = a g := rfl

theorem continuous_eval (g : G) : Continuous fun a : CrossedProduct α => a g :=
  (eval g).continuous

def single (g : G) (a : A) : CrossedProduct α := by
  classical
  exact lp.single 1 g a

@[simp] theorem single_apply_self (g : G) (a : A) : single (α := α) g a g = a := by
  classical
  exact lp.single_apply_self (E := fun _ : G => A) 1 g a

theorem single_apply_of_ne {g h : G} (hh : h ≠ g) (a : A) :
    single (α := α) g a h = 0 := by
  classical
  exact lp.single_apply_ne (E := fun _ : G => A) 1 g a hh

theorem single_apply [DecidableEq G] (g h : G) (a : A) :
    single (α := α) g a h = if h = g then a else 0 := by
  split_ifs with hh
  · subst h
    exact single_apply_self g a
  · exact single_apply_of_ne hh a

@[simp] theorem single_zero (g : G) : single (α := α) g (0 : A) = 0 := by
  classical
  ext h
  simp [single_apply]

theorem single_add (g : G) (a b : A) :
    single (α := α) g (a + b) = single g a + single g b := by
  classical
  ext h
  by_cases hh : h = g <;> simp [single_apply, hh]

theorem single_smul (g : G) (c : 𝕜) (a : A) :
    single (α := α) g (c • a) = c • single g a := by
  classical
  ext h
  by_cases hh : h = g <;> simp [single_apply, hh]

@[simp] theorem norm_single (g : G) (a : A) : ‖single (α := α) g a‖ = ‖a‖ := by
  rw [norm_eq_tsum, tsum_eq_single g (fun h hh => by simp [single_apply_of_ne hh])]
  simp

def singleₗ (g : G) : A →ₗᵢ[𝕜] CrossedProduct α where
  toFun := single g
  map_add' := single_add g
  map_smul' := single_smul g
  norm_map' := norm_single g

@[simp] theorem singleₗ_apply (g : G) (a : A) : singleₗ g a = single (α := α) g a := rfl

theorem hasSum_single (a : CrossedProduct α) : HasSum (fun g => single (α := α) g (a g)) a := by
  classical
  exact lp.hasSum_single (E := fun _ : G => A) (p := 1) (by simp) a

private theorem summable_norm_majorant (a b : CrossedProduct α) (k : G) :
    Summable fun g => ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
  Ell1.summable_conv_left a.summable_norm b.summable_norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) k

theorem summable_majorants (a b : CrossedProduct α) :
    Summable fun k => ∑' g, ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
  Ell1.summable_conv (u := fun g => ‖a g‖) (v := fun g => ‖b g‖) a.summable_norm b.summable_norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem norm_term_le (a b : CrossedProduct α) (g k : G) :
    ‖a g * α g (b (g⁻¹ * k))‖ ≤ ‖a g‖ * ‖b (g⁻¹ * k)‖ := by
  simpa only [α.norm_apply] using norm_mul_le (a g) (α g (b (g⁻¹ * k)))

theorem norm_conv_le (a b : CrossedProduct α) (k : G) :
    ‖∑' g, a g * α g (b (g⁻¹ * k))‖ ≤ ∑' g, ‖a g‖ * ‖b (g⁻¹ * k)‖ :=
  tsum_of_norm_bounded (summable_norm_majorant a b k).hasSum fun g => norm_term_le a b g k

instance : Mul (CrossedProduct α) where
  mul a b := mk (fun k => ∑' g, a g * α g (b (g⁻¹ * k)))
    ((summable_majorants a b).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_conv_le a b))

theorem mul_apply (a b : CrossedProduct α) (k : G) :
    (a * b) k = ∑' g, a g * α g (b (g⁻¹ * k)) := rfl

protected theorem norm_mul_le (a b : CrossedProduct α) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq_tsum a, norm_eq_tsum b, ← Ell1.tsum_conv a.summable_norm b.summable_norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _), norm_eq_tsum]
  exact (a * b).summable_norm.tsum_le_tsum (norm_conv_le a b) (summable_majorants a b)

theorem single_mul_apply (g : G) (a : A) (b : CrossedProduct α) (k : G) :
    (single (α := α) g a * b) k = a * α g (b (g⁻¹ * k)) := by
  rw [mul_apply, tsum_eq_single g (fun h hh => by simp [single_apply_of_ne hh])]
  simp

theorem mul_single_apply (a : CrossedProduct α) (g : G) (b : A) (k : G) :
    (a * single (α := α) g b) k = a (k * g⁻¹) * α (k * g⁻¹) b := by
  rw [mul_apply, tsum_eq_single (k * g⁻¹)]
  · simp
  · intro h hh
    have h' : h⁻¹ * k ≠ g := by
      intro he
      apply hh
      calc
        h = h * g * g⁻¹ := by simp
        _ = k * g⁻¹ := by rw [← he, mul_inv_cancel_left]
    simp [single_apply_of_ne h']

@[simp] theorem single_mul_single (g h : G) (a b : A) :
    single (α := α) g a * single h b = single (g * h) (a * α g b) := by
  ext k
  rw [single_mul_apply]
  by_cases hk : k = g * h
  · subst k
    simp
  · have hne : g⁻¹ * k ≠ h := by
      intro he
      apply hk
      rw [← he, mul_inv_cancel_left]
    simp [single_apply_of_ne hk, single_apply_of_ne hne]

variable [CompleteSpace A]

theorem summable_mul_conv (a b : CrossedProduct α) (k : G) :
    Summable fun g => a g * α g (b (g⁻¹ * k)) :=
  Summable.of_norm_bounded (summable_norm_majorant a b k) fun g => norm_term_le a b g k

theorem mul_assoc' (a b c : CrossedProduct α) : a * b * c = a * (b * c) := by
  ext k
  have hs : Summable fun p : G × G =>
      (a p.1 * α p.1 (b (p.1⁻¹ * p.2))) * α p.2 (c (p.2⁻¹ * k)) := by
    refine Summable.of_norm_bounded ((Ell1.summable_shear a.summable_norm b.summable_norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right ‖c‖) fun p => ?_
    refine (norm_mul_le _ _).trans ?_
    rw [α.norm_apply]
    exact mul_le_mul (norm_term_le a b p.1 p.2) (norm_apply_le c _) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    (a * b * c) k = ∑' j, ∑' g,
        (a g * α g (b (g⁻¹ * j))) * α j (c (j⁻¹ * k)) := by
      rw [mul_apply]
      refine tsum_congr fun j => ?_
      rw [mul_apply, (summable_mul_conv a b j).tsum_mul_right]
    _ = ∑' g, ∑' j, (a g * α g (b (g⁻¹ * j))) * α j (c (j⁻¹ * k)) :=
      Summable.tsum_comm (f := fun g j =>
        (a g * α g (b (g⁻¹ * j))) * α j (c (j⁻¹ * k))) hs
    _ = (a * (b * c)) k := by
      rw [mul_apply]
      refine tsum_congr fun g => ?_
      rw [mul_apply, (summable_mul_conv b c (g⁻¹ * k)).map_tsum (α g) (α.continuous g)]
      have hm : Summable fun j => α g (b j * α j (c (j⁻¹ * (g⁻¹ * k)))) :=
        (summable_mul_conv b c (g⁻¹ * k)).map (α g) (α.continuous g)
      rw [← hm.tsum_mul_left,
        ← (Equiv.mulLeft g⁻¹).tsum_eq
          (fun j => a g * α g (b j * α j (c (j⁻¹ * (g⁻¹ * k)))))]
      refine tsum_congr fun j => ?_
      have hk : (g⁻¹ * j)⁻¹ * (g⁻¹ * k) = j⁻¹ * k := by simp [mul_assoc]
      change (a g * α g (b (g⁻¹ * j))) * α j (c (j⁻¹ * k)) =
        a g * α g (b (g⁻¹ * j) * α (g⁻¹ * j) (c ((g⁻¹ * j)⁻¹ * (g⁻¹ * k))))
      rw [hk, map_mul, ← α.mul_apply, mul_inv_cancel_left, mul_assoc]

theorem mul_add' (a b c : CrossedProduct α) : a * (b + c) = a * b + a * c := by
  ext g
  simp only [mul_apply, add_apply, map_add, mul_add]
  exact (summable_mul_conv a b g).tsum_add (summable_mul_conv a c g)

theorem add_mul' (a b c : CrossedProduct α) : (a + b) * c = a * c + b * c := by
  ext g
  simp only [mul_apply, add_apply, add_mul]
  exact (summable_mul_conv a c g).tsum_add (summable_mul_conv b c g)

instance : NonUnitalNormedRing (CrossedProduct α) :=
  { (inferInstance : NormedAddCommGroup (CrossedProduct α)),
    (inferInstance : Mul (CrossedProduct α)) with
    mul_assoc := mul_assoc'
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := fun a => by ext g; simp [mul_apply]
    mul_zero := fun a => by ext g; simp [mul_apply]
    norm_mul_le := CrossedProduct.norm_mul_le }

theorem smul_mul' [IsScalarTower 𝕜 A A] (c : 𝕜) (a b : CrossedProduct α) :
    (c • a) * b = c • (a * b) := by
  ext g
  simp only [mul_apply, smul_apply, smul_mul_assoc]
  exact (summable_mul_conv a b g).tsum_const_smul c

theorem mul_smul' [SMulCommClass 𝕜 A A] (c : 𝕜) (a b : CrossedProduct α) :
    a * (c • b) = c • (a * b) := by
  ext g
  simp only [mul_apply, smul_apply, α.map_smul, mul_smul_comm]
  exact (summable_mul_conv a b g).tsum_const_smul c

instance [IsScalarTower 𝕜 A A] : IsScalarTower 𝕜 (CrossedProduct α) (CrossedProduct α) where
  smul_assoc := smul_mul'

instance [SMulCommClass 𝕜 A A] : SMulCommClass 𝕜 (CrossedProduct α) (CrossedProduct α) where
  smul_comm c a b := (mul_smul' c a b).symm

end NonUnital

section Unital

variable [NormedRing A] [NormedSpace 𝕜 A] {α : IsometricAction 𝕜 G A}

instance : One (CrossedProduct α) := ⟨single 1 1⟩

theorem one_def : (1 : CrossedProduct α) = single 1 1 := rfl

theorem one_apply [DecidableEq G] (g : G) : (1 : CrossedProduct α) g = if g = 1 then 1 else 0 :=
  single_apply 1 g 1

instance [NormOneClass A] : NormOneClass (CrossedProduct α) where
  norm_one := by rw [one_def, norm_single, norm_one]

variable [CompleteSpace A]

instance : NormedRing (CrossedProduct α) :=
  { (inferInstance : NonUnitalNormedRing (CrossedProduct α)),
    (inferInstance : One (CrossedProduct α)) with
    one_mul := fun a => by ext g; rw [one_def, single_mul_apply]; simp
    mul_one := fun a => by ext g; rw [one_def, mul_single_apply]; simp }

end Unital

section Algebra

variable [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {α : IsometricAction 𝕜 G A}

instance : Algebra 𝕜 (CrossedProduct α) := Algebra.ofModule smul_mul' mul_smul'

instance : NormedAlgebra 𝕜 (CrossedProduct α) where
  norm_smul_le := norm_smul_le

theorem algebraMap_eq_single (c : 𝕜) :
    algebraMap 𝕜 (CrossedProduct α) c = single 1 (algebraMap 𝕜 A c) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← single_smul, Algebra.algebraMap_eq_smul_one]

end Algebra

end CrossedProduct

end Bost
