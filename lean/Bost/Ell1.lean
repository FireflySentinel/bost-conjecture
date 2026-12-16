import Mathlib

/-!
# The convolution algebra `ℓ¹(G; R)`

`Ell1 G R` is the Banach algebra of absolutely summable functions `G → R` on a discrete group `G`
with values in a normed ring `R`, with convolution `(a * b) g = ∑ h, a h * b (h⁻¹ * g)`.
-/

open scoped BigOperators ENNReal NNReal

noncomputable section

namespace Bost

/-- Absolutely summable functions `G → R`. -/
def Ell1 (G : Type*) (R : Type*) [NormedRing R] : Type _ := lp (fun _ : G => R) 1

namespace Ell1

variable {G : Type*} {R : Type*} [NormedRing R]

instance : NormedAddCommGroup (Ell1 G R) := inferInstanceAs (NormedAddCommGroup (lp (fun _ : G => R) 1))

instance [CompleteSpace R] : CompleteSpace (Ell1 G R) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : G => R) 1))

/-- The function underlying an element of `Ell1 G R`. -/
def toFun (a : Ell1 G R) : G → R := (a : lp (fun _ : G => R) 1).1

instance : CoeFun (Ell1 G R) (fun _ => G → R) := ⟨toFun⟩

instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] : NormedSpace 𝕜 (Ell1 G R) :=
  inferInstanceAs (NormedSpace 𝕜 (lp (fun _ : G => R) 1))

@[ext] theorem ext {a b : Ell1 G R} (h : ∀ g, a g = b g) : a = b := lp.ext (funext h)

theorem summable_norm (a : Ell1 G R) : Summable fun g => ‖a g‖ := by
  have h := (lp.memℓp (E := fun _ : G => R) a).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact h

theorem norm_eq_tsum (a : Ell1 G R) : ‖a‖ = ∑' g, ‖a g‖ := by
  have := lp.norm_eq_tsum_rpow (p := 1) (by norm_num) (show lp (fun _ : G => R) 1 from a)
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at this
  exact this

/-- Build an element from a summable function. -/
def mk (f : G → R) (hf : Summable fun g => ‖f g‖) : Ell1 G R :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

@[simp] theorem mk_apply (f : G → R) (hf) (g : G) : mk f hf g = f g := rfl

@[simp] theorem zero_apply (g : G) : (0 : Ell1 G R) g = 0 := rfl
@[simp] theorem add_apply (a b : Ell1 G R) (g : G) : (a + b) g = a g + b g := rfl
@[simp] theorem neg_apply (a : Ell1 G R) (g : G) : (-a) g = -a g := rfl
@[simp] theorem sub_apply (a b : Ell1 G R) (g : G) : (a - b) g = a g - b g := rfl
@[simp] theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (c : 𝕜) (a : Ell1 G R) (g : G) :
    (c • a) g = c • a g := rfl

/-- The function supported at `g` with value `r`. -/
def single [DecidableEq G] (g : G) (r : R) : Ell1 G R :=
  mk (Pi.single g r) (summable_of_ne_finset_zero (s := {g}) (by
    intro b hb; simp only [Finset.mem_singleton] at hb; simp [Pi.single_eq_of_ne hb]))

@[simp] theorem single_apply [DecidableEq G] (g h : G) (r : R) :
    single g r h = if h = g then r else 0 := by
  simp [single, Pi.single_apply]


/-! ### Elementary facts about the norm and evaluation -/

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → Ell1 G R) (g : G) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem norm_apply_le (a : Ell1 G R) (g : G) : ‖a g‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum]
  exact a.summable_norm.le_tsum g fun _ _ => norm_nonneg _

theorem sum_norm_le (a : Ell1 G R) (s : Finset G) : ∑ g ∈ s, ‖a g‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum]
  exact a.summable_norm.sum_le_tsum s fun _ _ => norm_nonneg _

theorem norm_mk (f : G → R) (hf) : ‖mk f hf‖ = ∑' g, ‖f g‖ := norm_eq_tsum _

/-- Evaluation at `g`, as an additive map. -/
def evalHom (G R : Type*) [NormedRing R] (g : G) : Ell1 G R →+ R where
  toFun a := a g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem evalHom_apply (g : G) (a : Ell1 G R) : evalHom G R g a = a g := rfl

theorem continuous_evalHom (g : G) : Continuous (evalHom G R g) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using norm_apply_le a g

theorem continuous_eval (g : G) : Continuous fun a : Ell1 G R => a g := continuous_evalHom g

/-! ### Elements supported at one point -/

section Single

variable [DecidableEq G]

theorem single_apply_self (g : G) (r : R) : single g r g = r := by simp

theorem single_apply_of_ne {g h : G} (hgh : h ≠ g) (r : R) : single g r h = 0 := by simp [hgh]

@[simp] theorem single_zero (g : G) : single g (0 : R) = 0 := by ext h; simp

theorem single_add (g : G) (r s : R) : single g (r + s) = single g r + single g s := by
  ext h; by_cases hh : h = g <;> simp [hh]

theorem single_neg (g : G) (r : R) : single g (-r) = -single g r := by
  ext h; by_cases hh : h = g <;> simp [hh]

theorem single_sub (g : G) (r s : R) : single g (r - s) = single g r - single g s := by
  ext h; by_cases hh : h = g <;> simp [hh]

theorem single_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (g : G) (c : 𝕜) (r : R) :
    single g (c • r) = c • single g r := by
  ext h; by_cases hh : h = g <;> simp [hh]

@[simp] theorem norm_single (g : G) (r : R) : ‖single g r‖ = ‖r‖ := by
  rw [norm_eq_tsum, tsum_eq_single g fun h hh => by simp [hh]]
  simp

/-- `single g` as an additive map. -/
def singleHom (g : G) : R →+ Ell1 G R where
  toFun := single g
  map_zero' := single_zero g
  map_add' := single_add g

@[simp] theorem singleHom_apply (g : G) (r : R) : singleHom g r = single g r := rfl

theorem isometry_single (g : G) : Isometry (single g : R → Ell1 G R) :=
  AddMonoidHomClass.isometry_of_norm (singleHom g) fun r => norm_single g r

theorem continuous_single (g : G) : Continuous (single g : R → Ell1 G R) :=
  (isometry_single g).continuous

theorem single_injective (g : G) : Function.Injective (single g : R → Ell1 G R) :=
  (isometry_single g).injective

theorem single_sum {ι : Type*} (g : G) (s : Finset ι) (f : ι → R) :
    single g (∑ i ∈ s, f i) = ∑ i ∈ s, single g (f i) :=
  map_sum (singleHom g) f s

theorem hasSum_single (a : Ell1 G R) : HasSum (fun g => single g (a g)) a :=
  lp.hasSum_single (E := fun _ : G => R) (p := 1) (by simp) a

theorem tsum_single (a : Ell1 G R) : ∑' g, single g (a g) = a := a.hasSum_single.tsum_eq

/-- A continuous additive map is the sum of its values on the one-point pieces. -/
theorem hasSum_map_single {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {Φ : Type*} [FunLike Φ (Ell1 G R) E] [AddMonoidHomClass Φ (Ell1 G R) E]
    (φ : Φ) (hφ : Continuous φ) (a : Ell1 G R) :
    HasSum (fun g => φ (single g (a g))) (φ a) :=
  a.hasSum_single.map φ hφ

theorem map_eq_tsum_single {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    {Φ : Type*} [FunLike Φ (Ell1 G R) E] [AddMonoidHomClass Φ (Ell1 G R) E]
    (φ : Φ) (hφ : Continuous φ) (a : Ell1 G R) :
    φ a = ∑' g, φ (single g (a g)) :=
  (hasSum_map_single φ hφ a).tsum_eq.symm

/-- Two continuous additive maps which agree on all `single g r` are equal. -/
theorem eq_of_single {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    {Φ Ψ : Type*} [FunLike Φ (Ell1 G R) E] [AddMonoidHomClass Φ (Ell1 G R) E]
    [FunLike Ψ (Ell1 G R) E] [AddMonoidHomClass Ψ (Ell1 G R) E]
    (φ : Φ) (ψ : Ψ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ g r, φ (single g r) = ψ (single g r)) (a : Ell1 G R) : φ a = ψ a := by
  rw [map_eq_tsum_single φ hφ, map_eq_tsum_single ψ hψ]
  simp only [h]

end Single

/-- The continuous additive map on `Ell1 G R` with prescribed, uniformly bounded, values
`φ g r` on `single g r`. -/
def liftAdd {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (φ : G → R →+ E)
    (hφ : ∃ C : ℝ, ∀ g r, ‖φ g r‖ ≤ C * ‖r‖) : Ell1 G R →+ E where
  toFun a := ∑' g, φ g (a g)
  map_zero' := by simp
  map_add' a b := by
    obtain ⟨C, hC⟩ := hφ
    have H : ∀ a : Ell1 G R, Summable fun g => φ g (a g) := fun a =>
      Summable.of_norm_bounded (a.summable_norm.mul_left C) fun g => hC g _
    simp only [add_apply, map_add]
    exact (H a).tsum_add (H b)

section LiftAdd

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (φ : G → R →+ E)
  (hφ : ∃ C : ℝ, ∀ g r, ‖φ g r‖ ≤ C * ‖r‖)

theorem liftAdd_apply (a : Ell1 G R) : liftAdd φ hφ a = ∑' g, φ g (a g) := rfl

theorem norm_liftAdd_le {C : ℝ} (hC : ∀ g r, ‖φ g r‖ ≤ C * ‖r‖) (a : Ell1 G R) :
    ‖liftAdd φ hφ a‖ ≤ C * ‖a‖ := by
  rw [norm_eq_tsum, ← tsum_mul_left, liftAdd_apply]
  exact tsum_of_norm_bounded (a.summable_norm.mul_left C).hasSum fun g => hC g _

theorem continuous_liftAdd : Continuous (liftAdd φ hφ) := by
  obtain ⟨C, hC⟩ := id hφ
  exact AddMonoidHomClass.continuous_of_bound _ C (norm_liftAdd_le φ hφ hC)

@[simp] theorem liftAdd_single [DecidableEq G] (g : G) (r : R) :
    liftAdd φ hφ (single g r) = φ g r := by
  rw [liftAdd_apply, tsum_eq_single g fun h hh => by simp [hh]]
  simp

end LiftAdd

/-! ### Scalar convolution estimates -/

section Scalar

variable [Group G]

/-- The bijection `(h, g) ↦ (h, h⁻¹ * g)` of `G × G`. -/
def shear (G : Type*) [Group G] : G × G ≃ G × G :=
  Equiv.prodShear (Equiv.refl G) fun h => Equiv.mulLeft h⁻¹

@[simp] theorem shear_apply (p : G × G) : shear G p = (p.1, p.1⁻¹ * p.2) := rfl

variable {u v : G → ℝ}

theorem summable_shear (hu : Summable u) (hv : Summable v) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) :
    Summable fun p : G × G => u p.1 * v (p.1⁻¹ * p.2) :=
  (shear G).summable_iff.2 (hu.mul_of_nonneg hv hu0 hv0)

theorem summable_conv_left (hu : Summable u) (hv : Summable v) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (g : G) :
    Summable fun h => u h * v (h⁻¹ * g) :=
  (summable_shear hu hv hu0 hv0).comp_injective (i := fun h : G => (h, g))
    fun _ _ h => congrArg Prod.fst h

theorem summable_conv (hu : Summable u) (hv : Summable v) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) :
    Summable fun g => ∑' h, u h * v (h⁻¹ * g) := by
  have h := ((Equiv.prodComm G G).summable_iff.2 (summable_shear hu hv hu0 hv0))
  exact h.prod

theorem tsum_conv (hu : Summable u) (hv : Summable v) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) :
    ∑' g, ∑' h, u h * v (h⁻¹ * g) = (∑' g, u g) * ∑' g, v g := by
  have h := summable_shear hu hv hu0 hv0
  rw [Summable.tsum_comm (f := fun h g => u h * v (h⁻¹ * g)) h, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.mulLeft k⁻¹).tsum_eq v

end Scalar

/-! ### The convolution product -/

section Mul

variable [Group G]

theorem summable_norm_conv (a b : Ell1 G R) (g : G) :
    Summable fun h => ‖a h‖ * ‖b (h⁻¹ * g)‖ :=
  summable_conv_left a.summable_norm b.summable_norm (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) g

theorem summable_norm_mul_conv (a b : Ell1 G R) (g : G) :
    Summable fun h => ‖a h * b (h⁻¹ * g)‖ :=
  (summable_norm_conv a b g).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_mul_le _ _

theorem summable_mul_conv [CompleteSpace R] (a b : Ell1 G R) (g : G) :
    Summable fun h => a h * b (h⁻¹ * g) :=
  (summable_norm_mul_conv a b g).of_norm

theorem norm_conv_le (a b : Ell1 G R) (g : G) :
    ‖∑' h, a h * b (h⁻¹ * g)‖ ≤ ∑' h, ‖a h‖ * ‖b (h⁻¹ * g)‖ :=
  tsum_of_norm_bounded (summable_norm_conv a b g).hasSum fun _ => norm_mul_le _ _

theorem summable_tsum_norm_conv (a b : Ell1 G R) :
    Summable fun g => ∑' h, ‖a h‖ * ‖b (h⁻¹ * g)‖ :=
  summable_conv (u := fun g => ‖a g‖) (v := fun g => ‖b g‖) a.summable_norm b.summable_norm
    (fun _ => norm_nonneg _) fun _ => norm_nonneg _

/-- Convolution. -/
instance : Mul (Ell1 G R) where
  mul a b := mk (fun g => ∑' h, a h * b (h⁻¹ * g))
    ((summable_tsum_norm_conv a b).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_conv_le a b))

theorem mul_apply (a b : Ell1 G R) (g : G) : (a * b) g = ∑' h, a h * b (h⁻¹ * g) := rfl

/-- The unit is the function supported at `1` with value `1`. -/
instance : One (Ell1 G R) where
  one := @single G R _ (Classical.decEq G) 1 1

theorem one_def [DecidableEq G] : (1 : Ell1 G R) = single 1 1 := by
  change @single G R _ (Classical.decEq G) 1 1 = _
  congr!

theorem one_apply [DecidableEq G] (g : G) : (1 : Ell1 G R) g = if g = 1 then 1 else 0 := by
  rw [one_def, single_apply]

protected theorem norm_mul_le (a b : Ell1 G R) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq_tsum a, norm_eq_tsum b, ← tsum_conv a.summable_norm b.summable_norm
    (fun _ => norm_nonneg _) fun _ => norm_nonneg _, norm_eq_tsum]
  exact (a * b).summable_norm.tsum_le_tsum (norm_conv_le a b) (summable_tsum_norm_conv a b)

theorem single_mul_apply [DecidableEq G] (g : G) (r : R) (b : Ell1 G R) (k : G) :
    (single g r * b) k = r * b (g⁻¹ * k) := by
  rw [mul_apply, tsum_eq_single g fun h hh => by simp [hh]]
  simp

theorem mul_single_apply [DecidableEq G] (a : Ell1 G R) (g : G) (r : R) (k : G) :
    (a * single g r) k = a (k * g⁻¹) * r := by
  rw [mul_apply, tsum_eq_single (k * g⁻¹) fun h hh => ?_]
  · simp
  · rw [single_apply_of_ne, mul_zero]
    rintro rfl
    simp at hh

/-- Products of elements supported at one point. -/
@[simp] theorem single_mul_single [DecidableEq G] (g h : G) (r s : R) :
    single g r * single h s = single (g * h) (r * s) := by
  ext k
  rw [single_mul_apply, single_apply, single_apply]
  by_cases hk : k = g * h
  · simp [hk]
  · rw [ite_eq_right hk, ite_eq_right, mul_zero]
    rintro rfl
    simp at hk

variable [CompleteSpace R]

theorem mul_assoc' (a b c : Ell1 G R) : a * b * c = a * (b * c) := by
  ext g
  have hS : Summable fun p : G × G => a p.1 * b (p.1⁻¹ * p.2) * c (p.2⁻¹ * g) := by
    refine Summable.of_norm_bounded ((summable_shear a.summable_norm b.summable_norm
      (fun _ => norm_nonneg _) fun _ => norm_nonneg _).mul_right ‖c‖) fun p => ?_
    refine (norm_mul_le _ _).trans ?_
    gcongr
    · exact norm_mul_le _ _
    · exact norm_apply_le c _
  calc (a * b * c) g = ∑' k, ∑' h, a h * b (h⁻¹ * k) * c (k⁻¹ * g) := by
        rw [mul_apply]
        refine tsum_congr fun k => ?_
        rw [mul_apply, (summable_mul_conv a b k).tsum_mul_right]
    _ = ∑' h, ∑' k, a h * b (h⁻¹ * k) * c (k⁻¹ * g) :=
        Summable.tsum_comm (f := fun h k => a h * b (h⁻¹ * k) * c (k⁻¹ * g)) hS
    _ = (a * (b * c)) g := by
        rw [mul_apply]
        refine tsum_congr fun h => ?_
        rw [mul_apply, ← (summable_mul_conv b c _).tsum_mul_left,
          ← (Equiv.mulLeft h⁻¹).tsum_eq fun k => a h * (b k * c (k⁻¹ * (h⁻¹ * g)))]
        refine tsum_congr fun k => ?_
        simp [mul_assoc]

theorem mul_add' (a b c : Ell1 G R) : a * (b + c) = a * b + a * c := by
  ext g
  simp only [mul_apply, add_apply, mul_add]
  exact (summable_mul_conv a b g).tsum_add (summable_mul_conv a c g)

theorem add_mul' (a b c : Ell1 G R) : (a + b) * c = a * c + b * c := by
  ext g
  simp only [mul_apply, add_apply, add_mul]
  exact (summable_mul_conv a c g).tsum_add (summable_mul_conv b c g)

/-- `ℓ¹(G; R)` is a Banach ring under convolution. -/
instance : NormedRing (Ell1 G R) :=
  { (inferInstance : NormedAddCommGroup (Ell1 G R)),
    (inferInstance : Mul (Ell1 G R)), (inferInstance : One (Ell1 G R)) with
    mul_assoc := mul_assoc'
    one_mul := fun a => by
      classical
      ext g; rw [one_def, single_mul_apply]; simp
    mul_one := fun a => by
      classical
      ext g; rw [one_def, mul_single_apply]; simp
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := fun a => by ext g; simp [mul_apply]
    mul_zero := fun a => by ext g; simp [mul_apply]
    norm_mul_le := Ell1.norm_mul_le }

instance [NormOneClass R] : NormOneClass (Ell1 G R) where
  norm_one := by classical rw [one_def, norm_single, norm_one]

section Algebra

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R]

theorem smul_mul' (c : 𝕜) (a b : Ell1 G R) : c • a * b = c • (a * b) := by
  ext g
  simp only [mul_apply, smul_apply, smul_mul_assoc]
  exact (summable_mul_conv a b g).tsum_const_smul c

theorem mul_smul' (c : 𝕜) (a b : Ell1 G R) : a * c • b = c • (a * b) := by
  ext g
  simp only [mul_apply, smul_apply, mul_smul_comm]
  exact (summable_mul_conv a b g).tsum_const_smul c

instance : Algebra 𝕜 (Ell1 G R) := Algebra.ofModule smul_mul' mul_smul'

instance : NormedAlgebra 𝕜 (Ell1 G R) where
  norm_smul_le c a := norm_smul_le c a

theorem algebraMap_def (c : 𝕜) : algebraMap 𝕜 (Ell1 G R) c = c • (1 : Ell1 G R) := rfl

theorem algebraMap_eq_single [DecidableEq G] (c : 𝕜) :
    algebraMap 𝕜 (Ell1 G R) c = single 1 (algebraMap 𝕜 R c) := by
  rw [algebraMap_def, one_def, ← single_smul, Algebra.algebraMap_eq_smul_one]

end Algebra

/-- The inclusion of the coefficient ring, `r ↦ single 1 r`, as a ring homomorphism. -/
def singleOneHom (G R : Type*) [Group G] [DecidableEq G] [NormedRing R] [CompleteSpace R] :
    R →+* Ell1 G R :=
  { singleHom (1 : G) with
    map_one' := (one_def (G := G) (R := R)).symm
    map_mul' := fun r s => by simp }

@[simp] theorem singleOneHom_apply [DecidableEq G] (r : R) :
    singleOneHom G R r = single 1 r := rfl

section Single

variable [DecidableEq G]

omit [CompleteSpace R] in
/-- Products of lists of elements supported at one point. -/
theorem single_list_prod_map {ι : Type*} (l : List ι) (g : ι → G) (r : ι → R) :
    (l.map fun i => single (g i) (r i)).prod = single (l.map g).prod (l.map r).prod := by
  induction l with
  | nil => simp [one_def]
  | cons i l ih => simp [ih]

omit [CompleteSpace R] in
theorem single_list_prod (l : List G) (p : G → R) :
    (l.map fun g => single g (p g)).prod = single l.prod (l.map p).prod := by
  simpa using single_list_prod_map l id p

theorem single_pow (g : G) (r : R) (n : ℕ) : single g r ^ n = single (g ^ n) (r ^ n) := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [pow_succ, ih, single_mul_single, pow_succ, pow_succ]

/-- `single g r` is invertible when `r` is. -/
theorem isUnit_single (g : G) {r : R} (hr : IsUnit r) : IsUnit (single g r) := by
  obtain ⟨u, rfl⟩ := hr
  exact ⟨⟨single g u, single g⁻¹ ↑u⁻¹, by simp [one_def], by simp [one_def]⟩, rfl⟩

end Single

end Mul

/-! ### Change of coefficients -/

section Map

variable {S : Type*} [NormedRing S] {T : Type*} [NormedRing T]

/-- A bounded additive map of coefficients induces an additive map of `ℓ¹` algebras. -/
def mapAdd (G : Type*) (f : R →+ S) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖) : Ell1 G R →+ Ell1 G S where
  toFun a := mk (fun g => f (a g)) (by
    obtain ⟨C, hC⟩ := hf
    exact (a.summable_norm.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun g => hC _)
  map_zero' := by ext g; simp
  map_add' a b := by ext g; simp

section

variable (f : R →+ S) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖)

@[simp] theorem mapAdd_apply (a : Ell1 G R) (g : G) : mapAdd G f hf a g = f (a g) := rfl

theorem norm_mapAdd_le {C : ℝ} (hC : ∀ r, ‖f r‖ ≤ C * ‖r‖) (a : Ell1 G R) :
    ‖mapAdd G f hf a‖ ≤ C * ‖a‖ := by
  rw [norm_eq_tsum, norm_eq_tsum, ← tsum_mul_left]
  exact (mapAdd G f hf a).summable_norm.tsum_le_tsum (fun g => hC _) (a.summable_norm.mul_left C)

theorem continuous_mapAdd : Continuous (mapAdd G f hf) := by
  obtain ⟨C, hC⟩ := id hf
  exact AddMonoidHomClass.continuous_of_bound _ C (norm_mapAdd_le f hf hC)

@[simp] theorem mapAdd_single [DecidableEq G] (g : G) (r : R) :
    mapAdd G f hf (single g r) = single g (f r) := by
  ext h; by_cases hh : h = g <;> simp [hh]

include hf in
theorem continuous_of_bounded : Continuous f := by
  obtain ⟨C, hC⟩ := hf
  exact AddMonoidHomClass.continuous_of_bound f C hC

end

variable [Group G] [CompleteSpace R] [CompleteSpace S] [CompleteSpace T]

/-- A bounded multiplicative additive map of coefficients, not necessarily preserving `1` (for
instance a corner inclusion `R → Mₙ(R)`), induces a map of `ℓ¹` algebras. -/
def mapNonUnital (G : Type*) [Group G] (f : R →ₙ+* S) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖) :
    Ell1 G R →ₙ+* Ell1 G S :=
  { mapAdd G (f : R →+ S) hf with
    map_mul' := fun a b => by
      ext g
      change f (∑' h, a h * b (h⁻¹ * g)) = ∑' h, f (a h) * f (b (h⁻¹ * g))
      rw [(summable_mul_conv a b g).map_tsum f (continuous_of_bounded (f : R →+ S) hf)]
      exact tsum_congr fun h => map_mul f _ _ }

section

variable (f : R →ₙ+* S) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖)

@[simp] theorem mapNonUnital_apply (a : Ell1 G R) (g : G) : mapNonUnital G f hf a g = f (a g) := rfl

theorem norm_mapNonUnital_le {C : ℝ} (hC : ∀ r, ‖f r‖ ≤ C * ‖r‖) (a : Ell1 G R) :
    ‖mapNonUnital G f hf a‖ ≤ C * ‖a‖ :=
  norm_mapAdd_le (f : R →+ S) hf hC a

theorem continuous_mapNonUnital : Continuous (mapNonUnital G f hf) :=
  continuous_mapAdd (f : R →+ S) hf

@[simp] theorem mapNonUnital_single [DecidableEq G] (g : G) (r : R) :
    mapNonUnital G f hf (single g r) = single g (f r) :=
  mapAdd_single (f : R →+ S) hf g r

end

/-- A bounded ring homomorphism of coefficients induces a ring homomorphism of `ℓ¹` algebras. -/
def map (G : Type*) [Group G] (f : R →+* S) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖) :
    Ell1 G R →+* Ell1 G S :=
  { mapNonUnital G (f : R →ₙ+* S) hf with
    map_one' := by
      classical
      ext g
      change f ((1 : Ell1 G R) g) = (1 : Ell1 G S) g
      rw [one_apply, one_apply]
      split_ifs <;> simp }

section

variable (f : R →+* S) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖)

@[simp] theorem map_apply (a : Ell1 G R) (g : G) : map G f hf a g = f (a g) := rfl

theorem norm_map_le {C : ℝ} (hC : ∀ r, ‖f r‖ ≤ C * ‖r‖) (a : Ell1 G R) :
    ‖map G f hf a‖ ≤ C * ‖a‖ :=
  norm_mapAdd_le (f : R →+ S) hf hC a

theorem continuous_map : Continuous (map G f hf) :=
  continuous_mapAdd (f : R →+ S) hf

@[simp] theorem map_single [DecidableEq G] (g : G) (r : R) :
    map G f hf (single g r) = single g (f r) :=
  mapAdd_single (f : R →+ S) hf g r

theorem map_map (f' : S →+* T) (hf') (hc) (a : Ell1 G R) :
    map G f' hf' (map G f hf a) = map G (f'.comp f) hc a := rfl

theorem map_injective (hinj : Function.Injective f) : Function.Injective (map G f hf) := by
  intro a b h
  ext g
  exact hinj (congrArg (fun c : Ell1 G S => c g) h)

theorem map_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] [NormedAlgebra 𝕜 S]
    (hs : ∀ (c : 𝕜) r, f (c • r) = c • f r) (c : 𝕜) (a : Ell1 G R) :
    map G f hf (c • a) = c • map G f hf a := by
  ext g; simp [hs]

end

end Map

/-! ### Change of groups -/

section MapDomain

variable {H : Type*}

/-- Extension by zero along an injection of index sets. -/
def extend (f : H → G) (hf : Function.Injective f) : Ell1 H R →+ Ell1 G R where
  toFun a := mk (Function.extend f a 0) (by
    refine (hf.summable_iff fun g hg => ?_).1 ?_
    · rw [Function.extend_apply' _ _ _ hg]; simp
    · simpa [Function.comp_def, hf.extend_apply] using a.summable_norm)
  map_zero' := by
    ext g
    by_cases hg : ∃ h, f h = g
    · obtain ⟨h, rfl⟩ := hg; simp [hf.extend_apply]
    · simp [Function.extend_apply' _ _ _ hg]
  map_add' a b := by
    ext g
    by_cases hg : ∃ h, f h = g
    · obtain ⟨h, rfl⟩ := hg; simp [hf.extend_apply]
    · simp [Function.extend_apply' _ _ _ hg]

section

variable (f : H → G) (hf : Function.Injective f)

@[simp] theorem extend_apply (a : Ell1 H R) (h : H) : extend f hf a (f h) = a h :=
  hf.extend_apply _ _ _

theorem extend_apply_of_notMem (a : Ell1 H R) {g : G} (hg : ∀ h, f h ≠ g) : extend f hf a g = 0 :=
  Function.extend_apply' _ _ _ fun ⟨h, hh⟩ => hg h hh

theorem norm_extend (a : Ell1 H R) : ‖extend f hf a‖ = ‖a‖ := by
  rw [norm_eq_tsum, norm_eq_tsum, ← hf.tsum_eq]
  · simp
  · intro g hg
    by_contra h
    refine hg ?_
    change ‖extend f hf a g‖ = 0
    rw [extend_apply_of_notMem f hf a fun h' hh => h ⟨h', hh⟩, norm_zero]

end

/-- Restriction of a function on `G` along an injection `H → G`. -/
def comap (f : H → G) (hf : Function.Injective f) (a : Ell1 G R) : Ell1 H R :=
  mk (fun h => a (f h)) (a.summable_norm.comp_injective hf)

@[simp] theorem comap_apply (f : H → G) (hf : Function.Injective f) (a : Ell1 G R) (h : H) :
    comap f hf a h = a (f h) := rfl

theorem norm_comap_le (f : H → G) (hf : Function.Injective f) (a : Ell1 G R) :
    ‖comap f hf a‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum, norm_eq_tsum]
  exact tsum_comp_le_tsum_of_inj a.summable_norm (fun _ => norm_nonneg _) hf

variable [Group G] [Group H] [CompleteSpace R]

/-- An injective group homomorphism `H → G` induces an isometric ring homomorphism
`ℓ¹(H; R) → ℓ¹(G; R)`. -/
def mapDomain (R : Type*) [NormedRing R] [CompleteSpace R] (f : H →* G)
    (hf : Function.Injective f) : Ell1 H R →+* Ell1 G R :=
  { extend f hf with
    map_one' := by
      classical
      ext g
      change extend f hf (1 : Ell1 H R) g = _
      rw [one_apply]
      split_ifs with hg
      · rw [hg, ← map_one f, extend_apply, one_apply, ite_eq_left rfl]
      · by_cases h : ∃ h, f h = g
        · obtain ⟨h, rfl⟩ := h
          rw [extend_apply, one_apply, ite_eq_right]
          rintro rfl
          exact hg (map_one f)
        · exact extend_apply_of_notMem f hf _ fun h' hh => h ⟨h', hh⟩
    map_mul' := fun a b => by
      ext g
      change extend f hf (a * b) g = (extend f hf a * extend f hf b) g
      rw [mul_apply, ← hf.tsum_eq]
      · by_cases h : ∃ h, f h = g
        · obtain ⟨h, rfl⟩ := h
          rw [extend_apply, mul_apply]
          refine tsum_congr fun k => ?_
          rw [extend_apply, ← map_inv, ← map_mul, extend_apply]
        · rw [extend_apply_of_notMem f hf _ fun h' hh => h ⟨h', hh⟩]
          refine Eq.symm ((tsum_congr fun k => ?_).trans tsum_zero)
          rw [extend_apply_of_notMem f hf b, mul_zero]
          intro k' hk'
          exact h ⟨k * k', by rw [map_mul, hk', mul_inv_cancel_left]⟩
      · intro k hk
        by_contra h
        refine hk ?_
        change extend f hf a k * extend f hf b (k⁻¹ * g) = 0
        rw [extend_apply_of_notMem f hf a fun h' hh => h ⟨h', hh⟩, zero_mul] }

section

variable (f : H →* G) (hf : Function.Injective f)

@[simp] theorem mapDomain_apply (a : Ell1 H R) (h : H) : mapDomain R f hf a (f h) = a h :=
  extend_apply f hf a h

theorem mapDomain_apply_of_notMem (a : Ell1 H R) {g : G} (hg : g ∉ f.range) :
    mapDomain R f hf a g = 0 :=
  extend_apply_of_notMem f hf a fun h hh => hg ⟨h, hh⟩

@[simp] theorem norm_mapDomain (a : Ell1 H R) : ‖mapDomain R f hf a‖ = ‖a‖ := norm_extend f hf a

theorem isometry_mapDomain : Isometry (mapDomain R f hf) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_mapDomain f hf)

theorem continuous_mapDomain : Continuous (mapDomain R f hf) := (isometry_mapDomain f hf).continuous

theorem mapDomain_injective : Function.Injective (mapDomain R f hf) :=
  (isometry_mapDomain f hf).injective

@[simp] theorem mapDomain_single [DecidableEq G] [DecidableEq H] (h : H) (r : R) :
    mapDomain R f hf (single h r) = single (f h) r := by
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨k, rfl⟩ := hg
    simp [hf.eq_iff]
  · rw [mapDomain_apply_of_notMem f hf _ hg, single_apply_of_ne]
    rintro rfl
    exact hg ⟨h, rfl⟩

theorem mapDomain_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (c : 𝕜) (a : Ell1 H R) :
    mapDomain R f hf (c • a) = c • mapDomain R f hf a := by
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨k, rfl⟩ := hg; simp
  · simp [mapDomain_apply_of_notMem f hf _ hg]

/-- Change of groups commutes with change of coefficients. -/
theorem map_mapDomain {S : Type*} [NormedRing S] [CompleteSpace S] (φ : R →+* S) (hφ)
    (a : Ell1 H R) :
    map G φ hφ (mapDomain R f hf a) = mapDomain S f hf (map H φ hφ a) := by
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨k, rfl⟩ := hg; simp
  · simp [mapDomain_apply_of_notMem f hf _ hg]

end

theorem comap_mapDomain (f : H →* G) (hf : Function.Injective f) (a : Ell1 H R) :
    comap f hf (mapDomain R f hf a) = a := by
  ext h; simp

theorem mapDomain_comap (f : H →* G) (hf : Function.Injective f) (a : Ell1 G R)
    (ha : ∀ g, g ∉ f.range → a g = 0) : mapDomain R f hf (comap f hf a) = a := by
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨k, rfl⟩ := hg; simp
  · rw [mapDomain_apply_of_notMem f hf _ hg, ha g hg]

theorem mem_range_mapDomain_iff (f : H →* G) (hf : Function.Injective f) (a : Ell1 G R) :
    a ∈ (mapDomain R f hf).range ↔ ∀ g, g ∉ f.range → a g = 0 :=
  ⟨by rintro ⟨b, rfl⟩ g hg; exact mapDomain_apply_of_notMem f hf b hg,
    fun ha => ⟨comap f hf a, mapDomain_comap f hf a ha⟩⟩

/-- The inclusion `ℓ¹(H; R) → ℓ¹(G; R)` of a subgroup. -/
abbrev ofSubgroup (R : Type*) [NormedRing R] [CompleteSpace R] (H : Subgroup G) :
    Ell1 H R →+* Ell1 G R :=
  mapDomain R H.subtype H.subtype_injective

/-- An element supported in the subgroup `H` comes from `ℓ¹(H; R)`. -/
theorem exists_ofSubgroup_eq (H : Subgroup G) (a : Ell1 G R) (ha : ∀ g, g ∉ H → a g = 0) :
    ∃ b : Ell1 H R, ofSubgroup R H b = a :=
  ⟨comap H.subtype H.subtype_injective a, mapDomain_comap _ _ a (by simpa using ha)⟩

theorem mem_range_ofSubgroup_iff (H : Subgroup G) (a : Ell1 G R) :
    a ∈ (ofSubgroup R H).range ↔ ∀ g, g ∉ H → a g = 0 := by
  rw [mem_range_mapDomain_iff]; simp

end MapDomain

/-! ### Truncation to finite sets -/

section Trunc

/-- Restriction of `a` to the finite set `K`, extended by zero. -/
def trunc (K : Finset G) : Ell1 G R →+ Ell1 G R where
  toFun a := mk (Set.indicator (K : Set G) a) (by
    refine (a.summable_norm.indicator (K : Set G)).congr fun g => ?_
    exact (norm_indicator_eq_indicator_norm _ _).symm)
  map_zero' := by ext g; simp
  map_add' a b := by
    ext g
    by_cases hg : g ∈ (K : Set G)
    · simp [Set.indicator_of_mem hg]
    · simp [Set.indicator_of_notMem hg]

theorem trunc_apply [DecidableEq G] (K : Finset G) (a : Ell1 G R) (g : G) :
    trunc K a g = if g ∈ K then a g else 0 := by
  change Set.indicator (K : Set G) a g = _
  simp [Set.indicator_apply]

theorem trunc_apply_of_mem {K : Finset G} {g : G} (hg : g ∈ K) (a : Ell1 G R) :
    trunc K a g = a g := by classical rw [trunc_apply, ite_eq_left hg]

theorem trunc_apply_of_notMem {K : Finset G} {g : G} (hg : g ∉ K) (a : Ell1 G R) :
    trunc K a g = 0 := by classical rw [trunc_apply, ite_eq_right hg]

theorem trunc_eq_sum [DecidableEq G] (K : Finset G) (a : Ell1 G R) :
    trunc K a = ∑ g ∈ K, single g (a g) := by
  ext g
  rw [coe_sum, trunc_apply]
  simp

theorem norm_trunc_apply_le (K : Finset G) (a : Ell1 G R) (g : G) : ‖trunc K a g‖ ≤ ‖a g‖ := by
  classical
  rw [trunc_apply]
  split_ifs <;> simp

theorem norm_trunc_le (K : Finset G) (a : Ell1 G R) : ‖trunc K a‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum, norm_eq_tsum]
  exact (trunc K a).summable_norm.tsum_le_tsum (norm_trunc_apply_le K a) a.summable_norm

theorem continuous_trunc (K : Finset G) : Continuous (trunc K : Ell1 G R →+ Ell1 G R) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using norm_trunc_le K a

theorem norm_sub_trunc_apply_anti {K L : Finset G} (h : K ⊆ L) (a : Ell1 G R) (g : G) :
    ‖(a - trunc L a) g‖ ≤ ‖(a - trunc K a) g‖ := by
  by_cases hg : g ∈ L
  · simp [trunc_apply_of_mem hg]
  · simp [trunc_apply_of_notMem hg, trunc_apply_of_notMem fun h' => hg (h h')]

theorem norm_sub_trunc_anti {K L : Finset G} (h : K ⊆ L) (a : Ell1 G R) :
    ‖a - trunc L a‖ ≤ ‖a - trunc K a‖ := by
  rw [norm_eq_tsum, norm_eq_tsum]
  exact (a - trunc L a).summable_norm.tsum_le_tsum (norm_sub_trunc_apply_anti h a)
    (a - trunc K a).summable_norm

theorem tendsto_trunc (a : Ell1 G R) :
    Filter.Tendsto (fun K => trunc K a) Filter.atTop (nhds a) := by
  classical
  simp only [trunc_eq_sum]
  exact a.hasSum_single

theorem tendsto_norm_sub_trunc (a : Ell1 G R) :
    Filter.Tendsto (fun K => ‖a - trunc K a‖) Filter.atTop (nhds 0) := by
  simpa using (tendsto_const_nhds (x := a).sub a.tendsto_trunc).norm

/-- On a compact set of elements, truncation converges uniformly. -/
theorem exists_trunc_uniform {S : Set (Ell1 G R)} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Finset G, ∀ L, K ⊆ L → ∀ a ∈ S, ‖a - trunc L a‖ < ε := by
  classical
  have h1 : ∀ a : Ell1 G R, ∃ K : Finset G, ‖a - trunc K a‖ < ε := fun a =>
    ((a.tendsto_norm_sub_trunc.eventually (gt_mem_nhds hε)).exists)
  choose K hK using h1
  obtain ⟨t, -, ht⟩ := hS.elim_nhds_subcover (fun a => {b | ‖b - trunc (K a) b‖ < ε}) fun a _ =>
    (isOpen_lt ((continuous_id.sub (continuous_trunc (K a))).norm) continuous_const).mem_nhds (hK a)
  refine ⟨t.biUnion K, fun L hL a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.1 (ht ha)
  exact (norm_sub_trunc_anti ((Finset.subset_biUnion_of_mem K hb).trans hL) a).trans_lt hab

/-- Truncation of a continuous family over a compact space converges uniformly. -/
theorem exists_trunc_uniform_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → Ell1 G R} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Finset G, ∀ L, K ⊆ L → ∀ x, ‖f x - trunc L (f x)‖ < ε := by
  obtain ⟨K, hK⟩ := exists_trunc_uniform (isCompact_range hf) hε
  exact ⟨K, fun L hL x => hK L hL _ ⟨x, rfl⟩⟩

theorem tendstoUniformly_trunc {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → Ell1 G R} (hf : Continuous f) :
    TendstoUniformly (fun (K : Finset G) x => trunc K (f x)) f Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_trunc_uniform_of_continuous hf hε
  filter_upwards [Filter.eventually_ge_atTop K] with L hL x
  rw [dist_eq_norm]
  exact hK L hL x

end Trunc

/-! ### Matrices over `ℓ¹(G; R)` -/

section Matrix

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

theorem matrix_row_sum_le (M : Matrix ι ι R) (i : ι) : ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  have h : ∑ j, ‖M i j‖₊ ≤ ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 h

theorem matrix_norm_entry_le (M : Matrix ι ι R) (i j : ι) : ‖M i j‖ ≤ ‖M‖ :=
  (Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (matrix_row_sum_le M i)

theorem matrix_norm_le {M : Matrix ι ι R} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ∑ j, ‖M i j‖ ≤ C) :
    ‖M‖ ≤ C := by
  lift C to ℝ≥0 using hC
  have h' : ‖M‖₊ ≤ C := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => NNReal.coe_le_coe.1 ?_
    simpa only [NNReal.coe_sum, coe_nnnorm] using h i
  simpa only [coe_nnnorm] using NNReal.coe_le_coe.2 h'

theorem matrix_norm_le_sum (M : Matrix ι ι R) : ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ :=
  matrix_norm_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i =>
    Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

variable [DecidableEq ι]

/-- Matrices over a complete normed ring are complete for the `ℓ^∞` operator norm. -/
instance matrixCompleteSpace [CompleteSpace R] :
    @CompleteSpace (Matrix ι ι R) (@PseudoMetricSpace.toUniformSpace _
      (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
        Matrix.linftyOpNormedRing))) :=
  inferInstanceAs (@CompleteSpace (Matrix ι ι R) (Matrix.instUniformSpace ι ι R))

/-- A bounded ring homomorphism is bounded on matrices. -/
theorem mapMatrix_bounded {S : Type*} [NormedRing S] (f : R →+* S)
    (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖) :
    ∃ C : ℝ, ∀ M : Matrix ι ι R, ‖f.mapMatrix M‖ ≤ C * ‖M‖ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|C|, fun M => matrix_norm_le (by positivity) fun i => ?_⟩
  calc ∑ j, ‖f.mapMatrix M i j‖ ≤ ∑ j, |C| * ‖M i j‖ := Finset.sum_le_sum fun j _ =>
        (hC (M i j)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    _ = |C| * ∑ j, ‖M i j‖ := by rw [Finset.mul_sum]
    _ ≤ |C| * ‖M‖ := mul_le_mul_of_nonneg_left (matrix_row_sum_le M i) (abs_nonneg C)

/-- The corner inclusion `R → Mₙ(R)` at the diagonal entry `i`. It does not preserve `1`. -/
def cornerHom (R : Type*) [NormedRing R] (i : ι) : R →ₙ+* Matrix ι ι R where
  toFun r := Matrix.single i i r
  map_zero' := Matrix.single_zero i i
  map_add' r s := Matrix.single_add i i r s
  map_mul' r s := by simp

theorem cornerHom_apply (i : ι) (r : R) : cornerHom R i r = Matrix.single i i r := rfl

theorem norm_cornerHom_le (i : ι) (r : R) : ‖cornerHom R i r‖ ≤ 1 * ‖r‖ := by
  rw [one_mul]
  refine matrix_norm_le (norm_nonneg r) fun k => ?_
  rw [Finset.sum_eq_single i]
  · rw [cornerHom_apply, Matrix.single_apply]
    split_ifs <;> simp
  · intro j _ hj
    rw [cornerHom_apply, Matrix.single_apply, ite_eq_right, norm_zero]
    exact fun h => hj h.2.symm
  · simp

theorem cornerHom_bounded (i : ι) : ∃ C : ℝ, ∀ r : R, ‖cornerHom R i r‖ ≤ C * ‖r‖ :=
  ⟨1, norm_cornerHom_le i⟩

variable [Group G] [CompleteSpace R]

/-- Matrices over `ℓ¹(G; R)` are the same as `ℓ¹` functions with values in matrices. -/
def matrixEquiv (G R ι : Type*) [Group G] [NormedRing R] [CompleteSpace R] [Fintype ι]
    [DecidableEq ι] : Matrix ι ι (Ell1 G R) ≃+* Ell1 G (Matrix ι ι R) where
  toFun A := mk (fun g => Matrix.of fun i j => A i j g) (by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => matrix_norm_le_sum _) ?_
    exact summable_sum fun i _ => summable_sum fun j _ => (A i j).summable_norm)
  invFun a := Matrix.of fun i j => mk (fun g => a g i j)
    (a.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun g => matrix_norm_entry_le _ i j)
  left_inv A := rfl
  right_inv a := rfl
  map_add' A B := rfl
  map_mul' A B := by
    ext g i j
    change ((A * B) i j) g = (∑' h, (Matrix.of fun i j => A i j h) *
      (Matrix.of fun i j => B i j (h⁻¹ * g)) : Matrix ι ι R) i j
    rw [Matrix.mul_apply, coe_sum]
    have hS : Summable fun h => (Matrix.of fun i j => A i j h : Matrix ι ι R) *
        (Matrix.of fun i j => B i j (h⁻¹ * g)) := by
      refine Summable.of_norm_bounded (g := fun h => ∑ i, ∑ j, ∑ k, ‖A i k h * B k j (h⁻¹ * g)‖)
        (summable_sum fun i _ => summable_sum fun j _ => summable_sum fun k _ =>
          summable_norm_mul_conv (A i k) (B k j) g) fun h => ?_
      refine (matrix_norm_le_sum _).trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
      rw [Matrix.mul_apply]
      exact norm_sum_le _ _
    have hE : Continuous fun M : Matrix ι ι R => M i j :=
      AddMonoidHomClass.continuous_of_bound (Matrix.entryAddMonoidHom R i j) 1 fun M => by
        simpa using matrix_norm_entry_le M i j
    have hT := (hS.hasSum.map (Matrix.entryAddMonoidHom R i j) hE).tsum_eq
    refine Eq.trans ?_ hT
    simp only [Function.comp_def, Matrix.entryAddMonoidHom_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [Summable.tsum_finsetSum fun k _ => summable_mul_conv (A i k) (B k j) g]
    rfl

@[simp] theorem matrixEquiv_apply (A : Matrix ι ι (Ell1 G R)) (g : G) (i j : ι) :
    matrixEquiv G R ι A g i j = A i j g := rfl

@[simp] theorem matrixEquiv_symm_apply (a : Ell1 G (Matrix ι ι R)) (i j : ι) (g : G) :
    (matrixEquiv G R ι).symm a i j g = a g i j := rfl

theorem norm_matrixEquiv_le (A : Matrix ι ι (Ell1 G R)) :
    ‖matrixEquiv G R ι A‖ ≤ Fintype.card ι * ‖A‖ := by
  have hS : ∀ i, Summable fun g => ∑ j, ‖A i j g‖ := fun i =>
    summable_sum fun j _ => (A i j).summable_norm
  rw [norm_eq_tsum]
  calc ∑' g, ‖matrixEquiv G R ι A g‖ ≤ ∑' g, ∑ i, ∑ j, ‖A i j g‖ :=
        (matrixEquiv G R ι A).summable_norm.tsum_le_tsum (fun g => matrix_norm_le_sum _)
          (summable_sum fun i _ => hS i)
    _ = ∑ i, ∑ j, ‖A i j‖ := by
        rw [Summable.tsum_finsetSum fun i _ => hS i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Summable.tsum_finsetSum fun j _ => (A i j).summable_norm]
        exact Finset.sum_congr rfl fun j _ => (norm_eq_tsum _).symm
    _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ => matrix_row_sum_le A i
    _ = Fintype.card ι * ‖A‖ := by simp

theorem norm_matrixEquiv_symm_le (a : Ell1 G (Matrix ι ι R)) :
    ‖(matrixEquiv G R ι).symm a‖ ≤ ‖a‖ := by
  refine matrix_norm_le (norm_nonneg a) fun i => ?_
  have hS : ∀ j, Summable fun g => ‖a g i j‖ := fun j =>
    a.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun g => matrix_norm_entry_le _ i j
  calc ∑ j, ‖(matrixEquiv G R ι).symm a i j‖ = ∑ j, ∑' g, ‖a g i j‖ :=
        Finset.sum_congr rfl fun j _ => norm_eq_tsum _
    _ = ∑' g, ∑ j, ‖a g i j‖ := (Summable.tsum_finsetSum fun j _ => hS j).symm
    _ ≤ ∑' g, ‖a g‖ := (summable_sum fun j _ => hS j).tsum_le_tsum
        (fun g => matrix_row_sum_le _ i) a.summable_norm
    _ = ‖a‖ := (norm_eq_tsum a).symm

theorem continuous_matrixEquiv : Continuous (matrixEquiv G R ι) :=
  AddMonoidHomClass.continuous_of_bound _ _ norm_matrixEquiv_le

theorem continuous_matrixEquiv_symm : Continuous (matrixEquiv G R ι).symm :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using norm_matrixEquiv_symm_le a

/-- `matrixEquiv` as a homeomorphism. -/
def matrixHomeomorph (G R ι : Type*) [Group G] [NormedRing R] [CompleteSpace R] [Fintype ι]
    [DecidableEq ι] : Matrix ι ι (Ell1 G R) ≃ₜ Ell1 G (Matrix ι ι R) where
  toEquiv := (matrixEquiv G R ι).toEquiv
  continuous_toFun := continuous_matrixEquiv
  continuous_invFun := continuous_matrixEquiv_symm

@[simp] theorem matrixEquiv_single [DecidableEq G] (g : G) (M : Matrix ι ι R) :
    matrixEquiv G R ι (Matrix.of fun i j => single g (M i j)) = single g M := by
  ext h i j
  rw [matrixEquiv_apply, single_apply]
  by_cases hh : h = g <;> simp [hh]

@[simp] theorem matrixEquiv_symm_single [DecidableEq G] (g : G) (M : Matrix ι ι R) :
    (matrixEquiv G R ι).symm (single g M) = Matrix.of fun i j => single g (M i j) := by
  rw [RingEquiv.symm_apply_eq, matrixEquiv_single]

theorem matrixEquiv_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (c : 𝕜)
    (A : Matrix ι ι (Ell1 G R)) :
    matrixEquiv G R ι (c • A) = c • matrixEquiv G R ι A := rfl

/-- `matrixEquiv` is natural in the coefficients. -/
theorem matrixEquiv_map {S : Type*} [NormedRing S] [CompleteSpace S] (f : R →+* S)
    (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖) (A : Matrix ι ι (Ell1 G R)) :
    matrixEquiv G S ι ((map G f hf).mapMatrix A) =
      map G f.mapMatrix (mapMatrix_bounded f hf) (matrixEquiv G R ι A) := rfl

/-- `matrixEquiv` is natural in the group. -/
theorem matrixEquiv_mapDomain {H : Type*} [Group H] (f : H →* G) (hf : Function.Injective f)
    (A : Matrix ι ι (Ell1 H R)) :
    matrixEquiv G R ι ((mapDomain R f hf).mapMatrix A) =
      mapDomain (Matrix ι ι R) f hf (matrixEquiv H R ι A) := by
  ext g i j
  rw [matrixEquiv_apply]
  by_cases hg : g ∈ f.range
  · obtain ⟨k, rfl⟩ := hg; simp
  · rw [mapDomain_apply_of_notMem f hf _ hg]
    exact mapDomain_apply_of_notMem f hf _ hg

end Matrix

/-! ### Weights -/

section Weight

/-- A weight on a group: a submultiplicative function with values in `[1, ∞)`. -/
structure IsWeight [Group G] (w : G → ℝ) : Prop where
  one_le : ∀ g, 1 ≤ w g
  mul_le : ∀ g h, w (g * h) ≤ w g * w h

theorem IsWeight.nonneg [Group G] {w : G → ℝ} (hw : IsWeight w) : 0 ≤ w := fun g =>
  zero_le_one.trans (hw.one_le g)

/-- `a` has finite weighted norm. -/
def WSummable (w : G → ℝ) (a : Ell1 G R) : Prop := Summable fun g => w g * ‖a g‖

/-- The weighted norm (`0` if the defining series diverges). -/
def wnorm (w : G → ℝ) (a : Ell1 G R) : ℝ := ∑' g, w g * ‖a g‖

variable {w : G → ℝ} {a b : Ell1 G R}

theorem wnorm_nonneg (hw : 0 ≤ w) (a : Ell1 G R) : 0 ≤ wnorm w a :=
  tsum_nonneg fun g => mul_nonneg (hw g) (norm_nonneg _)

theorem wsummable_one (a : Ell1 G R) : WSummable (fun _ => 1) a := by
  simpa [WSummable] using a.summable_norm

theorem wnorm_one_weight (a : Ell1 G R) : wnorm (fun _ => 1) a = ‖a‖ := by
  simp [wnorm, norm_eq_tsum]

theorem norm_le_wnorm (hw : ∀ g, 1 ≤ w g) (ha : WSummable w a) : ‖a‖ ≤ wnorm w a := by
  rw [norm_eq_tsum]
  exact a.summable_norm.tsum_le_tsum
    (fun g => le_mul_of_one_le_left (norm_nonneg _) (hw g)) ha

theorem mul_norm_apply_le_wnorm (hw : 0 ≤ w) (ha : WSummable w a) (g : G) :
    w g * ‖a g‖ ≤ wnorm w a :=
  ha.le_tsum g fun h _ => mul_nonneg (hw h) (norm_nonneg _)

theorem WSummable.of_norm_le (hw : 0 ≤ w) (ha : WSummable w a) {S : Type*} [NormedRing S]
    {b : Ell1 G S} (h : ∀ g, ‖b g‖ ≤ ‖a g‖) : WSummable w b :=
  Summable.of_nonneg_of_le (fun g => mul_nonneg (hw g) (norm_nonneg _))
    (fun g => mul_le_mul_of_nonneg_left (h g) (hw g)) ha

theorem wnorm_le_of_norm_le (hw : 0 ≤ w) (ha : WSummable w a) {S : Type*} [NormedRing S]
    {b : Ell1 G S} (h : ∀ g, ‖b g‖ ≤ ‖a g‖) : wnorm w b ≤ wnorm w a :=
  (ha.of_norm_le hw h).tsum_le_tsum (fun g => mul_le_mul_of_nonneg_left (h g) (hw g)) ha

/-- A finitely supported element has finite weighted norm for every weight. -/
theorem wsummable_of_finite_support (w : G → ℝ) (ha : (Function.support a).Finite) :
    WSummable w a :=
  summable_of_hasFiniteSupport (ha.subset fun g hg => by
    contrapose! hg
    simp only [Function.notMem_support] at hg ⊢
    simp [hg])

theorem wsummable_of_support_subset (w : G → ℝ) (K : Finset G) (h : ∀ g ∉ K, a g = 0) :
    WSummable w a :=
  wsummable_of_finite_support w (K.finite_toSet.subset fun g hg => by
    by_contra hK
    exact hg (h g hK))

@[simp] theorem wsummable_zero (w : G → ℝ) : WSummable w (0 : Ell1 G R) :=
  wsummable_of_support_subset w ∅ fun _ _ => rfl

@[simp] theorem wnorm_zero (w : G → ℝ) : wnorm w (0 : Ell1 G R) = 0 := by simp [wnorm]

theorem wsummable_single [DecidableEq G] (w : G → ℝ) (g : G) (r : R) : WSummable w (single g r) :=
  wsummable_of_support_subset w {g} fun h hh => by simp_all

@[simp] theorem wnorm_single [DecidableEq G] (w : G → ℝ) (g : G) (r : R) :
    wnorm w (single g r) = w g * ‖r‖ := by
  rw [wnorm, tsum_eq_single g fun h hh => by simp [hh]]
  simp

theorem wsummable_trunc (w : G → ℝ) (K : Finset G) (a : Ell1 G R) : WSummable w (trunc K a) :=
  wsummable_of_support_subset w K fun _ hg => trunc_apply_of_notMem hg a

theorem WSummable.add (hw : 0 ≤ w) (ha : WSummable w a) (hb : WSummable w b) :
    WSummable w (a + b) :=
  Summable.of_nonneg_of_le (fun g => mul_nonneg (hw g) (norm_nonneg _))
    (fun g => (mul_le_mul_of_nonneg_left (norm_add_le (a g) (b g)) (hw g)).trans_eq (mul_add _ _ _))
    (Summable.add ha hb)

theorem wnorm_add_le (hw : 0 ≤ w) (ha : WSummable w a) (hb : WSummable w b) :
    wnorm w (a + b) ≤ wnorm w a + wnorm w b := by
  rw [wnorm, wnorm, wnorm, ← Summable.tsum_add ha hb]
  exact (ha.add hw hb).tsum_le_tsum
    (fun g => (mul_le_mul_of_nonneg_left (norm_add_le (a g) (b g)) (hw g)).trans_eq (mul_add _ _ _))
    (Summable.add ha hb)

theorem WSummable.neg (ha : WSummable w a) : WSummable w (-a) := by
  simpa [WSummable] using ha

@[simp] theorem wnorm_neg (w : G → ℝ) (a : Ell1 G R) : wnorm w (-a) = wnorm w a := by simp [wnorm]

theorem WSummable.sub (hw : 0 ≤ w) (ha : WSummable w a) (hb : WSummable w b) :
    WSummable w (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hw hb.neg

theorem wnorm_sub_le (hw : 0 ≤ w) (ha : WSummable w a) (hb : WSummable w b) :
    wnorm w (a - b) ≤ wnorm w a + wnorm w b := by
  rw [sub_eq_add_neg, ← wnorm_neg w b]; exact wnorm_add_le hw ha hb.neg

theorem WSummable.smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (c : 𝕜)
    (ha : WSummable w a) : WSummable w (c • a) := by
  refine (Summable.mul_left ‖c‖ ha).congr fun g => ?_
  rw [smul_apply, norm_smul]; ring

theorem wnorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (w : G → ℝ) (c : 𝕜)
    (a : Ell1 G R) : wnorm w (c • a) = ‖c‖ * wnorm w a := by
  rw [wnorm, wnorm, ← tsum_mul_left]
  refine tsum_congr fun g => ?_
  rw [smul_apply, norm_smul]; ring

theorem WSummable.sum {ι : Type*} (hw : 0 ≤ w) (s : Finset ι) {f : ι → Ell1 G R}
    (h : ∀ i ∈ s, WSummable w (f i)) : WSummable w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hw
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem wnorm_sum_le {ι : Type*} (hw : 0 ≤ w) (s : Finset ι) {f : ι → Ell1 G R}
    (h : ∀ i ∈ s, WSummable w (f i)) : wnorm w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wnorm w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, WSummable w (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (wnorm_add_le hw (h i (Finset.mem_insert_self i s)) (WSummable.sum hw s h')).trans
      (by gcongr; exact ih h')

section Map

variable {S : Type*} [NormedRing S] (f : R →+ S) (hf : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C * ‖r‖)

theorem WSummable.mapAdd (hw : 0 ≤ w) (ha : WSummable w a) : WSummable w (mapAdd G f hf a) := by
  obtain ⟨C, hC⟩ := id hf
  refine Summable.of_nonneg_of_le (fun g => mul_nonneg (hw g) (norm_nonneg _)) (fun g => ?_)
    (Summable.mul_left C ha)
  exact (mul_le_mul_of_nonneg_left (hC (a g)) (hw g)).trans_eq (mul_left_comm _ _ _)

theorem wnorm_mapAdd_le (hw : 0 ≤ w) {C : ℝ} (hC : ∀ r, ‖f r‖ ≤ C * ‖r‖) (ha : WSummable w a) :
    wnorm w (Ell1.mapAdd G f hf a) ≤ C * wnorm w a := by
  rw [wnorm, wnorm, ← tsum_mul_left]
  exact (ha.mapAdd f hf hw).tsum_le_tsum
    (fun g => (mul_le_mul_of_nonneg_left (hC (a g)) (hw g)).trans_eq (mul_left_comm _ _ _))
    (Summable.mul_left C ha)

end Map

theorem wnorm_sub_trunc_anti (hw : 0 ≤ w) (ha : WSummable w a) {K L : Finset G} (h : K ⊆ L) :
    wnorm w (a - trunc L a) ≤ wnorm w (a - trunc K a) :=
  wnorm_le_of_norm_le hw (ha.sub hw (wsummable_trunc w K a)) (norm_sub_trunc_apply_anti h a)

/-- Truncations converge in the weighted norm. -/
theorem tendsto_wnorm_sub_trunc (ha : WSummable w a) :
    Filter.Tendsto (fun K => wnorm w (a - trunc K a)) Filter.atTop (nhds 0) := by
  classical
  have h1 : ∀ K : Finset G, wnorm w (a - trunc K a) = wnorm w a - ∑ g ∈ K, w g * ‖a g‖ := by
    intro K
    have h2 : HasSum (fun g => if g ∈ K then w g * ‖a g‖ else 0) (∑ g ∈ K, w g * ‖a g‖) := by
      have e : ∑ g ∈ K, (if g ∈ K then w g * ‖a g‖ else 0) = ∑ g ∈ K, w g * ‖a g‖ :=
        Finset.sum_congr rfl fun g hg => ite_eq_left hg
      rw [← e]
      exact hasSum_sum_of_ne_finset_zero fun g hg => ite_eq_right hg
    change ∑' g, w g * ‖(a - trunc K a) g‖ = _
    refine (tsum_congr fun g => ?_).trans ((Summable.hasSum ha).sub h2).tsum_eq
    rw [sub_apply, trunc_apply]
    split_ifs <;> simp
  simp only [h1]
  simpa [wnorm] using (tendsto_const_nhds (x := wnorm w a)).sub (Summable.hasSum ha)

variable [Group G] [CompleteSpace R]

omit [CompleteSpace R] in
theorem mul_norm_conv_le (hw : IsWeight w) (ha : WSummable w a) (hb : WSummable w b) (g : G) :
    w g * ‖(a * b) g‖ ≤ ∑' h, (w h * ‖a h‖) * (w (h⁻¹ * g) * ‖b (h⁻¹ * g)‖) := by
  refine (mul_le_mul_of_nonneg_left (norm_conv_le a b g) (hw.nonneg g)).trans ?_
  rw [← tsum_mul_left]
  refine ((summable_norm_conv a b g).mul_left (w g)).tsum_le_tsum (fun h => ?_)
    (summable_conv_left (u := fun g => w g * ‖a g‖) (v := fun g => w g * ‖b g‖) ha hb
      (fun g => mul_nonneg (hw.nonneg g) (norm_nonneg _))
      (fun g => mul_nonneg (hw.nonneg g) (norm_nonneg _)) g)
  have h1 : w g ≤ w h * w (h⁻¹ * g) := by simpa using hw.mul_le h (h⁻¹ * g)
  calc w g * (‖a h‖ * ‖b (h⁻¹ * g)‖) ≤ (w h * w (h⁻¹ * g)) * (‖a h‖ * ‖b (h⁻¹ * g)‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (w h * ‖a h‖) * (w (h⁻¹ * g) * ‖b (h⁻¹ * g)‖) := by ring

omit [CompleteSpace R] in
theorem summable_wconv (hw : IsWeight w) (ha : WSummable w a) (hb : WSummable w b) :
    Summable fun g => ∑' h, (w h * ‖a h‖) * (w (h⁻¹ * g) * ‖b (h⁻¹ * g)‖) :=
  summable_conv (u := fun g => w g * ‖a g‖) (v := fun g => w g * ‖b g‖) ha hb
    (fun g => mul_nonneg (hw.nonneg g) (norm_nonneg _))
    (fun g => mul_nonneg (hw.nonneg g) (norm_nonneg _))

omit [CompleteSpace R] in
theorem WSummable.mul (hw : IsWeight w) (ha : WSummable w a) (hb : WSummable w b) :
    WSummable w (a * b) :=
  (summable_wconv hw ha hb).of_nonneg_of_le (fun g => mul_nonneg (hw.nonneg g) (norm_nonneg _))
    (mul_norm_conv_le hw ha hb)

omit [CompleteSpace R] in
/-- The weighted norm is submultiplicative. -/
theorem wnorm_mul_le (hw : IsWeight w) (ha : WSummable w a) (hb : WSummable w b) :
    wnorm w (a * b) ≤ wnorm w a * wnorm w b := by
  rw [wnorm, wnorm, wnorm, ← tsum_conv (u := fun g => w g * ‖a g‖) (v := fun g => w g * ‖b g‖)
    ha hb (fun g => mul_nonneg (hw.nonneg g) (norm_nonneg _))
    (fun g => mul_nonneg (hw.nonneg g) (norm_nonneg _))]
  exact (ha.mul hw hb).tsum_le_tsum (mul_norm_conv_le hw ha hb) (summable_wconv hw ha hb)

omit [CompleteSpace R] in
theorem wsummable_one_elt (w : G → ℝ) : WSummable w (1 : Ell1 G R) := by
  classical
  rw [one_def]; exact wsummable_single w 1 1

omit [CompleteSpace R] in
theorem wnorm_one_elt (w : G → ℝ) : wnorm w (1 : Ell1 G R) = w 1 * ‖(1 : R)‖ := by
  classical
  rw [one_def, wnorm_single]

/-- The elements of finite weighted norm form a subring. -/
def wSubring (R : Type*) [NormedRing R] [CompleteSpace R] (w : G → ℝ) (hw : IsWeight w) :
    Subring (Ell1 G R) where
  carrier := {a | WSummable w a}
  mul_mem' ha hb := ha.mul hw hb
  one_mem' := wsummable_one_elt w
  add_mem' ha hb := ha.add hw.nonneg hb
  zero_mem' := wsummable_zero w
  neg_mem' ha := ha.neg

@[simp] theorem mem_wSubring (hw : IsWeight w) : a ∈ wSubring R w hw ↔ WSummable w a := Iff.rfl

theorem WSummable.pow (hw : IsWeight w) (ha : WSummable w a) (n : ℕ) : WSummable w (a ^ n) :=
  (wSubring R w hw).pow_mem ha n

theorem wnorm_pow_le (hw : IsWeight w) (ha : WSummable w a) (n : ℕ) :
    wnorm w (a ^ (n + 1)) ≤ wnorm w a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ (wnorm w a)]
    exact (wnorm_mul_le hw (ha.pow hw _) ha).trans
      (mul_le_mul_of_nonneg_right ih (wnorm_nonneg hw.nonneg a))

open scoped Matrix.Norms.Operator in
theorem wsummable_matrixEquiv_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (hw : 0 ≤ w)
    (A : Matrix ι ι (Ell1 G R)) :
    WSummable w (matrixEquiv G R ι A) ↔ ∀ i j, WSummable w (A i j) := by
  refine ⟨fun h i j => h.of_norm_le hw fun g => matrix_norm_entry_le (matrixEquiv G R ι A g) i j,
    fun h => ?_⟩
  refine Summable.of_nonneg_of_le (fun g => mul_nonneg (hw g) (norm_nonneg _))
    (fun g => mul_le_mul_of_nonneg_left (matrix_norm_le_sum _) (hw g)) ?_
  simp only [Finset.mul_sum]
  exact summable_sum fun i _ => summable_sum fun j _ => h i j

end Weight

end Ell1
end Bost
