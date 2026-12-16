import Mathlib

/-! # The Banach algebra `ℓ¹(G)` -/

/-! ### `Bost/Ell1.lean` -/

noncomputable section
open scoped BigOperators ENNReal NNReal
namespace Bost

/-- Absolutely summable functions `G → R`. -/
def Ell1 (G : Type*) (R : Type*) [NormedRing R] : Type _ := lp (fun _ : G => R) 1

namespace Ell1
variable {G : Type*} {R : Type*} [NormedRing R]

instance : NormedAddCommGroup (Ell1 G R) := inferInstanceAs (NormedAddCommGroup (lp (fun _ : G => R) 1))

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

@[simp] theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (c : 𝕜) (a : Ell1 G R) (g : G) :
    (c • a) g = c • a g := rfl

/-- The function supported at `g` with value `r`. -/
def single [DecidableEq G] (g : G) (r : R) : Ell1 G R :=
  mk (Pi.single g r) (summable_of_ne_finset_zero (s := {g}) (by
    intro b hb; simp only [Finset.mem_singleton] at hb; simp [Pi.single_eq_of_ne hb]))

@[simp] theorem single_apply [DecidableEq G] (g h : G) (r : R) :
    single g r h = if h = g then r else 0 := by
  simp [single, Pi.single_apply]

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → Ell1 G R) (g : G) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem norm_apply_le (a : Ell1 G R) (g : G) : ‖a g‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum]
  exact a.summable_norm.le_tsum g fun _ _ => norm_nonneg _

section Single

variable [DecidableEq G]

theorem single_apply_of_ne {g h : G} (hgh : h ≠ g) (r : R) : single g r h = 0 := by simp [hgh]

end Single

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

end Algebra

end Mul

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

theorem mapDomain_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] (c : 𝕜) (a : Ell1 H R) :
    mapDomain R f hf (c • a) = c • mapDomain R f hf a := by
  ext g
  by_cases hg : g ∈ f.range
  · obtain ⟨k, rfl⟩ := hg; simp
  · simp [mapDomain_apply_of_notMem f hf _ hg]

end

end MapDomain

end Ell1

end Bost

end
