module

public import Bost.Analytic.StandardKasparovProduct

@[expose] public section

noncomputable section
open OAI.LittleFinitistic

namespace Bost.Analytic

variable {𝕜 G B C : Type*} [RCLike 𝕜] [Group G]
  [NormedRing B] [NormedAlgebra 𝕜 B] [StarRing B] [CStarRing B] [CompleteSpace B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]

namespace HilbertModule

variable (M : HilbertModule 𝕜 B)

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem right_one (x : M.V) : M.right 1 x = x := by
  apply M.eq_of_inner_eq
  intro y
  rw [M.inner_right, mul_one]

@[instance_reducible] def rightCoefficientModule : Module Bᵐᵒᵖ M.V where
  smul b x := M.right b.unop x
  one_smul := M.right_one
  mul_smul a b x := M.right_mul b.unop a.unop x
  smul_zero b := map_zero (M.right b.unop)
  smul_add b x y := map_add (M.right b.unop) x y
  add_smul a b x := by change M.right (a.unop + b.unop) x = _; rw [map_add]; rfl
  zero_smul x := by change M.right 0 x = 0; rw [map_zero]; rfl

section Gram

variable {ι : Type*} (s : Finset ι)

private def innerAddLeft (y : M.V) : M.V →+ B where
  toFun x := M.inner x y
  map_add' x z := M.inner_add_left x z y
  map_zero' := M.inner_zero_left y

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem gram_quadratic_form (x : ι → M.V) (b : ι → B) :
    (∑ i ∈ s, ∑ j ∈ s, star (b i) * M.inner (x i) (x j) * b j) =
      M.inner (∑ i ∈ s, M.right (b i) (x i)) (∑ j ∈ s, M.right (b j) (x j)) := by
  rw [show M.inner (∑ i ∈ s, M.right (b i) (x i)) (∑ j ∈ s, M.right (b j) (x j)) = _ from
    map_sum (M.innerAddLeft (∑ j ∈ s, M.right (b j) (x j))) _ _]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j ∈ s, _) = M.inner (M.right (b i) (x i)) (∑ j ∈ s, M.right (b j) (x j))
  rw [show M.inner (M.right (b i) (x i)) (∑ j ∈ s, M.right (b j) (x j)) = _ from
    map_sum (M.innerLinear (M.right (b i) (x i))) _ _]
  apply Finset.sum_congr rfl
  intro j _
  change _ = M.inner (M.right (b i) (x i)) (M.right (b j) (x j))
  rw [M.inner_right, M.inner_right_left]

end Gram
end HilbertModule

namespace KasparovCycle

variable {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C} (c : KasparovCycle β γ)
  (hunit : c.representation 1 = 1) (M : HilbertModule 𝕜 B)

abbrev balancedTensor :=
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  BalancedTensor.Tensor 𝕜 B M.V c.E.hilbert.V

def internalTmul (x : M.V) (y : c.E.hilbert.V) : c.balancedTensor hunit M :=
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V x y

def internalPairingOn (x : M.V) (y : c.E.hilbert.V) : c.balancedTensor hunit M →ₗ[𝕜] C := by
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  let f : M.V →ₗ[𝕜] c.E.hilbert.V →ₗ[𝕜] C :=
    { toFun := fun x' => (c.E.hilbert.innerLinear y).comp (c.representation (M.inner x x')).toLinearMap
      map_add' x' x'' := by
        ext y'
        change c.E.hilbert.inner y (c.representation (M.inner x (x' + x'')) y') = _
        rw [M.inner_add, map_add]
        exact c.E.hilbert.inner_add y _ _
      map_smul' r x' := by
        ext y'
        change c.E.hilbert.inner y (c.representation (M.inner x (r • x')) y') = _
        rw [M.inner_smul, map_smul]
        exact c.E.hilbert.inner_smul r y _ }
  exact BalancedTensor.lift f fun b x' y' => by
    change c.E.hilbert.inner y (c.representation (M.inner x (M.right b x')) y') =
      c.E.hilbert.inner y (c.representation (M.inner x x') (c.representation b y'))
    rw [M.inner_right, map_mul]
    rfl

omit [CompleteSpace B] [StarModule 𝕜 B] in
@[simp] theorem internalPairingOn_tmul (x x' : M.V) (y y' : c.E.hilbert.V) :
    c.internalPairingOn hunit M x y (c.internalTmul hunit M x' y') =
      c.E.hilbert.inner y (c.representation (M.inner x x') y') := rfl

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem internalPairingOn_star (x x' : M.V) (y y' : c.E.hilbert.V) :
    star (c.internalPairingOn hunit M x y (c.internalTmul hunit M x' y')) =
      c.internalPairingOn hunit M x' y' (c.internalTmul hunit M x y) := by
  rw [internalPairingOn_tmul, internalPairingOn_tmul, c.E.hilbert.inner_star,
    c.representation_star (M.inner x x'), M.inner_star]

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem internalPairingOn_balance (b : B) (x : M.V) (y : c.E.hilbert.V) :
    c.internalPairingOn hunit M (M.right b x) y = c.internalPairingOn hunit M x (c.representation b y) := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro x' y'
  change c.E.hilbert.inner y (c.representation (M.inner (M.right b x) x') y') =
    c.E.hilbert.inner (c.representation b y) (c.representation (M.inner x x') y')
  rw [M.inner_right_left, c.representation_star b, map_mul]
  rfl

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem internalPairingOn_add_module (x x' : M.V) (y : c.E.hilbert.V) :
    c.internalPairingOn hunit M (x + x') y =
      c.internalPairingOn hunit M x y + c.internalPairingOn hunit M x' y := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro z w
  change c.E.hilbert.inner y (c.representation (M.inner (x + x') z) w) =
    c.E.hilbert.inner y (c.representation (M.inner x z) w) +
      c.E.hilbert.inner y (c.representation (M.inner x' z) w)
  rw [M.inner_add_left, map_add]
  exact c.E.hilbert.inner_add y _ _

omit [CompleteSpace B] in
theorem internalPairingOn_smul_module (r : 𝕜) (x : M.V) (y : c.E.hilbert.V) :
    c.internalPairingOn hunit M (r • x) y = star r • c.internalPairingOn hunit M x y := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro z w
  change c.E.hilbert.inner y (c.representation (M.inner (r • x) z) w) =
    star r • c.E.hilbert.inner y (c.representation (M.inner x z) w)
  rw [M.inner_smul_left, map_smul]
  exact c.E.hilbert.inner_smul (star r) y _

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem internalPairingOn_add_cycle (x : M.V) (y y' : c.E.hilbert.V) :
    c.internalPairingOn hunit M x (y + y') =
      c.internalPairingOn hunit M x y + c.internalPairingOn hunit M x y' := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro z w
  exact c.E.hilbert.inner_add_left y y' (c.representation (M.inner x z) w)

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem internalPairingOn_smul_cycle (r : 𝕜) (x : M.V) (y : c.E.hilbert.V) :
    c.internalPairingOn hunit M x (r • y) = star r • c.internalPairingOn hunit M x y := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro z w
  exact c.E.hilbert.inner_smul_left r y (c.representation (M.inner x z) w)

def conjugatePairing (q : c.balancedTensor hunit M) : c.balancedTensor hunit M →ₗ[𝕜] C := by
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  let f : M.V →ₗ[𝕜] c.E.hilbert.V →ₗ[𝕜] C :=
    { toFun := fun x =>
        { toFun := fun y => star (c.internalPairingOn hunit M x y q)
          map_add' y y' := by
            simp only [c.internalPairingOn_add_cycle hunit M, LinearMap.add_apply, star_add]
          map_smul' r y := by
            simp only [c.internalPairingOn_smul_cycle hunit M, LinearMap.smul_apply, star_smul,
              star_star, RingHom.id_apply] }
      map_add' x x' := by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, c.internalPairingOn_add_module hunit M,
          LinearMap.add_apply, star_add]
      map_smul' r x := by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, c.internalPairingOn_smul_module hunit M,
          LinearMap.smul_apply, star_smul, star_star, RingHom.id_apply] }
  exact BalancedTensor.lift f fun b x y => by
    change star (c.internalPairingOn hunit M (M.right b x) y q) =
      star (c.internalPairingOn hunit M x (c.representation b y) q)
    rw [c.internalPairingOn_balance]

def internalPairing (p q : c.balancedTensor hunit M) : C :=
  star (c.conjugatePairing hunit M q p)

omit [CompleteSpace B] in
@[simp] theorem internalPairing_tmul_left (x : M.V) (y : c.E.hilbert.V)
    (q : c.balancedTensor hunit M) :
    c.internalPairing hunit M (c.internalTmul hunit M x y) q = c.internalPairingOn hunit M x y q :=
  star_star _

omit [CompleteSpace B] in
theorem internalPairing_add_left (p p' q : c.balancedTensor hunit M) :
    c.internalPairing hunit M (p + p') q =
      c.internalPairing hunit M p q + c.internalPairing hunit M p' q := by
  unfold internalPairing
  rw [map_add, star_add]

omit [CompleteSpace B] in
theorem internalPairing_smul_left (r : 𝕜) (p q : c.balancedTensor hunit M) :
    c.internalPairing hunit M (r • p) q = star r • c.internalPairing hunit M p q := by
  unfold internalPairing
  rw [map_smul, star_smul]

omit [CompleteSpace B] in
theorem internalPairing_add_right (p q q' : c.balancedTensor hunit M) :
    c.internalPairing hunit M p (q + q') =
      c.internalPairing hunit M p q + c.internalPairing hunit M p q' := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  have h : c.conjugatePairing hunit M (q + q') =
      c.conjugatePairing hunit M q + c.conjugatePairing hunit M q' := by
    apply BalancedTensor.ext
    intro x y
    change star (c.internalPairingOn hunit M x y (q + q')) =
      star (c.internalPairingOn hunit M x y q) + star (c.internalPairingOn hunit M x y q')
    rw [map_add, star_add]
  unfold internalPairing
  rw [h, LinearMap.add_apply, star_add]

omit [CompleteSpace B] in
theorem internalPairing_star (p q : c.balancedTensor hunit M) :
    star (c.internalPairing hunit M p q) = c.internalPairing hunit M q p := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  induction p using BalancedTensor.induction_on with
  | hz =>
    induction q using BalancedTensor.induction_on with
    | hz => simp [internalPairing]
    | ht x y =>
      change star (c.internalPairing hunit M 0 (c.internalTmul hunit M x y)) =
        c.internalPairing hunit M (c.internalTmul hunit M x y) 0
      rw [internalPairing_tmul_left]
      simp [internalPairing]
    | ha a b ha hb =>
      rw [c.internalPairing_add_right, c.internalPairing_add_left, star_add, ha, hb]
  | ht x y =>
    induction q using BalancedTensor.induction_on with
    | hz =>
      change star (c.internalPairing hunit M (c.internalTmul hunit M x y) 0) = _
      rw [internalPairing_tmul_left]
      simp [internalPairing]
    | ht x' y' =>
      change star (c.internalPairing hunit M (c.internalTmul hunit M x y)
        (c.internalTmul hunit M x' y')) =
        c.internalPairing hunit M (c.internalTmul hunit M x' y') (c.internalTmul hunit M x y)
      rw [internalPairing_tmul_left, internalPairing_tmul_left]
      exact c.internalPairingOn_star hunit M x x' y y'
    | ha a b ha hb =>
      rw [c.internalPairing_add_right, c.internalPairing_add_left, star_add, ha, hb]
  | ha a b ha hb =>
    rw [c.internalPairing_add_left, c.internalPairing_add_right, star_add, ha, hb]

omit [CompleteSpace B] in
theorem internalPairing_smul_right (r : 𝕜) (p q : c.balancedTensor hunit M) :
    c.internalPairing hunit M p (r • q) = r • c.internalPairing hunit M p q := by
  rw [← c.internalPairing_star hunit M (r • q) p, c.internalPairing_smul_left,
    star_smul, star_star, c.internalPairing_star]

def internalRight (b : C) : c.balancedTensor hunit M →ₗ[𝕜] c.balancedTensor hunit M := by
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  let f := (BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V).compl₂ (c.E.hilbert.right b).toLinearMap
  exact BalancedTensor.lift f fun a x y => by
    change BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V (M.right a x) (c.E.hilbert.right b y) =
      BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V x (c.E.hilbert.right b (c.representation a y))
    rw [← (c.representation_star a).rightLinear y b]
    exact BalancedTensor.balance a x (c.E.hilbert.right b y)

omit [CompleteSpace B] [StarModule 𝕜 B] in
@[simp] theorem internalRight_tmul (b : C) (x : M.V) (y : c.E.hilbert.V) :
    c.internalRight hunit M b (c.internalTmul hunit M x y) =
      c.internalTmul hunit M x (c.E.hilbert.right b y) := rfl

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem internalRight_mul (b d : C) :
    c.internalRight hunit M (b * d) = (c.internalRight hunit M d).comp (c.internalRight hunit M b) := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro x y
  change c.internalTmul hunit M x (c.E.hilbert.right (b * d) y) =
    c.internalTmul hunit M x (c.E.hilbert.right d (c.E.hilbert.right b y))
  rw [c.E.hilbert.right_mul]

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem internalRight_add (b d : C) :
    c.internalRight hunit M (b + d) = c.internalRight hunit M b + c.internalRight hunit M d := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro x y
  change BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V x (c.E.hilbert.right (b + d) y) =
    BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V x (c.E.hilbert.right b y) +
      BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V x (c.E.hilbert.right d y)
  rw [show c.E.hilbert.right (b + d) y = c.E.hilbert.right b y + c.E.hilbert.right d y from
    DFunLike.congr_fun (map_add c.E.hilbert.right b d) y, map_add]

omit [CompleteSpace B] [StarModule 𝕜 B] in
theorem internalRight_smul (r : 𝕜) (b : C) :
    c.internalRight hunit M (r • b) = r • c.internalRight hunit M b := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro x y
  change BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V x (c.E.hilbert.right (r • b) y) =
    r • BalancedTensor.mk 𝕜 B M.V c.E.hilbert.V x (c.E.hilbert.right b y)
  rw [show c.E.hilbert.right (r • b) y = r • c.E.hilbert.right b y from
    DFunLike.congr_fun (map_smul c.E.hilbert.right r b) y, map_smul]

omit [CompleteSpace B] in
theorem internalPairing_right (p q : c.balancedTensor hunit M) (b : C) :
    c.internalPairing hunit M p (c.internalRight hunit M b q) = c.internalPairing hunit M p q * b := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  induction p using BalancedTensor.induction_on with
  | hz => simp [internalPairing]
  | ht x y =>
    induction q using BalancedTensor.induction_on with
    | hz =>
      change c.internalPairing hunit M (c.internalTmul hunit M x y) (c.internalRight hunit M b 0) =
        c.internalPairing hunit M (c.internalTmul hunit M x y) 0 * b
      simp
    | ht x' y' =>
      change c.internalPairing hunit M (c.internalTmul hunit M x y)
        (c.internalRight hunit M b (c.internalTmul hunit M x' y')) =
        c.internalPairing hunit M (c.internalTmul hunit M x y) (c.internalTmul hunit M x' y') * b
      rw [internalRight_tmul, internalPairing_tmul_left, internalPairing_tmul_left,
        internalPairingOn_tmul, internalPairingOn_tmul, (c.representation_star _).rightLinear,
        c.E.hilbert.inner_right]
    | ha a d ha hd =>
      rw [map_add, c.internalPairing_add_right, c.internalPairing_add_right, add_mul, ha, hd]
  | ha a d ha hd =>
    rw [c.internalPairing_add_left, c.internalPairing_add_left, add_mul, ha, hd]

end KasparovCycle
end Bost.Analytic
