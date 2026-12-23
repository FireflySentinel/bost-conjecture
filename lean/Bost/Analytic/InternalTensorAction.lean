module

public import Bost.Analytic.InternalTensorAmplification

@[expose] public section

noncomputable section
open UniformSpace Completion
open OAI.LittleFinitistic

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
  (hunit : c.representation 1 = 1) (E : EquivariantHilbertModule β)

local notation "M" => E.hilbert
local notation "A" => c.balancedTensor hunit M

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem action_covariance (g : G) (b : B) (y : c.E.hilbert.V) :
    c.representation (β g b) (c.E.act g y) = c.E.act g (c.representation b y) := by
  rw [← c.representation_equivariant, c.E.translateMap_apply,
    ← c.E.act_mul, inv_mul_cancel, c.E.act_one]

def internalAction (g : G) : A →ₗ[ℂ] A := by
  letI := E.hilbert.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  let f := (BalancedTensor.mk ℂ B E.hilbert.V c.E.hilbert.V).compl₁₂
    (E.act g).toLinearEquiv.toLinearMap (c.E.act g).toLinearEquiv.toLinearMap
  exact BalancedTensor.lift f fun b x y => by
    change BalancedTensor.mk ℂ B E.hilbert.V c.E.hilbert.V (E.act g (E.hilbert.right b x)) (c.E.act g y) =
      BalancedTensor.mk ℂ B E.hilbert.V c.E.hilbert.V (E.act g x) (c.E.act g (c.representation b y))
    rw [E.act_right, ← c.action_covariance]
    exact BalancedTensor.balance (β g b) (E.act g x) (c.E.act g y)

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem internalAction_tmul (g : G) (x : E.hilbert.V) (y : c.E.hilbert.V) :
    c.internalAction hunit E g (c.internalTmul hunit M x y) =
      c.internalTmul hunit M (E.act g x) (c.E.act g y) := rfl

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem internalAction_mul (g h : G) :
    c.internalAction hunit E (g * h) = (c.internalAction hunit E g).comp (c.internalAction hunit E h) := by
  let := E.hilbert.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro x y
  change c.internalTmul hunit M (E.act (g * h) x) (c.E.act (g * h) y) =
    c.internalTmul hunit M (E.act g (E.act h x)) (c.E.act g (c.E.act h y))
  rw [E.act_mul, c.E.act_mul]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
@[simp] theorem internalAction_one : c.internalAction hunit E 1 = LinearMap.id := by
  let := E.hilbert.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro x y
  change c.internalTmul hunit M (E.act 1 x) (c.E.act 1 y) = c.internalTmul hunit M x y
  rw [E.act_one, c.E.act_one]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem internalPairing_action (g : G) (p q : A) :
    c.internalPairing hunit M (c.internalAction hunit E g p) (c.internalAction hunit E g q) =
      γ g (c.internalPairing hunit M p q) := by
  let := E.hilbert.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  induction p using BalancedTensor.induction_on with
  | hz => simp [internalPairing]
  | ht x y =>
    induction q using BalancedTensor.induction_on with
    | hz =>
      change c.internalPairing hunit M (c.internalAction hunit E g (c.internalTmul hunit M x y))
        (c.internalAction hunit E g 0) = γ g (c.internalPairing hunit M (c.internalTmul hunit M x y) 0)
      simp
    | ht x' y' =>
      change c.internalPairing hunit M (c.internalAction hunit E g (c.internalTmul hunit M x y))
        (c.internalAction hunit E g (c.internalTmul hunit M x' y')) =
          γ g (c.internalPairing hunit M (c.internalTmul hunit M x y) (c.internalTmul hunit M x' y'))
      simp only [c.internalAction_tmul, c.internalPairing_tmul_left, c.internalPairingOn_tmul, E.act_inner,
        c.action_covariance, c.E.act_inner]
    | ha a b ha hb =>
      rw [map_add, c.internalPairing_add_right, c.internalPairing_add_right, map_add, ha, hb]
  | ha a b ha hb =>
    rw [map_add, c.internalPairing_add_left, c.internalPairing_add_left, map_add, ha, hb]

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
theorem internalAction_right (g : G) (b : C) :
    (c.internalAction hunit E g).comp (c.internalRight hunit M b) =
      (c.internalRight hunit M (γ g b)).comp (c.internalAction hunit E g) := by
  let := E.hilbert.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  apply BalancedTensor.ext
  intro x y
  change c.internalTmul hunit M (E.act g x) (c.E.act g (c.E.hilbert.right b y)) =
    c.internalTmul hunit M (E.act g x) (c.E.hilbert.right (γ g b) (c.E.act g y))
  rw [c.E.act_right]

def separatedAction (g : G) : c.separatedTensor hunit M →ₗ[ℂ] c.separatedTensor hunit M :=
  (c.tensorRadical hunit M).mapQ (c.tensorRadical hunit M) (c.internalAction hunit E g) (fun p hp => by
    change c.internalAction hunit E g p ∈ c.tensorRadical hunit M
    rw [c.mem_tensorRadical] at hp ⊢
    rw [c.internalPairing_action, hp, map_zero])

@[simp] theorem separatedAction_mk (g : G) (p : A) :
    c.separatedAction hunit E g (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (c.internalAction hunit E g p) := rfl

def separatedActionₗᵢ (g : G) :
    c.separatedTensor hunit M →ₗᵢ[ℂ] c.separatedTensor hunit M where
  toLinearMap := c.separatedAction hunit E g
  norm_map' p := Submodule.Quotient.induction_on _ p fun x => by
    change ‖c.separatedAction hunit E g (Submodule.Quotient.mk x)‖ = ‖Submodule.Quotient.mk x‖
    have eqnorm (w : c.separatedTensor hunit M) : ‖w‖ = √‖c.separatedPairing hunit M w w‖ := rfl
    rw [eqnorm, eqnorm, separatedAction_mk, c.separatedPairing_mk, c.separatedPairing_mk, c.internalPairing_action,
      γ.norm_apply]

def completedTensorAction (g : G) :
    c.completedTensor hunit M →ₗᵢ[ℂ] c.completedTensor hunit M :=
  (c.separatedActionₗᵢ hunit E g).completion

local notation "S" => c.separatedTensor hunit M
local notation "T" => c.completedTensor hunit M

@[simp] theorem completedTensorAction_coe (g : G) (p : S) :
    c.completedTensorAction hunit E g (p : T) = (c.separatedAction hunit E g p : T) :=
  LinearIsometry.completion_apply_coe _ p

theorem completedTensorAction_mul (g h : G) (p : T) :
    c.completedTensorAction hunit E (g * h) p =
      c.completedTensorAction hunit E g (c.completedTensorAction hunit E h p) := by
  induction p using Completion.induction_on with
  | hp =>
    exact isClosed_eq (c.completedTensorAction hunit E (g * h)).continuous
      ((c.completedTensorAction hunit E g).continuous.comp (c.completedTensorAction hunit E h).continuous)
  | ih p =>
    simp only [c.completedTensorAction_coe]
    congr 1
    induction p using Submodule.Quotient.induction_on with | _ p =>
    simp only [c.separatedAction_mk, c.internalAction_mul, LinearMap.comp_apply]

@[simp] theorem completedTensorAction_one (p : T) : c.completedTensorAction hunit E 1 p = p := by
  induction p using Completion.induction_on with
  | hp => exact isClosed_eq (c.completedTensorAction hunit E 1).continuous continuous_id
  | ih p =>
    simp only [c.completedTensorAction_coe]
    congr 1
    induction p using Submodule.Quotient.induction_on with | _ p =>
    simp only [c.separatedAction_mk, c.internalAction_one, LinearMap.id_apply]

theorem completedTensorAction_right (g : G) (p : T) (b : C) :
    c.completedTensorAction hunit E g (c.completedRightOn hunit M b p) =
      c.completedRightOn hunit M (γ g b) (c.completedTensorAction hunit E g p) := by
  induction p using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((c.completedTensorAction hunit E g).continuous.comp (c.completedRightOn hunit M b).continuous)
      ((c.completedRightOn hunit M (γ g b)).continuous.comp (c.completedTensorAction hunit E g).continuous)
  | ih p =>
    simp only [c.completedRightOn_coe, c.completedTensorAction_coe]
    congr 1
    induction p using Submodule.Quotient.induction_on with | _ p =>
    simp only [c.separatedRight_mk, c.separatedAction_mk]
    exact congrArg Submodule.Quotient.mk (DFunLike.congr_fun (c.internalAction_right hunit E g b) p)

theorem completedTensorAction_inner (g : G) (p q : T) :
    c.completedPairing hunit M (c.completedTensorAction hunit E g p) (c.completedTensorAction hunit E g q) =
      γ g (c.completedPairing hunit M p q) := by
  let F := c.completedPairing hunit M
  let U := c.completedTensorAction hunit E g
  induction p, q using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      ((F.continuous.comp (U.continuous.comp continuous_fst)).clm_apply (U.continuous.comp continuous_snd))
      ((γ.continuous g).comp ((F.continuous.comp continuous_fst).clm_apply continuous_snd))
  | ih p q =>
    simp only [c.completedTensorAction_coe, c.completedPairing_coe]
    induction p using Submodule.Quotient.induction_on with | _ p =>
    induction q using Submodule.Quotient.induction_on with | _ q =>
    simp only [c.separatedAction_mk, c.separatedPairing_mk, c.internalPairing_action]

theorem completedTensorAction_surjective (g : G) :
    Function.Surjective (c.completedTensorAction hunit E g) := by
  intro p
  refine ⟨c.completedTensorAction hunit E g⁻¹ p, ?_⟩
  rw [← c.completedTensorAction_mul, mul_inv_cancel, c.completedTensorAction_one]

def equivariantInternalTensor : EquivariantHilbertModule γ where
  hilbert := c.internalTensorHilbertModule hunit M
  act g := LinearIsometryEquiv.ofSurjective (c.completedTensorAction hunit E g)
    (c.completedTensorAction_surjective hunit E g)
  act_one := c.completedTensorAction_one hunit E
  act_mul := c.completedTensorAction_mul hunit E
  act_right := c.completedTensorAction_right hunit E
  act_inner := c.completedTensorAction_inner hunit E

theorem completedTensorAction_creation (g : G) (x : E.hilbert.V) (y : c.E.hilbert.V) :
    c.completedTensorAction hunit E g (c.tensorCreation hunit M x y) =
      c.tensorCreation hunit M (E.act g x) (c.E.act g y) := by
  rw [c.tensorCreation_tmul, c.completedTensorAction_coe, c.separatedAction_mk, c.internalAction_tmul,
    c.tensorCreation_tmul]

theorem completedAmplification_translate (g : G) (R : E.hilbert.adjointable) :
    (c.equivariantInternalTensor hunit E).translateMap g (c.completedAmplificationOn hunit M R) =
      c.completedAmplificationOn hunit M (E.translate g R) := by
  apply c.tensorOperator_ext hunit M
  intro x y
  change c.completedTensorAction hunit E g (c.completedAmplificationOn hunit M R
    (c.completedTensorAction hunit E g⁻¹ (c.tensorCreation hunit M x y))) = _
  simp only [c.completedTensorAction_creation, c.completedAmplificationOn_creation,
    E.translate_val, E.translateMap_apply, c.E.act_inv]

theorem completedAmplification_translate_adjointable (g : G) (R : E.hilbert.adjointable) :
    (c.equivariantInternalTensor hunit E).translate g (c.completedAmplificationHom hunit M R) =
      c.completedAmplificationHom hunit M (E.translate g R) :=
  Subtype.ext (c.completedAmplification_translate hunit E g R)

end Bost.Analytic.KasparovCycle
