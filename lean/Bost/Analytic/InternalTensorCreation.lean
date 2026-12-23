module

public import Mathlib.Data.Nat.Pairing
public import Bost.Analytic.InternalTensorHilbert

@[expose] public section

noncomputable section
open UniformSpace Completion ContinuousLinearMap
open OAI.LittleFinitistic

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
  (hunit : c.representation 1 = 1) (M : HilbertModule ℂ B)

local notation "S" => c.separatedTensor hunit M
local notation "T" => c.completedTensor hunit M
local notation "X" => c.balancedTensor hunit M

def creationLinear (x : M.V) : c.E.hilbert.V →ₗ[ℂ] T :=
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  (c.tensorInclusion hunit M).toLinearMap.comp
    ((c.tensorRadical hunit M).mkQ.comp (BalancedTensor.mk ℂ B M.V c.E.hilbert.V x))

private theorem creationLinear_eq (x : M.V) (y : c.E.hilbert.V) :
    c.creationLinear hunit M x y = ((Submodule.Quotient.mk (c.internalTmul hunit M x y) : S) : T) := rfl

theorem norm_creationLinear_le (x : M.V) (y : c.E.hilbert.V) :
    ‖c.creationLinear hunit M x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = ‖c.E.hilbert.inner y (c.representation (M.inner x x) y)‖ := by
      rw [← c.completedPairing_norm_self, c.creationLinear_eq, c.completedPairing_coe,
        c.separatedPairing_mk, c.internalPairing_tmul_left, c.internalPairingOn_tmul]
    _ ≤ ‖y‖ * ‖c.representation (M.inner x x) y‖ := c.E.hilbert.inner_bound _ _
    _ ≤ ‖y‖ * (‖c.representation (M.inner x x)‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left ((c.representation (M.inner x x)).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖y‖ * (‖M.inner x x‖ * ‖y‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (c.representation_bound _) (norm_nonneg _)) (norm_nonneg _)
    _ = (‖x‖ * ‖y‖) ^ 2 := by rw [M.inner_norm]; ring

def tensorCreation (x : M.V) : c.E.hilbert.V →L[ℂ] T :=
  (c.creationLinear hunit M x).mkContinuous ‖x‖ (c.norm_creationLinear_le hunit M x)

theorem norm_tensorCreation_le (x : M.V) : ‖c.tensorCreation hunit M x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (c.norm_creationLinear_le hunit M x)

theorem tensorCreation_tmul (x : M.V) (y : c.E.hilbert.V) :
    c.tensorCreation hunit M x y = ((Submodule.Quotient.mk (c.internalTmul hunit M x y) : S) : T) :=
  c.creationLinear_eq hunit M x y

theorem tensorCreation_balance (b : B) (x : M.V) (y : c.E.hilbert.V) :
    c.tensorCreation hunit M (M.right b x) y = c.tensorCreation hunit M x (c.representation b y) := by
  rw [c.tensorCreation_tmul, c.tensorCreation_tmul]
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  exact congrArg (fun p : X => ((Submodule.Quotient.mk p : S) : T)) (BalancedTensor.balance b x y)

theorem tensorCreation_right (x : M.V) (y : c.E.hilbert.V) (b : C) :
    (c.internalTensorHilbertModule hunit M).right b (c.tensorCreation hunit M x y) =
      c.tensorCreation hunit M x (c.E.hilbert.right b y) := by
  rw [c.tensorCreation_tmul, c.tensorCreation_tmul]
  change c.completedRightOn hunit M b ((Submodule.Quotient.mk (c.internalTmul hunit M x y) : S) : T) = _
  rw [c.completedRightOn_coe, c.separatedRight_mk, c.internalRight_tmul]

theorem tensorOperator_ext {F R : T →L[ℂ] T}
    (h : ∀ x y, F (c.tensorCreation hunit M x y) = R (c.tensorCreation hunit M x y)) : F = R := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  let D : X →ₗ[ℂ] T := (c.tensorInclusion hunit M).toLinearMap.comp (c.tensorRadical hunit M).mkQ
  have he : F.toLinearMap.comp D = R.toLinearMap.comp D := by
    apply BalancedTensor.ext
    exact h
  apply ContinuousLinearMap.ext
  intro p
  induction p using Completion.induction_on with
  | hp => exact isClosed_eq F.continuous R.continuous
  | ih p =>
    induction p using Submodule.Quotient.induction_on with | _ p =>
    exact DFunLike.congr_fun he p

def tensorCreationLeft (y : c.E.hilbert.V) : M.V →L[ℂ] T :=
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  ((c.tensorInclusion hunit M).toLinearMap.comp ((c.tensorRadical hunit M).mkQ.comp
    ((BalancedTensor.mk ℂ B M.V c.E.hilbert.V).flip y))).mkContinuous ‖y‖ (fun x =>
      (c.norm_creationLinear_le hunit M x y).trans_eq (mul_comm _ _))

theorem tensorCreationLeft_apply (x : M.V) (y : c.E.hilbert.V) :
    c.tensorCreationLeft hunit M y x = c.tensorCreation hunit M x y := rfl

theorem dense_tensorCreation_span :
    Dense (Submodule.span ℂ (Set.range fun p : M.V × c.E.hilbert.V =>
      c.tensorCreation hunit M p.1 p.2) : Set T) := by
  let R := Submodule.span ℂ (Set.range fun p : M.V × c.E.hilbert.V =>
    c.tensorCreation hunit M p.1 p.2)
  refine (c.dense_tensorInclusion hunit M).mono ?_
  rintro _ ⟨u,rfl⟩
  induction u using Submodule.Quotient.induction_on with
  | _ u =>
    let := M.rightCoefficientModule
    let := c.leftCoefficientModule hunit
    let D : X →ₗ[ℂ] T := (c.tensorInclusion hunit M).toLinearMap.comp (c.tensorRadical hunit M).mkQ
    change D u ∈ R
    induction u using BalancedTensor.induction_on with
    | hz => exact (map_zero D).symm ▸ R.zero_mem
    | ht x y => exact Submodule.subset_span ⟨(x,y),rfl⟩
    | ha u v hu hv => rw [map_add]; exact R.add_mem hu hv

theorem tensorCountablyGenerated_of_cyclic (hM : M.CountablyGenerated) (u : c.E.hilbert.V)
    (hu : Function.Surjective fun b : C => c.E.hilbert.right b u) :
    (c.internalTensorHilbertModule hunit M).CountablyGenerated := by
  obtain ⟨x, hx⟩ := hM
  let Y := c.internalTensorHilbertModule hunit M
  let W := Submodule.span ℂ {z : T | ∃ n b, Y.right b (c.tensorCreation hunit M (x n) u) = z}
  have hclosed : IsClosed (W.topologicalClosure : Set T) := isClosed_closure
  have hgen (v : M.V) (w : c.E.hilbert.V) :
      c.tensorCreation hunit M v w ∈ W.topologicalClosure := by
    let L := c.tensorCreationLeft hunit M w
    change L v ∈ W.topologicalClosure
    have R : Submodule.span ℂ {z : M.V | ∃ n b, M.right b (x n) = z} ≤
        W.topologicalClosure.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n,b,rfl⟩
      change L (M.right b (x n)) ∈ W.topologicalClosure
      rw [tensorCreationLeft_apply, tensorCreation_balance]
      obtain ⟨d,hd⟩ := hu (c.representation b w)
      rw [← hd, ← tensorCreation_right]
      exact W.le_topologicalClosure (Submodule.subset_span ⟨n,d,rfl⟩)
    exact closure_minimal R (hclosed.preimage L.continuous) (hx v)
  refine ⟨fun n => c.tensorCreation hunit M (x n) u, fun t => ?_⟩
  change t ∈ W.topologicalClosure
  induction t using Completion.induction_on with
  | hp => exact hclosed
  | ih t =>
    induction t using Submodule.Quotient.induction_on with | _ t =>
    let := M.rightCoefficientModule
    let := c.leftCoefficientModule hunit
    let D : X →ₗ[ℂ] T := (c.tensorInclusion hunit M).toLinearMap.comp (c.tensorRadical hunit M).mkQ
    change D t ∈ W.topologicalClosure
    induction t using BalancedTensor.induction_on with
    | hz => rw [map_zero]; exact W.topologicalClosure.zero_mem
    | ht v w => exact hgen v w
    | ha v w hv hw => rw [map_add]; exact W.topologicalClosure.add_mem hv hw

theorem tensorCountablyGenerated (hM : M.CountablyGenerated) :
    (c.internalTensorHilbertModule hunit M).CountablyGenerated := by
  obtain ⟨a,ha⟩ := hM
  obtain ⟨b,hb⟩ := c.countablyGenerated
  let Y := c.internalTensorHilbertModule hunit M
  let u (n : ℕ) := c.tensorCreation hunit M (a (Nat.unpair n).1) (b (Nat.unpair n).2)
  let W := Submodule.span ℂ {z : T | ∃ n d, Y.right d (u n) = z}
  have hclosed : IsClosed (W.topologicalClosure : Set T) := isClosed_closure
  have hgen₀ (n : ℕ) (y : c.E.hilbert.V) :
      c.tensorCreation hunit M (a n) y ∈ W.topologicalClosure := by
    let L := c.tensorCreation hunit M (a n)
    change L y ∈ W.topologicalClosure
    have hspan : Submodule.span ℂ {z : c.E.hilbert.V | ∃ m d, c.E.hilbert.right d (b m) = z} ≤
        W.topologicalClosure.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,d,rfl⟩
      change L (c.E.hilbert.right d (b m)) ∈ W.topologicalClosure
      rw [show L (c.E.hilbert.right d (b m)) = Y.right d (L (b m)) from
        (c.tensorCreation_right hunit M (a n) (b m) d).symm]
      have hu : u (Nat.pair n m) = L (b m) := by simp only [u, Nat.unpair_pair, L]
      exact W.le_topologicalClosure (Submodule.subset_span ⟨Nat.pair n m,d,congrArg (Y.right d) hu⟩)
    exact closure_minimal hspan (hclosed.preimage L.continuous) (hb y)
  have hgen (x : M.V) (y : c.E.hilbert.V) : c.tensorCreation hunit M x y ∈ W.topologicalClosure := by
    let L := c.tensorCreationLeft hunit M y
    change L x ∈ W.topologicalClosure
    have hspan : Submodule.span ℂ {z : M.V | ∃ n d, M.right d (a n) = z} ≤
        W.topologicalClosure.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n,d,rfl⟩
      change L (M.right d (a n)) ∈ W.topologicalClosure
      rw [tensorCreationLeft_apply, tensorCreation_balance]
      exact hgen₀ n (c.representation d y)
    exact closure_minimal hspan (hclosed.preimage L.continuous) (ha x)
  refine ⟨u, fun t => ?_⟩
  change t ∈ W.topologicalClosure
  induction t using Completion.induction_on with
  | hp => exact hclosed
  | ih t =>
    induction t using Submodule.Quotient.induction_on with | _ t =>
    let := M.rightCoefficientModule
    let := c.leftCoefficientModule hunit
    let D : X →ₗ[ℂ] T := (c.tensorInclusion hunit M).toLinearMap.comp (c.tensorRadical hunit M).mkQ
    change D t ∈ W.topologicalClosure
    induction t using BalancedTensor.induction_on with
    | hz => rw [map_zero]; exact W.topologicalClosure.zero_mem
    | ht x y => exact hgen x y
    | ha x y hx hy => rw [map_add]; exact W.topologicalClosure.add_mem hx hy

def rawCreationAdjoint (x : M.V) : X →ₗ[ℂ] c.E.hilbert.V := by
  letI := M.rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  let L : M.V →ₗ[ℂ] c.E.hilbert.V →ₗ[ℂ] c.E.hilbert.V :=
    { toFun z := (c.representation (M.inner x z)).toLinearMap
      map_add' z z' := by
        ext w
        change c.representation (M.inner x (z + z')) w = _
        rw [M.inner_add, map_add]
        rfl
      map_smul' r z := by
        ext w
        change c.representation (M.inner x (r • z)) w = _
        rw [M.inner_smul, map_smul]
        rfl }
  exact BalancedTensor.lift L fun b z w => by
    change c.representation (M.inner x (M.right b z)) w = c.representation (M.inner x z) (c.representation b w)
    rw [M.inner_right, map_mul]
    rfl

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
@[simp] private theorem rawCreationAdjoint_tmul (x z : M.V) (w : c.E.hilbert.V) :
    c.rawCreationAdjoint hunit M x (c.internalTmul hunit M z w) = c.representation (M.inner x z) w := rfl

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C] in
private theorem creation_adjoint_pairing_raw (x : M.V) (y : c.E.hilbert.V) (p : X) :
    c.internalPairing hunit M (c.internalTmul hunit M x y) p =
      c.E.hilbert.inner y (c.rawCreationAdjoint hunit M x p) := by
  let := M.rightCoefficientModule
  let := c.leftCoefficientModule hunit
  induction p using BalancedTensor.induction_on with
  | hz => simp
  | ht z w =>
    change c.internalPairing hunit M (c.internalTmul hunit M x y) (c.internalTmul hunit M z w) =
      c.E.hilbert.inner y (c.rawCreationAdjoint hunit M x (c.internalTmul hunit M z w))
    simp only [c.internalPairing_tmul_left, c.internalPairingOn_tmul, c.rawCreationAdjoint_tmul]
  | ha a b ha hb => simp only [c.internalPairing_add_right, map_add, c.E.hilbert.inner_add, ha, hb]

theorem norm_rawCreationAdjoint_le (x : M.V) (p : X) :
    ‖c.rawCreationAdjoint hunit M x p‖ ≤ ‖x‖ * ‖(Submodule.Quotient.mk p : S)‖ := by
  let z := c.rawCreationAdjoint hunit M x p
  have h : ‖z‖ * ‖z‖ ≤ ‖z‖ * (‖x‖ * ‖(Submodule.Quotient.mk p : S)‖) := calc
    _ = ‖c.E.hilbert.inner z z‖ := by rw [c.E.hilbert.inner_norm, pow_two]
    _ = ‖c.internalPairing hunit M (c.internalTmul hunit M x z) p‖ := by
      rw [c.creation_adjoint_pairing_raw]
    _ = ‖c.completedPairing hunit M (c.creationLinear hunit M x z) ((Submodule.Quotient.mk p : S) : T)‖ := by
      rw [c.creationLinear_eq, c.completedPairing_coe, c.separatedPairing_mk]
    _ ≤ ‖c.creationLinear hunit M x z‖ * ‖((Submodule.Quotient.mk p : S) : T)‖ :=
      c.completedPairing_norm_le hunit M _ _
    _ ≤ _ := by
      rw [Completion.norm_coe, ← mul_assoc, mul_comm ‖z‖ ‖x‖]
      exact mul_le_mul_of_nonneg_right (c.norm_creationLinear_le hunit M x z) (norm_nonneg _)
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hz)

def separatedCreationAdjoint (x : M.V) : S →ₗ[ℂ] c.E.hilbert.V :=
  (c.tensorRadical hunit M).liftQ (c.rawCreationAdjoint hunit M x) (fun p hp => by
    have hb := c.norm_rawCreationAdjoint_le hunit M x p
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hp, norm_zero, mul_zero] at hb
    exact norm_le_zero_iff.mp hb)

def separatedCreationAdjointCLM (x : M.V) : S →L[ℂ] c.E.hilbert.V :=
  (c.separatedCreationAdjoint hunit M x).mkContinuous ‖x‖ (fun p => by
    induction p using Submodule.Quotient.induction_on with | _ p =>
    exact c.norm_rawCreationAdjoint_le hunit M x p)

def tensorCreationAdjoint (x : M.V) : T →L[ℂ] c.E.hilbert.V :=
  (c.separatedCreationAdjointCLM hunit M x).extend (c.tensorInclusion hunit M)

@[simp] theorem tensorCreationAdjoint_tmul (x z : M.V) (w : c.E.hilbert.V) :
    c.tensorCreationAdjoint hunit M x (c.tensorCreation hunit M z w) = c.representation (M.inner x z) w := by
  change c.tensorCreationAdjoint hunit M x (c.creationLinear hunit M z w) = _
  rw [c.creationLinear_eq]
  change (c.separatedCreationAdjointCLM hunit M x).extend (c.tensorInclusion hunit M)
    (c.tensorInclusion hunit M (Submodule.Quotient.mk (c.internalTmul hunit M z w))) = _
  rw [ContinuousLinearMap.extend_eq _ (c.dense_tensorInclusion hunit M)
    (c.isUniformInducing_tensorInclusion hunit M)]
  rfl

theorem tensorCreation_pairing (x : M.V) (y : c.E.hilbert.V) (p : T) :
    c.completedPairing hunit M (c.tensorCreation hunit M x y) p =
      c.E.hilbert.inner y (c.tensorCreationAdjoint hunit M x p) := by
  induction p using Completion.induction_on with
  | hp =>
    exact isClosed_eq (c.completedPairing hunit M _).continuous
      ((c.E.hilbert.innerCLM y).continuous.comp (c.tensorCreationAdjoint hunit M x).continuous)
  | ih p =>
    induction p using Submodule.Quotient.induction_on with | _ p =>
    change c.completedPairing hunit M (c.creationLinear hunit M x y) _ = _
    rw [c.creationLinear_eq, c.completedPairing_coe, c.separatedPairing_mk, c.creation_adjoint_pairing_raw]
    change c.E.hilbert.inner y (c.rawCreationAdjoint hunit M x p) =
      c.E.hilbert.inner y ((c.separatedCreationAdjointCLM hunit M x).extend (c.tensorInclusion hunit M)
        (c.tensorInclusion hunit M (Submodule.Quotient.mk p)))
    rw [ContinuousLinearMap.extend_eq _ (c.dense_tensorInclusion hunit M)
      (c.isUniformInducing_tensorInclusion hunit M)]
    rfl

end Bost.Analytic.KasparovCycle
