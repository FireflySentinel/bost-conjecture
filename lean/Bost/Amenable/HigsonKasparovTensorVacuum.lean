module

public import Bost.Amenable.HigsonKasparovTwist
public import Bost.Amenable.HigsonKasparovVacuumSplit
public import Bost.Amenable.HigsonKasparovDeformationTensorL2

@[expose] public noncomputable section

open ContinuousLinearMap InnerProductSpace Set
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open TensorHilbert FockSpace

theorem fock_eq_inner_smul_vacuum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Subsingleton V] (b : Fock V) :
    b = ⟪FockSpace.vacuum (H := V), b⟫_ℂ • FockSpace.vacuum := by
  have hs : Dense (Submodule.span ℝ (∅ : Set V) : Set V) := fun x => by
    rw [Subsingleton.elim x 0]
    exact subset_closure (Submodule.zero_mem _)
  have hsub : {x : Fock V | ∃ (k l : ℕ) (u : Fin k → V) (v : Fin l → V),
      (∀ i, u i ∈ (∅ : Set V)) ∧ (∀ i, v i ∈ (∅ : Set V)) ∧ x = monomial u v} ⊆
        {FockSpace.vacuum (H := V)} := by
    rintro x ⟨k, l, u, v, hu, hv, rfl⟩
    have hk : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => exact (hu 0).elim
    have hl : l = 0 := by
      cases l with
      | zero => rfl
      | succ l => exact (hv 0).elim
    subst hk hl
    rw [mem_singleton_iff, FockSpace.vacuum]
    congr 1 <;> funext i <;> exact i.elim0
  have hd := (dense_span_monomial_of hs).mono
    (show ((Submodule.span ℂ {x : Fock V | ∃ (k l : ℕ) (u : Fin k → V) (v : Fin l → V),
      (∀ i, u i ∈ (∅ : Set V)) ∧ (∀ i, v i ∈ (∅ : Set V)) ∧ x = monomial u v} :
        Submodule ℂ (Fock V)) : Set (Fock V)) ⊆
      (Submodule.span ℂ {FockSpace.vacuum (H := V)} : Submodule ℂ (Fock V)) from
        Submodule.span_mono hsub)
  have hb : b ∈ Submodule.span ℂ {FockSpace.vacuum (H := V)} := by
    have h := hd b
    rwa [(Submodule.closed_of_finiteDimensional
      (Submodule.span ℂ {FockSpace.vacuum (H := V)})).closure_eq] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
  have h : ⟪FockSpace.vacuum (H := V), b⟫_ℂ = c := by
    rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, FockSpace.norm_vacuum,
      RCLike.ofReal_one, one_pow, mul_one]
  rw [h, hc]

section TensorVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem parity_vacuum : parity E (FockSpace.vacuum (H := E)) = FockSpace.vacuum := by
  rw [FockSpace.vacuum, parity_monomial, pow_zero, one_smul]

theorem twist_pure_vacuum (b : Fock F) :
    twist E F (TensorHilbert.pure (FockSpace.vacuum (H := E)) b) =
      TensorHilbert.pure FockSpace.vacuum b := by
  refine (twistOp_pure E F _ _).trans ?_
  have h₁ : (1 / 2 : ℂ) • (FockSpace.vacuum (H := E) + FockSpace.vacuum) = FockSpace.vacuum := by
    rw [← two_smul ℂ, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  rw [parity_vacuum, h₁, sub_self, smul_zero, pure_zero_left, add_zero]

theorem split_vacuum : split (E := E) (F := F) FockSpace.vacuum =
    TensorHilbert.pure FockSpace.vacuum FockSpace.vacuum := by
  let p : Mode E := ⟨0, 0, Fin.elim0, Fin.elim0⟩
  let q : Mode F := ⟨0, 0, Fin.elim0, Fin.elim0⟩
  have hp : FockSpace.vector p = FockSpace.vacuum := by
    change monomial p.boson p.fermion = monomial _ _
    rfl
  have hq : FockSpace.vector q = FockSpace.vacuum := by
    change monomial q.boson q.fermion = monomial _ _
    rfl
  have h : FockSpace.vector (pairMode p q) = FockSpace.vacuum := by
    change monomial (pairMode p q).boson (pairMode p q).fermion =
      monomial (Fin.elim0 : Fin 0 → WithLp 2 (E × F)) Fin.elim0
    change monomial (H := WithLp 2 (E × F)) (k := 0) (l := 0) _ _ = _
    congr 1 <;> funext i <;> exact i.elim0
  rw [← h, split_pairMode, hp, hq]

theorem tensorOp_rankOne_vacuum [Subsingleton F] (a : Fock E) :
    tensorOp (rankOne ℂ a a) (1 : Fock F →L[ℂ] Fock F) =
      rankOne ℂ (TensorHilbert.pure a (FockSpace.vacuum (H := F)))
        (TensorHilbert.pure a FockSpace.vacuum) := by
  refine ext_pure fun x b => ?_
  rw [tensorOp_pure, rankOne_apply, rankOne_apply, inner_pure, one_apply_eq_self]
  conv_lhs => rw [fock_eq_inner_smul_vacuum b]
  rw [pure_smul_left, pure_smul_right, smul_smul]

def tensorLeftHom [CompleteSpace E] [CompleteSpace F] :
    (Fock E →L[ℂ] Fock E) →⋆ₙₐ[ℂ] (TensorFock E F →L[ℂ] TensorFock E F) where
  toFun S := tensorOp S 1
  map_zero' := by
    have h := tensorOp_sub_left (0 : Fock E →L[ℂ] Fock E) 0 (1 : Fock F →L[ℂ] Fock F)
    rwa [sub_self, sub_self] at h
  map_add' S S' := tensorOp_add_left S S' 1
  map_mul' S S' := by
    have h := tensorOp_mul S S' (1 : Fock F →L[ℂ] Fock F) 1
    rwa [mul_one] at h
  map_smul' c S := tensorOp_smul_left c S 1
  map_star' S := by
    have h := tensorOp_star S (1 : Fock F →L[ℂ] Fock F)
    rwa [star_one] at h

end TensorVacuum

end Bost.Amenable.HigsonKasparov
