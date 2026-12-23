module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open scoped TensorProduct
open UniformSpace

namespace Bost.Lafforgue

variable {𝕜 : Type*} [RCLike 𝕜]

section Proj

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def tensorCost (l : List (X × Y)) : ℝ := (l.map fun p => ‖p.1‖ * ‖p.2‖).sum

variable (𝕜) in
def tensorSum (l : List (X × Y)) : X ⊗[𝕜] Y := (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum

@[simp] theorem tensorCost_nil : tensorCost ([] : List (X × Y)) = 0 := rfl

@[simp] theorem tensorSum_nil : tensorSum 𝕜 ([] : List (X × Y)) = 0 := rfl

@[simp] theorem tensorCost_cons (p : X × Y) (l : List (X × Y)) :
    tensorCost (p :: l) = ‖p.1‖ * ‖p.2‖ + tensorCost l := by
  simp [tensorCost]

@[simp] theorem tensorSum_cons (p : X × Y) (l : List (X × Y)) :
    tensorSum 𝕜 (p :: l) = p.1 ⊗ₜ[𝕜] p.2 + tensorSum 𝕜 l := by
  simp [tensorSum]

theorem tensorCost_append (l l' : List (X × Y)) :
    tensorCost (l ++ l') = tensorCost l + tensorCost l' := by
  simp [tensorCost]

theorem tensorSum_append (l l' : List (X × Y)) :
    tensorSum 𝕜 (l ++ l') = tensorSum 𝕜 l + tensorSum 𝕜 l' := by
  simp [tensorSum]

theorem tensorCost_nonneg (l : List (X × Y)) : 0 ≤ tensorCost l := by
  induction l with
  | nil => simp
  | cons p l ih => rw [tensorCost_cons]; positivity

theorem exists_tensorSum (v : X ⊗[𝕜] Y) : ∃ l : List (X × Y), tensorSum 𝕜 l = v := by
  induction v with
  | tmul x y => exact ⟨[(x, y)], by simp⟩
  | add v w hv hw =>
    obtain ⟨l, rfl⟩ := hv
    obtain ⟨l', rfl⟩ := hw
    exact ⟨l ++ l', tensorSum_append l l'⟩

def projNorm (v : X ⊗[𝕜] Y) : ℝ := ⨅ l : {l : List (X × Y) // tensorSum 𝕜 l = v}, tensorCost l.1

instance (v : X ⊗[𝕜] Y) : Nonempty {l : List (X × Y) // tensorSum 𝕜 l = v} :=
  let ⟨l, h⟩ := exists_tensorSum v
  ⟨⟨l, h⟩⟩

theorem bddBelow_tensorCost (v : X ⊗[𝕜] Y) :
    BddBelow (Set.range fun l : {l : List (X × Y) // tensorSum 𝕜 l = v} => tensorCost l.1) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact tensorCost_nonneg _⟩

theorem projNorm_le {v : X ⊗[𝕜] Y} (l : List (X × Y)) (h : tensorSum 𝕜 l = v) :
    projNorm v ≤ tensorCost l :=
  ciInf_le (bddBelow_tensorCost v) ⟨l, h⟩

theorem projNorm_nonneg (v : X ⊗[𝕜] Y) : 0 ≤ projNorm v :=
  le_ciInf fun _ => tensorCost_nonneg _

theorem exists_lt_projNorm (v : X ⊗[𝕜] Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ l, tensorSum 𝕜 l = v ∧ tensorCost l < projNorm v + ε := by
  obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (projNorm v) hε)
  exact ⟨l.1, l.2, hl⟩

theorem projNorm_bound {V : Type*} [AddCommGroup V] [Module 𝕜 V] (q : Seminorm 𝕜 V)
    (Φ : X ⊗[𝕜] Y →ₗ[𝕜] V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, q (Φ (x ⊗ₜ[𝕜] y)) ≤ C * (‖x‖ * ‖y‖)) (v : X ⊗[𝕜] Y) :
    q (Φ v) ≤ C * projNorm v := by
  have hl : ∀ l : List (X × Y), q (Φ (tensorSum 𝕜 l)) ≤ C * tensorCost l := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [tensorSum_cons, tensorCost_cons, map_add, mul_add]
      exact (map_add_le_add q _ _).trans (add_le_add (h p.1 p.2) ih)
  rw [projNorm, Real.mul_iInf_of_nonneg hC]
  refine le_ciInf fun l => ?_
  have h' := hl l.1
  rwa [l.2] at h'

theorem projNorm_add_le (v w : X ⊗[𝕜] Y) : projNorm (v + w) ≤ projNorm v + projNorm w := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨l, hl, hlc⟩ := exists_lt_projNorm v (half_pos hε)
  obtain ⟨l', hl', hlc'⟩ := exists_lt_projNorm w (half_pos hε)
  calc projNorm (v + w) ≤ tensorCost (l ++ l') := projNorm_le _ (by rw [tensorSum_append, hl, hl'])
    _ = tensorCost l + tensorCost l' := tensorCost_append _ _
    _ < projNorm v + projNorm w + ε := by linarith

theorem tensorSum_smul (c : 𝕜) (l : List (X × Y)) :
    tensorSum 𝕜 (l.map fun p => (c • p.1, p.2)) = c • tensorSum 𝕜 l := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, tensorSum_cons, ih, smul_add, TensorProduct.smul_tmul']

omit [NormedSpace 𝕜 Y] in
theorem tensorCost_smul (c : 𝕜) (l : List (X × Y)) :
    tensorCost (l.map fun p => (c • p.1, p.2)) = ‖c‖ * tensorCost l := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, tensorCost_cons, ih, norm_smul, mul_add, mul_assoc]

theorem projNorm_smul_le (c : 𝕜) (v : X ⊗[𝕜] Y) : projNorm (c • v) ≤ ‖c‖ * projNorm v := by
  conv_rhs => rw [projNorm, Real.mul_iInf_of_nonneg (norm_nonneg c)]
  refine le_ciInf fun l => ?_
  rw [← tensorCost_smul]
  exact projNorm_le _ (by rw [tensorSum_smul, l.2])

theorem projNorm_zero : projNorm (0 : X ⊗[𝕜] Y) = 0 :=
  le_antisymm ((projNorm_le [] rfl).trans_eq tensorCost_nil) (projNorm_nonneg _)

theorem projNorm_tmul_le (x : X) (y : Y) : projNorm (x ⊗ₜ[𝕜] y) ≤ ‖x‖ * ‖y‖ :=
  (projNorm_le [(x, y)] (by simp)).trans_eq (by simp)

def projSeminorm : Seminorm 𝕜 (X ⊗[𝕜] Y) :=
  Seminorm.ofSMulLE projNorm projNorm_zero projNorm_add_le projNorm_smul_le

@[simp] theorem projSeminorm_apply (v : X ⊗[𝕜] Y) : projSeminorm v = projNorm v := rfl

end Proj

section Fiber

variable {X Y X' Y' : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup X'] [NormedSpace 𝕜 X'] [SeminormedAddCommGroup Y'] [NormedSpace 𝕜 Y']

def fiberNorm (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) : ℝ := ⨅ k : K, projNorm (v - k.1)

theorem bddBelow_fiber (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) :
    BddBelow (Set.range fun k : K => projNorm (v - k.1)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact projNorm_nonneg _⟩

theorem fiberNorm_le (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) (k : K) :
    fiberNorm K v ≤ projNorm (v - k.1) :=
  ciInf_le (bddBelow_fiber K v) k

theorem fiberNorm_nonneg (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) : 0 ≤ fiberNorm K v :=
  le_ciInf fun _ => projNorm_nonneg _

theorem fiberNorm_le_projNorm (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) :
    fiberNorm K v ≤ projNorm v := by
  simpa using fiberNorm_le K v 0

theorem fiberNorm_le_of_sub_mem (K : Submodule 𝕜 (X ⊗[𝕜] Y)) {v w : X ⊗[𝕜] Y} (h : v - w ∈ K) :
    fiberNorm K v ≤ fiberNorm K w :=
  le_ciInf fun k => (fiberNorm_le K v ⟨v - w + k.1, K.add_mem h k.2⟩).trans_eq (by
    show projNorm (v - (v - w + k.1)) = projNorm (w - k.1)
    congr 1
    abel)

theorem fiberNorm_eq_of_sub_mem (K : Submodule 𝕜 (X ⊗[𝕜] Y)) {v w : X ⊗[𝕜] Y} (h : v - w ∈ K) :
    fiberNorm K v = fiberNorm K w :=
  le_antisymm (fiberNorm_le_of_sub_mem K h)
    (fiberNorm_le_of_sub_mem K (by rw [← neg_sub]; exact K.neg_mem h))

theorem fiberNorm_add_le (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (v w : X ⊗[𝕜] Y) :
    fiberNorm K (v + w) ≤ fiberNorm K v + fiberNorm K w :=
  le_ciInf_add_ciInf fun k k' => (fiberNorm_le K (v + w) (k + k')).trans (by
    rw [show v + w - (k + k').1 = (v - k.1) + (w - k'.1) by simp only [Submodule.coe_add]; abel]
    exact projNorm_add_le _ _)

theorem fiberNorm_smul_le (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (c : 𝕜) (v : X ⊗[𝕜] Y) :
    fiberNorm K (c • v) ≤ ‖c‖ * fiberNorm K v := by
  conv_rhs => rw [fiberNorm, Real.mul_iInf_of_nonneg (norm_nonneg c)]
  refine le_ciInf fun k => (fiberNorm_le K (c • v) (c • k)).trans ?_
  rw [Submodule.coe_smul, ← smul_sub]
  exact projNorm_smul_le c _

theorem fiberNorm_zero (K : Submodule 𝕜 (X ⊗[𝕜] Y)) : fiberNorm K 0 = 0 :=
  le_antisymm ((fiberNorm_le_projNorm K 0).trans_eq projNorm_zero) (fiberNorm_nonneg K 0)

theorem fiberNorm_bot (v : X ⊗[𝕜] Y) : fiberNorm ⊥ v = projNorm v :=
  le_antisymm (fiberNorm_le_projNorm _ v) (le_ciInf fun k => by
    rw [(Submodule.mem_bot 𝕜).mp k.2, sub_zero])

theorem fiberNorm_map_le (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (K' : Submodule 𝕜 (X' ⊗[𝕜] Y'))
    (F : X ⊗[𝕜] Y →ₗ[𝕜] X' ⊗[𝕜] Y') (hF : ∀ k ∈ K, F k ∈ K') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, projNorm (F v) ≤ C * projNorm v) (v : X ⊗[𝕜] Y) :
    fiberNorm K' (F v) ≤ C * fiberNorm K v := by
  conv_rhs => rw [fiberNorm, Real.mul_iInf_of_nonneg hC]
  refine le_ciInf fun k => ?_
  calc fiberNorm K' (F v) ≤ projNorm (F v - F k.1) := fiberNorm_le K' (F v) ⟨F k.1, hF k.1 k.2⟩
    _ = projNorm (F (v - k.1)) := by rw [map_sub]
    _ ≤ C * projNorm (v - k.1) := h _

theorem norm_le_fiberNorm {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (K : Submodule 𝕜 (X ⊗[𝕜] Y)) (Φ : X ⊗[𝕜] Y →ₗ[𝕜] Z) (hΦ : ∀ k ∈ K, Φ k = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖Φ (x ⊗ₜ[𝕜] y)‖ ≤ C * (‖x‖ * ‖y‖)) (v : X ⊗[𝕜] Y) :
    ‖Φ v‖ ≤ C * fiberNorm K v := by
  conv_rhs => rw [fiberNorm, Real.mul_iInf_of_nonneg hC]
  refine le_ciInf fun k => ?_
  have hk : Φ v = Φ (v - k.1) := by rw [map_sub, hΦ k.1 k.2, sub_zero]
  rw [hk]
  exact projNorm_bound (normSeminorm 𝕜 Z) Φ hC h (v - k.1)

variable {J : Type*}

def familyNorm (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) : ℝ := ⨆ t, fiberNorm (K t) v

theorem bddAbove_family (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) :
    BddAbove (Set.range fun t => fiberNorm (K t) v) :=
  ⟨projNorm v, by rintro _ ⟨t, rfl⟩; exact fiberNorm_le_projNorm _ _⟩

theorem fiberNorm_le_familyNorm (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) (t : J) (v : X ⊗[𝕜] Y) :
    fiberNorm (K t) v ≤ familyNorm K v :=
  le_ciSup (bddAbove_family K v) t

variable [Nonempty J]

theorem familyNorm_le (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) {v : X ⊗[𝕜] Y} {C : ℝ}
    (h : ∀ t, fiberNorm (K t) v ≤ C) : familyNorm K v ≤ C :=
  ciSup_le h

theorem familyNorm_le_projNorm (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) :
    familyNorm K v ≤ projNorm v :=
  ciSup_le fun _ => fiberNorm_le_projNorm _ _

theorem familyNorm_nonneg (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) : 0 ≤ familyNorm K v :=
  (fiberNorm_nonneg _ v).trans (fiberNorm_le_familyNorm K (Classical.arbitrary J) v)

theorem familyNorm_add_le (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) (v w : X ⊗[𝕜] Y) :
    familyNorm K (v + w) ≤ familyNorm K v + familyNorm K w :=
  ciSup_le fun t => (fiberNorm_add_le _ v w).trans
    (add_le_add (fiberNorm_le_familyNorm K t v) (fiberNorm_le_familyNorm K t w))

theorem familyNorm_smul_le (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) (c : 𝕜) (v : X ⊗[𝕜] Y) :
    familyNorm K (c • v) ≤ ‖c‖ * familyNorm K v :=
  ciSup_le fun t => (fiberNorm_smul_le _ c v).trans
    (mul_le_mul_of_nonneg_left (fiberNorm_le_familyNorm K t v) (norm_nonneg c))

theorem familyNorm_zero (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) : familyNorm K 0 = 0 :=
  le_antisymm (ciSup_le fun t => (fiberNorm_zero (K t)).le) (familyNorm_nonneg K 0)

def familySeminorm (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) : Seminorm 𝕜 (X ⊗[𝕜] Y) :=
  Seminorm.ofSMulLE (familyNorm K) (familyNorm_zero K) (familyNorm_add_le K) (familyNorm_smul_le K)

@[simp] theorem familySeminorm_apply (K : J → Submodule 𝕜 (X ⊗[𝕜] Y)) (v : X ⊗[𝕜] Y) :
    familySeminorm K v = familyNorm K v := rfl

theorem familyNorm_map_le {J' : Type*} (K : J → Submodule 𝕜 (X ⊗[𝕜] Y))
    (K' : J' → Submodule 𝕜 (X' ⊗[𝕜] Y')) (F : X ⊗[𝕜] Y →ₗ[𝕜] X' ⊗[𝕜] Y') (σ : J' → J)
    (hF : ∀ t, ∀ k ∈ K (σ t), F k ∈ K' t) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, projNorm (F v) ≤ C * projNorm v) (v : X ⊗[𝕜] Y) :
    familyNorm K' (F v) ≤ C * familyNorm K v := by
  rcases isEmpty_or_nonempty J' with hJ | hJ
  · rw [familyNorm, iSup_of_empty', Real.sSup_empty]
    exact mul_nonneg hC (familyNorm_nonneg K v)
  · exact ciSup_le fun t => (fiberNorm_map_le _ _ F (hF t) hC h v).trans
      (mul_le_mul_of_nonneg_left (fiberNorm_le_familyNorm K (σ t) v) hC)

end Fiber

section Semi

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

def SemiSpace (_p : Seminorm 𝕜 V) : Type _ := V

variable (p : Seminorm 𝕜 V)

instance : AddCommGroup (SemiSpace p) := inferInstanceAs (AddCommGroup V)

instance : Module 𝕜 (SemiSpace p) := inferInstanceAs (Module 𝕜 V)

instance : SeminormedAddCommGroup (SemiSpace p) :=
  fast_instance% @AddGroupSeminorm.toSeminormedAddCommGroup (SemiSpace p) _ p.toAddGroupSeminorm

instance : NormedSpace 𝕜 (SemiSpace p) := ⟨fun c v => (map_smul_eq_mul p c v).le⟩

def toSemi : V ≃ₗ[𝕜] SemiSpace p := LinearEquiv.refl 𝕜 V

@[simp] theorem norm_toSemi (v : V) : ‖toSemi p v‖ = p v := rfl

abbrev SemiCompletion := Completion (SemiSpace p)

def semiEmb : V →ₗ[𝕜] SemiCompletion p :=
  (Completion.toComplL : SemiSpace p →L[𝕜] SemiCompletion p).toLinearMap ∘ₗ (toSemi p).toLinearMap

@[simp] theorem norm_semiEmb (v : V) : ‖semiEmb p v‖ = p v :=
  Completion.norm_coe (toSemi p v)

theorem denseRange_semiEmb : DenseRange (semiEmb p) :=
  Completion.denseRange_coe.mono (by rintro _ ⟨v, rfl⟩; exact ⟨(toSemi p).symm v, rfl⟩)

theorem semiEmb_induction {P : SemiCompletion p → Prop} (hP : IsClosed {x | P x})
    (h : ∀ v, P (semiEmb p v)) (x : SemiCompletion p) : P x :=
  (denseRange_semiEmb p).induction_on x hP h

variable {V' : Type*} [AddCommGroup V'] [Module 𝕜 V'] (p' : Seminorm 𝕜 V')

def semiCLM (f : V →ₗ[𝕜] V') (C : ℝ) (h : ∀ v, p' (f v) ≤ C * p v) : SemiSpace p →L[𝕜] SemiSpace p' :=
  LinearMap.mkContinuous ((toSemi p').toLinearMap ∘ₗ f ∘ₗ (toSemi p).symm.toLinearMap) C h

def semiMap (f : V →ₗ[𝕜] V') (C : ℝ) (h : ∀ v, p' (f v) ≤ C * p v) :
    SemiCompletion p →L[𝕜] SemiCompletion p' :=
  (semiCLM p p' f C h).completion

@[simp] theorem semiMap_emb (f : V →ₗ[𝕜] V') (C : ℝ) (h : ∀ v, p' (f v) ≤ C * p v) (v : V) :
    semiMap p p' f C h (semiEmb p v) = semiEmb p' (f v) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem norm_completion_le {α β : Type*} [SeminormedAddCommGroup α] [NormedSpace 𝕜 α]
    [SeminormedAddCommGroup β] [NormedSpace 𝕜 β] (f : α →L[𝕜] β) : ‖f.completion‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a =>
      rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
      exact f.le_opNorm a

theorem norm_semiMap_le (f : V →ₗ[𝕜] V') {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, p' (f v) ≤ C * p v) :
    ‖semiMap p p' f C h‖ ≤ C :=
  (norm_completion_le _).trans (LinearMap.mkContinuous_norm_le _ hC _)

def semiInto {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (f : V →ₗ[𝕜] Z) (C : ℝ) (h : ∀ v, ‖f v‖ ≤ C * p v) : SemiCompletion p →L[𝕜] Z :=
  (LinearMap.mkContinuous (f ∘ₗ (toSemi p).symm.toLinearMap) C h).fromCompletion

@[simp] theorem semiInto_emb {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (f : V →ₗ[𝕜] Z) (C : ℝ) (h : ∀ v, ‖f v‖ ≤ C * p v) (v : V) :
    semiInto p f C h (semiEmb p v) = f v :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

theorem norm_semiInto_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (f : V →ₗ[𝕜] Z) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, ‖f v‖ ≤ C * p v) : ‖semiInto p f C h‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x => by
    induction x using (semiEmb_induction p) with
    | hP => exact isClosed_le (by fun_prop) (by fun_prop)
    | h v => rw [semiInto_emb, norm_semiEmb]; exact h v

theorem semi_ext {Z : Type*} [TopologicalSpace Z] [AddCommGroup Z] [Module 𝕜 Z] [T2Space Z]
    (f g : SemiCompletion p →L[𝕜] Z) (h : ∀ v, f (semiEmb p v) = g (semiEmb p v)) : f = g :=
  ContinuousLinearMap.ext fun x => semiEmb_induction p (isClosed_eq f.continuous g.continuous) h x

end Semi

section SemiTensor

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : Seminorm 𝕜 (X ⊗[𝕜] Y))

theorem semi_ext_tmul {Z : Type*} [TopologicalSpace Z] [AddCommGroup Z] [Module 𝕜 Z] [T2Space Z]
    (f g : SemiCompletion p →L[𝕜] Z) (h : ∀ x y, f (semiEmb p (x ⊗ₜ[𝕜] y)) = g (semiEmb p (x ⊗ₜ[𝕜] y))) :
    f = g :=
  semi_ext p f g fun v => by
    induction v with
    | tmul x y => exact h x y
    | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]

end SemiTensor

end Bost.Lafforgue
