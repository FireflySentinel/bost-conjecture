module

public import Bost.Amenable.Shift

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal lp ComplexConjugate
open Filter Topology

namespace Bost.Amenable

universe w

section Transport

variable {ι : Type*} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ι ℂ E)

def conjL (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) : E →L[ℂ] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem conjL_apply (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) (x : E) :
    conjL b T x = b.repr.symm (T (b.repr x)) := rfl

theorem norm_conjL_le (T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) : ‖conjL b T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [conjL_apply, LinearIsometryEquiv.norm_map, ← b.repr.norm_map x]
  exact T.le_opNorm _

variable (σ : ι → ι) (hσ : Function.Injective σ)

def pullE : E →L[ℂ] E := conjL b (pullL σ hσ)

def pushE : E →L[ℂ] E := conjL b (pushL σ hσ)

theorem norm_pullE_le : ‖pullE b σ hσ‖ ≤ 1 :=
  (norm_conjL_le b _).trans (norm_pullL_le σ hσ)

theorem norm_pushE_le : ‖pushE b σ hσ‖ ≤ 1 :=
  (norm_conjL_le b _).trans (norm_pushL_le σ hσ)

theorem pushE_basis [DecidableEq ι] (i : ι) : pushE b σ hσ (b i) = b (σ i) := by
  rw [pushE, conjL_apply, b.repr_self, pushL_single, b.repr_symm_single]

theorem pullE_basis_self [DecidableEq ι] (i : ι) : pullE b σ hσ (b (σ i)) = b i := by
  rw [pullE, conjL_apply, b.repr_self, pullL_single_self, b.repr_symm_single]

theorem pullE_basis_of_not_mem [DecidableEq ι] {j : ι} (hj : ∀ i, σ i ≠ j) :
    pullE b σ hσ (b j) = 0 := by
  rw [pullE, conjL_apply, b.repr_self, pullL_single_of_not_mem σ hσ hj, map_zero]

theorem ext_basis {T T' : E →L[ℂ] E} (h : ∀ i, T (b i) = T' (b i)) : T = T' := by
  refine ContinuousLinearMap.ext_on (s := Set.range b) ?_ ?_
  · have := b.dense_span
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact this
  · rintro _ ⟨i, rfl⟩; exact h i

end Transport

section Algebraic

variable {ι : Type*}

def opA (v : ι → ι →₀ ℂ) : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) := Finsupp.linearCombination ℂ v

@[simp] theorem opA_single (v : ι → ι →₀ ℂ) (i : ι) (c : ℂ) :
    opA v (Finsupp.single i c) = c • v i := by
  simp [opA, Finsupp.linearCombination_single]

theorem opA_ext {A A' : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)}
    (h : ∀ i, A (Finsupp.single i 1) = A' (Finsupp.single i 1)) : A = A' :=
  Finsupp.lhom_ext' fun i => LinearMap.ext_ring (h i)

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ι ℂ E)

def emb : (ι →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ b

@[simp] theorem emb_single (i : ι) (c : ℂ) : emb b (Finsupp.single i c) = c • b i := by
  simp [emb, Finsupp.linearCombination_single]

def Realizes (T : E →L[ℂ] E) (A : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)) : Prop :=
  ∀ f, T (emb b f) = emb b (A f)

variable {b}

theorem realizes_of_basis {T : E →L[ℂ] E} {A : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)}
    (h : ∀ i, T (b i) = emb b (A (Finsupp.single i 1))) : Realizes b T A := by
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single i c =>
    have : Finsupp.single i c = c • Finsupp.single i (1 : ℂ) := by simp
    rw [this, map_smul, map_smul, map_smul, map_smul, emb_single, one_smul, h]

theorem Realizes.comp {T T' : E →L[ℂ] E} {A A' : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)}
    (h : Realizes b T A) (h' : Realizes b T' A') : Realizes b (T ∘L T') (A ∘ₗ A') := by
  intro f
  rw [ContinuousLinearMap.comp_apply, h', h]
  rfl

theorem Realizes.add {T T' : E →L[ℂ] E} {A A' : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)}
    (h : Realizes b T A) (h' : Realizes b T' A') : Realizes b (T + T') (A + A') := by
  intro f
  simp only [add_apply, LinearMap.add_apply, map_add, h f, h' f]

theorem Realizes.sub {T T' : E →L[ℂ] E} {A A' : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)}
    (h : Realizes b T A) (h' : Realizes b T' A') : Realizes b (T - T') (A - A') := by
  intro f
  simp only [sub_apply, LinearMap.sub_apply, map_sub, h f, h' f]

theorem Realizes.smul {T : E →L[ℂ] E} {A : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)} (c : ℂ)
    (h : Realizes b T A) : Realizes b (c • T) (c • A) := by
  intro f
  simp only [smul_apply, LinearMap.smul_apply, map_smul, h f]

theorem Realizes.congr {T : E →L[ℂ] E} {A A' : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)}
    (h : Realizes b T A) (e : A = A') : Realizes b T A' := e ▸ h

theorem Realizes.unique {T T' : E →L[ℂ] E} {A : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)}
    (h : Realizes b T A) (h' : Realizes b T' A) : T = T' := by
  refine ext_basis b fun i => ?_
  have e1 := h (Finsupp.single i 1)
  have e2 := h' (Finsupp.single i 1)
  rw [emb_single, one_smul] at e1 e2
  rw [e1, e2]

theorem realizes_id : Realizes b (ContinuousLinearMap.id ℂ E) LinearMap.id := fun _ => rfl

theorem realizes_diag [DecidableEq ι] (lam : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖lam i‖ ≤ C) :
    Realizes b (diag b lam hC0 hC) (opA fun i => Finsupp.single i (lam i)) :=
  realizes_of_basis fun i => by rw [diag_basis, opA_single, one_smul, emb_single]

theorem realizes_push [DecidableEq ι] (σ : ι → ι) (hσ : Function.Injective σ) :
    Realizes b (pushE b σ hσ) (opA fun i => Finsupp.single (σ i) 1) :=
  realizes_of_basis fun i => by rw [pushE_basis, opA_single, one_smul, emb_single, one_smul]

theorem realizes_pull [DecidableEq ι] (σ : ι → ι) (hσ : Function.Injective σ) (τ : ι → ι)
    (hτ : ∀ i, τ (σ i) = i) (P : ι → Prop) [DecidablePred P] (hP : ∀ j, P j ↔ ∃ i, σ i = j) :
    Realizes b (pullE b σ hσ) (opA fun j => if P j then Finsupp.single (τ j) 1 else 0) :=
  realizes_of_basis fun j => by
    rw [opA_single, one_smul]
    by_cases h : P j
    · obtain ⟨i, rfl⟩ := (hP _).1 h
      rw [ite_eq_left_iff.mpr (fun h' => absurd h h'), pullE_basis_self, hτ, emb_single, one_smul]
    · rw [ite_eq_right h, map_zero, pullE_basis_of_not_mem]
      intro i hi
      exact h ((hP j).2 ⟨i, hi⟩)

end Algebraic

end Bost.Amenable
