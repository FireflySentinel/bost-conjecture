module

public import Bost.TopK.Sized
public import Mathlib.Data.Matrix.Composition

@[expose] public section

noncomputable section
open scoped Classical Topology Topology.Homotopy Matrix.Norms.Operator

namespace Bost.TopK

open Matrix

variable {A : Type*} [NormedRing A] {ι κ τ : Type}
variable [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

def sumProduct (ι κ : Type) : (ι ⊕ ι) × κ ≃ (ι × κ) ⊕ (ι × κ) :=
  Equiv.sumProdDistrib ι ι κ

def flattenProj : Proj (Matrix κ κ A) ι ≃ Proj A (ι × κ) := by
  let e := sumProduct ι κ
  let f := (Matrix.compRingEquiv (ι ⊕ ι) κ A).trans (Matrix.reindexRingEquiv A e)
  exact ⟨fun p => ⟨f p.val, by rw [← map_mul, p.property]⟩,
    fun p => ⟨f.symm p.val, by rw [← map_mul, p.property]⟩,
    fun p => Subtype.ext (f.symm_apply_apply p.val), fun p => Subtype.ext (f.apply_symm_apply p.val)⟩

omit [DecidableEq ι] in
@[simp] theorem flattenProj_apply_inl_inl (p : Proj (Matrix κ κ A) ι) (i j : ι) (r s : κ) :
    (flattenProj p).val (Sum.inl (i, r)) (Sum.inl (j, s)) = p.val (Sum.inl i) (Sum.inl j) r s := rfl

omit [DecidableEq ι] in
@[simp] theorem flattenProj_apply_inl_inr (p : Proj (Matrix κ κ A) ι) (i j : ι) (r s : κ) :
    (flattenProj p).val (Sum.inl (i, r)) (Sum.inr (j, s)) = p.val (Sum.inl i) (Sum.inr j) r s := rfl

omit [DecidableEq ι] in
@[simp] theorem flattenProj_apply_inr_inl (p : Proj (Matrix κ κ A) ι) (i j : ι) (r s : κ) :
    (flattenProj p).val (Sum.inr (i, r)) (Sum.inl (j, s)) = p.val (Sum.inr i) (Sum.inl j) r s := rfl

omit [DecidableEq ι] in
@[simp] theorem flattenProj_apply_inr_inr (p : Proj (Matrix κ κ A) ι) (i j : ι) (r s : κ) :
    (flattenProj p).val (Sum.inr (i, r)) (Sum.inr (j, s)) = p.val (Sum.inr i) (Sum.inr j) r s := rfl

@[simp] theorem flattenProj_reference :
    flattenProj (reference (Matrix κ κ A) ι) = reference A (ι × κ) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (⟨i, r⟩ | ⟨i, r⟩) (⟨j, s⟩ | ⟨j, s⟩) <;>
    by_cases h : i = j <;> simp [reference, Spec.base, Matrix.one_apply, Prod.mk.injEq, h]

omit [DecidableEq ι] in
theorem continuous_flattenProj : Continuous (flattenProj (A := A) (ι := ι) (κ := κ)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  rintro (⟨i, r⟩ | ⟨i, r⟩) (⟨j, s⟩ | ⟨j, s⟩) <;>
    exact (Continuous.matrix_elem (Continuous.matrix_elem continuous_subtype_val _ _) _ _)

omit [DecidableEq ι] in
theorem continuous_unflattenProj : Continuous (flattenProj (A := A) (ι := ι) (κ := κ)).symm := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  rintro (i | i) (j | j) <;> apply continuous_matrix <;> intro r s <;>
    exact (Continuous.matrix_elem continuous_subtype_val _ _)

def flattenProjHomeomorph : Proj (Matrix κ κ A) ι ≃ₜ Proj A (ι × κ) :=
  ⟨flattenProj, continuous_flattenProj, continuous_unflattenProj⟩

omit [DecidableEq ι] [DecidableEq τ] in
theorem flattenProj_relabel (e : ι ≃ τ) (p : Proj (Matrix κ κ A) ι) :
    flattenProj (relabel e p) = relabel (Equiv.prodCongr e (Equiv.refl κ)) (flattenProj p) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (⟨i, r⟩ | ⟨i, r⟩) (⟨j, s⟩ | ⟨j, s⟩) <;> rfl

omit [DecidableEq ι] [DecidableEq τ] in
theorem flattenProj_blockSum (p : Proj (Matrix κ κ A) ι) (q : Proj (Matrix κ κ A) τ) :
    relabel (Equiv.sumProdDistrib ι τ κ) (flattenProj (blockSum p q)) =
      blockSum (flattenProj p) (flattenProj q) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro ((⟨i, r⟩ | ⟨i, r⟩) | (⟨i, r⟩ | ⟨i, r⟩))
    ((⟨j, s⟩ | ⟨j, s⟩) | (⟨j, s⟩ | ⟨j, s⟩)) <;> rfl

open GenLoop

def flattenCube {N : Type} (p : Cubes (Matrix κ κ A) ι N) : Cubes A (ι × κ) N :=
  ⟨⟨fun x => flattenProj (p x), continuous_flattenProj.comp p.val.continuous⟩,
    fun x hx => (congrArg flattenProj (p.property x hx)).trans flattenProj_reference⟩

theorem flattenCube_homotopic {N : Type} {p q : Cubes (Matrix κ κ A) ι N}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (flattenCube p) (flattenCube q) :=
  ContinuousMap.HomotopicRel.comp_continuousMap h ⟨flattenProj, continuous_flattenProj⟩

end Bost.TopK
