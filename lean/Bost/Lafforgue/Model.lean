module

public import Bost.Lafforgue.Geometry.SymGroup
public import Bost.Lafforgue.Geometry.Log
public import Bost.LieQuotient.Space
public import Bost.LieQuotient.Orthogonal

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Bost.Lafforgue

open Bost.LieQuotient Bost.Lafforgue.Geometry

variable {H : Type*} [Group H] [TopologicalSpace H]

def modelSymGroup (M : SymmetricModel H) : SymGroup (Fin M.n) where
  G := M.G
  isClosed_G := M.isClosed_G
  transpose_mem := M.transpose_mem
  exp_smul_mem := M.exp_smul_mem

theorem continuous_toG (M : SymmetricModel H) : Continuous M.toG :=
  M.continuous_ρ.subtype_mk _

theorem exp_mul_exp_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

theorem exp_neg_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel,
    NormedSpace.exp_zero]

noncomputable def expUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) : GL ι ℝ :=
  ⟨NormedSpace.exp X, NormedSpace.exp (-X), exp_mul_exp_neg X, exp_neg_mul_exp X⟩

theorem continuous_expUnit_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    Continuous fun s : ℝ => expUnit (s • B) := by
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · exact (contDiff_matexp (n := 0)).continuous.comp (continuous_id.smul continuous_const)
  · exact (contDiff_matexp (n := 0)).continuous.comp (continuous_id.smul continuous_const).neg

theorem expUnit_mem_component (M : SymmetricModel H) {B : Matrix (Fin M.n) (Fin M.n) ℝ}
    (hmem : ∀ s : ℝ, expUnit (s • B) ∈ M.G) :
    expUnit B ∈ connectedComponentIn (M.G : Set (GL (Fin M.n) ℝ)) 1 := by
  have hpre : IsPreconnected ((fun s : ℝ => expUnit (s • B)) '' Set.Icc 0 1) :=
    isPreconnected_Icc.image _ (continuous_expUnit_smul B).continuousOn
  have hsub : (fun s : ℝ => expUnit (s • B)) '' Set.Icc 0 1 ⊆ (M.G : Set (GL (Fin M.n) ℝ)) := by
    rintro _ ⟨s, -, rfl⟩
    exact hmem s
  have h0 : (1 : GL (Fin M.n) ℝ) ∈ (fun s : ℝ => expUnit (s • B)) '' Set.Icc 0 1 := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, Units.ext ?_⟩
    simp [expUnit]
  have h1 : expUnit B ∈ (fun s : ℝ => expUnit (s • B)) '' Set.Icc 0 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  exact hpre.subset_connectedComponentIn h0 hsub h1

theorem exists_toG_mul_orthogonal (M : SymmetricModel H) (g : M.G) :
    ∃ h : H, ∃ k : M.G, (k : GL (Fin M.n) ℝ) ∈ orthogonalGL M.n ∧ M.toG h * k = g := by
  set gm : Matrix (Fin M.n) (Fin M.n) ℝ := ((g : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ)
    with hgm
  have hgu : IsUnit gm := (g : GL (Fin M.n) ℝ).isUnit
  obtain ⟨t, ht, htm⟩ := M.transpose_mem g g.2
  have hP : IsPosM (gm * gmᵀ) := isPosM_mul_transpose hgu
  set A := logm (gm * gmᵀ) with hAdef
  have hA : Aᵀ = A := logm_transpose _
  have hexpA : NormedSpace.exp A = gm * gmᵀ := exp_logm hP
  have hmemA : ∃ p ∈ M.G, (p : Matrix (Fin M.n) (Fin M.n) ℝ) = NormedSpace.exp A :=
    ⟨(g : GL (Fin M.n) ℝ) * t, M.G.mul_mem g.2 ht, by rw [Units.val_mul, htm, hexpA]⟩
  set B : Matrix (Fin M.n) (Fin M.n) ℝ := (1 / 2 : ℝ) • A with hB
  have hmem : ∀ s : ℝ, expUnit (s • B) ∈ M.G := by
    intro s
    obtain ⟨p, hp, hpv⟩ := M.exp_smul_mem A hA hmemA (s * (1 / 2))
    have : p = expUnit (s • B) := by
      refine Units.ext ?_
      rw [hpv, hB, smul_smul]
      rfl
    exact this ▸ hp
  have hcomp := expUnit_mem_component M hmem
  obtain ⟨h, hh⟩ := M.component_subset (by simpa using hcomp)
  have hBsym : Bᵀ = B := by rw [hB, Matrix.transpose_smul, hA]
  have hq : NormedSpace.exp B * NormedSpace.exp B = gm * gmᵀ := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl B), hB, ← add_smul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul, hexpA]
  have hqT : (NormedSpace.exp B)ᵀ = NormedSpace.exp B := exp_transpose_eq hBsym
  refine ⟨h, (M.toG h)⁻¹ * g, ?_, ?_⟩
  · have hρ : ((M.toG h : M.G) : GL (Fin M.n) ℝ) = expUnit B := hh
    rw [mem_orthogonalGL]
    have hval : ((((M.toG h)⁻¹ * g : M.G) : GL (Fin M.n) ℝ) : Matrix (Fin M.n) (Fin M.n) ℝ) =
        NormedSpace.exp (-B) * gm := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, hρ]
      rfl
    have hnegsym : (-B)ᵀ = -B := by rw [Matrix.transpose_neg, hBsym]
    rw [hval, Matrix.transpose_mul, exp_transpose_eq hnegsym]
    have hX : (NormedSpace.exp (-B) * NormedSpace.exp (-B)) * (gm * gmᵀ) = 1 := by
      rw [← hq, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (-B)) (NormedSpace.exp B),
        exp_neg_mul_exp, Matrix.one_mul, exp_neg_mul_exp]
    have hX' : (NormedSpace.exp (-B) * NormedSpace.exp (-B) * gm) * gmᵀ = 1 := by
      rw [Matrix.mul_assoc (NormedSpace.exp (-B) * NormedSpace.exp (-B)) gm gmᵀ]
      exact hX
    have hY := mul_eq_one_comm.mp hX'
    calc gmᵀ * NormedSpace.exp (-B) * (NormedSpace.exp (-B) * gm)
        = gmᵀ * (NormedSpace.exp (-B) * NormedSpace.exp (-B) * gm) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := hY
  · exact mul_inv_cancel_left _ _

end Bost.Lafforgue
