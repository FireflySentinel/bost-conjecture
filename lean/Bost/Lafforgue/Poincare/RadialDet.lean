module

public import Bost.Lafforgue.Poincare.Geom
public import Mathlib.Analysis.InnerProductSpace.Orientation

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

theorem abs_det_le_pow_of_apply_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V →L[ℝ] V) (w : V) (hw : w ≠ 0) (hL : L w = w) :
    |LinearMap.det (L : V →ₗ[ℝ] V)| ≤ ‖L‖ ^ (Module.finrank ℝ V - 1) := by
  have : Nontrivial V := ⟨⟨w, 0, hw⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ V = m + 1 :=
    ⟨Module.finrank ℝ V - 1, (Nat.succ_pred_eq_of_pos Module.finrank_pos).symm⟩
  set u : V := (‖w‖⁻¹ : ℝ) • w with hu
  have hnu : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hLu : L u = u := by rw [hu, map_smul, hL]
  have hv : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict fun _ => u) :=
    ⟨fun _ => hnu, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hm])
  have hb0 : b 0 = u := hb 0 rfl
  have : Fact (Module.finrank ℝ V = m + 1) := ⟨hm⟩
  have hdet : LinearMap.det (L : V →ₗ[ℝ] V) = b.toBasis.det (fun i => L (b i)) := by
    have := b.toBasis.det_comp (L : V →ₗ[ℝ] V) b.toBasis
    rw [Module.Basis.det_self, mul_one] at this
    rw [← this]
    rfl
  have hhad : |b.toBasis.det (fun i => L (b i))| ≤ ∏ i : Fin (m + 1), ‖L (b i)‖ := by
    rw [← (b.toBasis.orientation).volumeForm_robust' b]
    exact (b.toBasis.orientation).abs_volumeForm_apply_le _
  rw [hdet, hm, Nat.add_sub_cancel]
  refine hhad.trans ?_
  rw [Fin.prod_univ_succ, hb0, hLu, hnu, one_mul]
  calc ∏ i : Fin m, ‖L (b i.succ)‖ ≤ ∏ _i : Fin m, ‖L‖ := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        calc ‖L (b i.succ)‖ ≤ ‖L‖ * ‖b i.succ‖ := L.le_opNorm _
          _ = ‖L‖ := by rw [b.orthonormal.1, mul_one]
    _ = ‖L‖ ^ m := by simp

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem abs_det_frame_le_mul (A : V) (hA : A ≠ 0) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    |LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V)| ≤
      (t * Real.sinh (Real.sqrt C.curv * ‖A‖) / Real.sinh (Real.sqrt C.curv * (t * ‖A‖))) ^
          (Module.finrank ℝ V - 1) *
        |LinearMap.det ((C.frame (t • A) : V →L[ℝ] V) : V →ₗ[ℝ] V)| := by
  set L : V →L[ℝ] V := (C.frame A : V →L[ℝ] V).comp ((C.frame (t • A)).symm : V →L[ℝ] V) with hLdef
  have ht0 : t ≠ 0 := ht.1.ne'
  have hsymm : (C.frame (t • A)).symm A = A := by
    have h1 : (C.frame (t • A)).symm (t • A) = t • A :=
      (ContinuousLinearEquiv.symm_apply_eq _).2 (C.frame_self _).symm
    rw [map_smul] at h1
    exact smul_right_injective V ht0 h1
  have hLA : L A = A := by
    simp only [hLdef, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      Function.comp_apply, hsymm, C.frame_self]
  have hcomp : (C.frame A : V →L[ℝ] V) = L.comp (C.frame (t • A) : V →L[ℝ] V) := by
    ext x
    simp [hLdef]
  have hdet : LinearMap.det ((C.frame A : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      LinearMap.det (L : V →ₗ[ℝ] V) *
        LinearMap.det ((C.frame (t • A) : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
    rw [hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  rw [hdet, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_det_le_pow_of_apply_eq L A hA hLA).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (C.norm_frame_smul_symm_le A t ht hA) _

end Chart

end Bost.Lafforgue
