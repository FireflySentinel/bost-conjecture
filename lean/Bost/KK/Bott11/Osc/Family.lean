module

public import Bost.KK.Bott11.Osc.Graph

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction Topology
open ContinuousLinearMap MeasureTheory Filter Bost.Amenable

namespace Bost.KK.Bott11.Osc

def lam (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

theorem lam_pos (t : ℝ) : 0 < lam t := Real.sqrt_pos.mpr (by positivity)

theorem lam_sq (t : ℝ) : lam t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

def qFamily (t : ℝ) : HZ →L[ℝ] HZ := resolvent (lam t) (lam_pos t)

def rFamily (t : ℝ) : HZ →L[ℝ] HZ := resolventD (lam t) (lam_pos t)

theorem norm_shift_le {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis I ℝ E) (τ : I → I) (hτ : Function.Injective τ) (w : I → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) : ‖shift b τ hτ w C hC hw‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  change ‖b.repr.symm (lpShift τ hτ w C hC hw (b.repr x))‖ ≤ _
  rw [b.repr.symm.norm_map, ← b.repr.norm_map x]
  exact (lpShift τ hτ w C hC hw).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ hC _) _

theorem norm_ladder_le (g : Profile) : ‖ladder g‖ ≤ g.bound + g.bound :=
  (norm_add_le _ _).trans (add_le_add (norm_shift_le _ _ _ _ _ _ _)
    (norm_shift_le _ _ _ _ _ _ _))

theorem norm_qFamily_le (t : ℝ) : ‖qFamily t‖ ≤ (1 + t ^ 2)⁻¹ := by
  rw [← lam_sq]
  exact norm_shift_le _ _ _ _ _ _ _

theorem norm_rFamily_le (t : ℝ) : ‖rFamily t‖ ≤ 2 := by
  refine (norm_ladder_le _).trans ?_
  change (lam t)⁻¹ + (lam t)⁻¹ ≤ 2
  have h : 1 ≤ lam t := by
    nlinarith [lam_sq t, lam_pos t, sq_nonneg t]
  have := inv_le_one_of_one_le₀ h
  linarith

theorem resolvent_difference (t u : ℝ) (i : Index) :
    (lam t ^ 2 + energy i)⁻¹ - (lam u ^ 2 + energy i)⁻¹ =
      (u ^ 2 - t ^ 2) * ((lam t ^ 2 + energy i)⁻¹ * (lam u ^ 2 + energy i)⁻¹) := by
  have ht := denom_ne (lam t) (lam_pos t) i
  have hu := denom_ne (lam u) (lam_pos u) i
  rw [lam_sq] at ht ⊢
  rw [lam_sq] at hu ⊢
  field_simp
  ring

theorem qFamily_difference (t u : ℝ) :
    qFamily t - qFamily u = (u ^ 2 - t ^ 2) • (qFamily t * qFamily u) := by
  refine ContinuousLinearMap.ext fun x => repr_ext basis fun i => ?_
  have h : basis.repr ((qFamily t - qFamily u) x) i =
      basis.repr (qFamily t x) i - basis.repr (qFamily u x) i := by
    change basis.repr (qFamily t x - qFamily u x) i = _
    rw [map_sub]
    rfl
  have h' : basis.repr (((u ^ 2 - t ^ 2) • (qFamily t * qFamily u)) x) i =
      (u ^ 2 - t ^ 2) * basis.repr (qFamily t (qFamily u x)) i := by
    change basis.repr ((u ^ 2 - t ^ 2) • qFamily t (qFamily u x)) i = _
    rw [map_smul]
    rfl
  rw [h, h', qFamily, qFamily, repr_resolvent, repr_resolvent, repr_resolvent, repr_resolvent,
    ← sub_mul, resolvent_difference]
  ring

theorem rFamily_difference (t u : ℝ) :
    rFamily t - rFamily u = (u ^ 2 - t ^ 2) • (rFamily t * qFamily u) := by
  refine ext_basis fun i => ?_
  change rFamily t (basis i) - rFamily u (basis i) =
    (u ^ 2 - t ^ 2) • rFamily t (qFamily u (basis i))
  rw [qFamily, resolvent_basis, map_smul, rFamily, rFamily, resolventD_basis, resolventD_basis,
    smul_smul, smul_smul, ← sub_smul, resolvent_difference]
  congr 1
  ring

theorem continuous_of_difference (f : ℝ → HZ →L[ℝ] HZ) (C : ℝ)
    (h : ∀ t u, ‖f t - f u‖ ≤ |u ^ 2 - t ^ 2| * C) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun u => h u t) ?_)
  have hc : Continuous fun u : ℝ => |t ^ 2 - u ^ 2| * C := by fun_prop
  simpa using hc.tendsto t

theorem continuous_qFamily : Continuous qFamily := by
  refine continuous_of_difference _ 1 fun t u => ?_
  rw [qFamily_difference, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h (t : ℝ) : ‖qFamily t‖ ≤ 1 :=
    (norm_qFamily_le t).trans (inv_le_one_of_one_le₀ (by nlinarith))
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul (h t) (h u) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem continuous_rFamily : Continuous rFamily := by
  refine continuous_of_difference _ 2 fun t u => ?_
  rw [rFamily_difference, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h : ‖qFamily u‖ ≤ 1 :=
    (norm_qFamily_le u).trans (inv_le_one_of_one_le₀ (by nlinarith))
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul (norm_rFamily_le t) h (norm_nonneg _) zero_le_two).trans_eq (mul_one 2)

theorem integrable_qFamily : Integrable qFamily :=
  integrable_inv_one_add_sq.mono' continuous_qFamily.aestronglyMeasurable
    (ae_of_all _ norm_qFamily_le)

end Bost.KK.Bott11.Osc
