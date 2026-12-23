module

public import Bost.Almost.DiracPhaseContinuity
public import Bost.Analytic.CompactStrongDual
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

@[expose] public section

noncomputable section
open Set Filter Topology LinearPMap ContinuousLinearMap

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (U : Q →* unitary (E →L[ℂ] E))

def unitaryConjugate : Q →* ((E →L[ℂ] E) ≃⋆ₐ[ℂ] (E →L[ℂ] E)) :=
  (Unitary.conjStarAlgAut ℂ (E →L[ℂ] E)).comp U

omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem unitaryConjugate_apply (g : Q) (B : E →L[ℂ] E) :
    unitaryConjugate U g B = (U g : E →L[ℂ] E)*B*star (U g : E →L[ℂ] E) := rfl

theorem continuous_unitaryConjugate_of_one (B : E →L[ℂ] E)
    (h : Tendsto (fun g => unitaryConjugate U g B) (𝓝 1) (𝓝 B)) :
    Continuous (fun g => unitaryConjugate U g B) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have h₁ : Tendsto (fun x => g⁻¹*x) (𝓝 g) (𝓝 1) := by
    have hc : Continuous fun x => g⁻¹*x := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using hc.tendsto g
  let φ := unitaryConjugate U g
  have hi := NonUnitalStarAlgHom.isometry φ φ.injective
  have h₂ := (hi.continuous.tendsto B).comp (h.comp h₁)
  refine h₂.congr fun x => ?_
  change φ (unitaryConjugate U (g⁻¹*x) B) = unitaryConjugate U x B
  change (unitaryConjugate U g * unitaryConjugate U (g⁻¹*x)) B = _
  rw [← map_mul,mul_inv_cancel_left]

private theorem norm_conjugate_bound {A : Type*} [NormedRing A] [StarRing A] [NormedStarGroup A]
    (V P : A) (hP : IsSelfAdjoint P) (hn : ‖V‖ ≤ 1) :
    ‖V*P*star V-P‖ ≤ 2*‖(V-1)*P‖ := by
  have h₁ : P*(star V-1) = star ((V-1)*P) := by rw [star_mul,star_sub,hP.star_eq,star_one]
  have h₂ : V*P*star V-P = (V-1)*P*star V+P*(star V-1) := by noncomm_ring
  rw [h₂,h₁]
  refine (norm_add_le _ _).trans ?_
  rw [norm_star,two_mul]
  have hV : ‖star V‖ ≤ 1 := (norm_star _).le.trans hn
  exact add_le_add ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hV)) le_rfl

theorem continuous_unitaryConjugate_compact (P : E →L[ℂ] E) (hP : IsSelfAdjoint P) (hK : IsCompactOperator P)
    (hn : ∀ g, ‖(U g : E →L[ℂ] E)‖ ≤ 1) (hStrong : ∀ x : E, Continuous fun g => (U g : E →L[ℂ] E) x) :
    Continuous (fun g => unitaryConjugate U g P) := by
  let A (g : Q) : E →L[ℂ] E := (U g : E →L[ℂ] E)-1
  have hA (g : Q) : ‖A g‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (hn g) ContinuousLinearMap.norm_id_le).trans_eq (by norm_num))
  have hS (x : E) : Tendsto (fun g => A g x) (𝓝 1) (𝓝 0) := by
    have h := ((hStrong x).tendsto (1 : Q)).sub_const x
    simpa only [A,_root_.sub_apply,_root_.one_apply_eq_self,map_one,OneMemClass.coe_one,sub_self] using h
  have hL := (compact_strong_left P hK A (.of_forall hA) hS).norm
  rw [norm_zero] at hL
  have h := hL.const_mul (2 : ℝ)
  rw [mul_zero] at h
  apply continuous_unitaryConjugate_of_one U P
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually_lt_const hε] with g hg
  rw [dist_eq_norm]
  exact (norm_conjugate_bound (U g : E →L[ℂ] E) P hP (hn g)).trans_lt hg

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)

theorem continuous_unitaryConjugate_btr (Z : Q → E →L[ℂ] E) (hn : ∀ g, ‖(U g : E →L[ℂ] E)‖ ≤ 1)
    (hZ : Tendsto (fun g => ‖Z g‖) (𝓝 1) (𝓝 0))
    (h : ∀ g x, x ∈ T.domain → (U g : E →L[ℂ] E) x ∈ T.domain ∧
      tot T ((U g : E →L[ℂ] E) x)- (U g : E →L[ℂ] E) (tot T x) = Z g x) :
    Continuous (fun g => unitaryConjugate U g (btr hT)) := by
  let B := btr hT
  apply continuous_unitaryConjugate_of_one U B
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hSmall := hZ.const_mul (2 : ℝ)
  rw [mul_zero] at hSmall
  filter_upwards [hSmall.eventually_lt_const hε] with g hg
  let V := (U g : E →L[ℂ] E)
  have hB : ‖B*V-V*B‖ ≤ 2*‖Z g‖ := btr_intertwine_norm_le hT hT
    (fun x hx => (h g x hx).1) (fun x hx => (h g x hx).2)
  have hv : V*star V=1 := (Unitary.mem_iff.mp (U g).property).2
  have he : V*B*star V-B = (V*B-B*V)*star V := by rw [sub_mul,mul_assoc B V (star V),hv,mul_one]
  rw [dist_eq_norm,unitaryConjugate_apply,he]
  refine (norm_mul_le _ _).trans_lt ?_
  rw [norm_sub_rev,norm_star]
  exact ((mul_le_of_le_one_right (norm_nonneg _) (hn g)).trans hB).trans_lt hg

end Bost.Lafforgue.Dirac
