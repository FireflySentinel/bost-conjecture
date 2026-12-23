module

public import Bost.KK.Bott11.Osc.ConnectionResolvent
public import Bost.KK.Bott11.Osc.Family
public import Bost.KK.BottResolvent
public import Bost.KK.Bott11.DiracCompact

@[expose] public section

noncomputable section
open scoped ENNReal InnerProductSpace BoundedContinuousFunction ContDiff ZeroAtInfty Topology
open MeasureTheory Filter ContinuousLinearMap Bost.KK.BottDirac

namespace Bost.KK.Bott11.Osc

set_option backward.isDefEq.respectTransparency false

theorem abs_sig (i : Fin 2) : |sig i| = 1 := by
  rw [sig, abs_pow, abs_neg, abs_one, one_pow]

def alphaFamily (i : Fin 2) (t : ℝ) : Plane.SOp ℝ := sig i • Plane.diracR (lam t) (lam_pos t)

theorem difference_eq (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) (t : ℝ) :
    BottResolvent.difference (𝕜 := ℝ) (alphaFamily i) rFamily (connT i ε φ) t =
      (lam t ^ 2) • (qFamily t).comp ((connK i ε φ).comp
          (Plane.diracQ (lam t) (lam_pos t))) -
        (rFamily t).comp ((connK i ε φ).comp (alphaFamily i t)) := by
  have key := BottResolvent.identity (𝕜 := ℝ) (H := Plane.HS ℝ) (V := HZ) (lam t ^ 2)
    (Plane.diracQ (lam t) (lam_pos t)) (alphaFamily i t) (qFamily t) (rFamily t) (connT i ε φ)
    (connK i ε φ) (hQ_identity i ε φ h (lam t) (lam_pos t))
    (hR_identity i ε φ h (lam t) (lam_pos t))
  exact key

theorem norm_alphaFamily_le (i : Fin 2) (t : ℝ) : ‖alphaFamily i t‖ ≤ 4 / lam t := by
  rw [alphaFamily, norm_smul, Real.norm_eq_abs, abs_sig, one_mul]
  exact Plane.diracR_norm (lam t) (lam_pos t)

theorem norm_rFamily_lam (t : ℝ) : ‖rFamily t‖ ≤ 2 / lam t := by
  refine (norm_ladder_le _).trans ?_
  change (lam t)⁻¹ + (lam t)⁻¹ ≤ 2 / lam t
  rw [div_eq_mul_inv, two_mul]

theorem norm_difference_le (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) (t : ℝ) :
    ‖BottResolvent.difference (𝕜 := ℝ) (alphaFamily i) rFamily (connT i ε φ) t‖ ≤
      (10 * ‖connK i ε φ‖) * (BottResolvent.scale t)⁻¹ := by
  have hl := lam_pos t
  have hs : BottResolvent.scale t = lam t ^ 2 := (lam_sq t).symm
  have hq : ‖qFamily t‖ ≤ (lam t ^ 2)⁻¹ := by
    rw [lam_sq]
    exact norm_qFamily_le t
  have h1 : ‖(qFamily t).comp ((connK i ε φ).comp (Plane.diracQ (lam t) (lam_pos t)))‖ ≤
      (lam t ^ 2)⁻¹ * (‖connK i ε φ‖ * (2 / lam t ^ 2)) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hq
      ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        (Plane.diracQ_norm (lam t) (lam_pos t)) (norm_nonneg _)))
      (norm_nonneg _) (by positivity))
  have h2 : ‖(rFamily t).comp ((connK i ε φ).comp (alphaFamily i t))‖ ≤
      (2 / lam t) * (‖connK i ε φ‖ * (4 / lam t)) :=
    (opNorm_comp_le _ _).trans (mul_le_mul (norm_rFamily_lam t)
      ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        (norm_alphaFamily_le i t) (norm_nonneg _)))
      (norm_nonneg _) (by positivity))
  rw [difference_eq i ε φ h t, hs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2).trans_eq ?_
  field_simp
  ring

theorem difference_compact (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) (t : ℝ) :
    IsCompactOperator
      (BottResolvent.difference (𝕜 := ℝ) (alphaFamily i) rFamily (connT i ε φ) t) := by
  have h1 : IsCompactOperator ((connK i ε φ).comp (Plane.diracQ (lam t) (lam_pos t))) :=
    connK_compact i ε φ _ fun N χ hχ => compact_tensor_Q N χ hχ (lam t) (lam_pos t)
  have h2 : IsCompactOperator ((connK i ε φ).comp (Plane.diracR (lam t) (lam_pos t))) :=
    connK_compact i ε φ _ fun N χ hχ => compact_tensor_R N χ hχ (lam t) (lam_pos t)
  have h3 : IsCompactOperator ((connK i ε φ).comp (alphaFamily i t)) := by
    rw [alphaFamily, comp_smul]
    exact h2.smul (sig i)
  rw [difference_eq i ε φ h t]
  exact ((h1.clm_comp (qFamily t)).smul (lam t ^ 2)).sub (h3.clm_comp (rFamily t))

theorem continuous_alphaFamily (i : Fin 2) : Continuous (alphaFamily i) :=
  Plane.continuous_diracR.const_smul (sig i)

theorem cutoff_alphaFamily (i : Fin 2) (x : Plane.HS ℝ) :
    Tendsto (fun b : ℝ => BottResolvent.cutoff (𝕜 := ℝ) (alphaFamily i) b x) atTop
      (𝓝 ((sig i • Plane.F ℝ) x)) := by
  have h : (fun b : ℝ => BottResolvent.cutoff (𝕜 := ℝ) (alphaFamily i) b x) =
      fun b : ℝ => sig i • BottResolvent.cutoff (𝕜 := ℝ)
        (fun t => Plane.diracR (lam t) (lam_pos t)) b x := by
    funext b
    have e : BottResolvent.cutoff (𝕜 := ℝ) (alphaFamily i) b =
        sig i • BottResolvent.cutoff (𝕜 := ℝ) (fun t => Plane.diracR (lam t) (lam_pos t)) b := by
      unfold BottResolvent.cutoff alphaFamily
      rw [intervalIntegral.integral_smul, smul_comm]
    rw [e]
    rfl
  rw [h]
  exact (Plane.cutoff_diracR x).const_smul (sig i)

theorem commutator_compact_parity (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) :
    IsCompactOperator (operator.comp (connT i ε φ) -
      (connT i ε φ).comp (sig i • Plane.F ℝ)) :=
  BottResolvent.connection_compact (𝕜 := ℝ) (H := Plane.HS ℝ) (V := HZ) (alphaFamily i) rFamily
    (sig i • Plane.F ℝ) operator (connT i ε φ) (continuous_alphaFamily i) continuous_rFamily
    (cutoff_alphaFamily i) cutoff_strong (10 * ‖connK i ε φ‖) (norm_difference_le i ε φ h)
    (difference_compact i ε φ h)

theorem reflection_square : Plane.reflection ℝ * Plane.reflection ℝ = 1 := by
  rw [Plane.reflection, Plane.tensorMat_mul, one_mul, Plane.reflect_square,
    Plane.tensorMat_one_one]

def connGap (i : Fin 2) : Plane.HS ℝ →L[ℝ] HZ :=
  operator.comp (productInj i) - sig i • (productInj i).comp (Plane.F ℝ)

theorem rep_eq (ψ : Plane.Euc →ᵇ ℝ) :
    Plane.rep ℝ ψ = Plane.tensorMat ℝ 1 (Plane.mulOp ψ) := by rfl

theorem gap_compact_parity (i ε : Fin 2) (φ : CompactC1) (h : Parity ε φ) :
    IsCompactOperator ((connGap i).comp (Plane.rep ℝ (valueB φ))) := by
  have hm := commutator_compact_parity i ε φ h
  have hv : Plane.Vanishes (valueB φ) := Plane.compactSupport_vanishes _ φ.support
  have hp : Plane.mirrored ℝ (valueB φ) = sig ε • valueB φ := by
    ext x
    exact h x
  fin_cases ε
  · have hT : connT i 0 φ = (productInj i).comp (Plane.rep ℝ (valueB φ)) := by
      change (productInj i).comp (Plane.tensorMat ℝ 1 (Plane.mulOp (valueB φ)) * 1) = _
      rw [mul_one, rep_eq]
    have he : Plane.mirrored ℝ (valueB φ) = valueB φ := by
      rw [hp]
      change (1 : ℝ) • valueB φ = valueB φ
      rw [one_smul]
    have hc := Plane.F_rep_compact ℝ (valueB φ) hv he
    have e : (connGap i).comp (Plane.rep ℝ (valueB φ)) =
        (operator.comp (connT i 0 φ) - (connT i 0 φ).comp (sig i • Plane.F ℝ)) -
          sig i • (productInj i).comp
            (Plane.F ℝ * Plane.rep ℝ (valueB φ) - Plane.rep ℝ (valueB φ) * Plane.F ℝ) := by
      rw [hT]
      refine ContinuousLinearMap.ext fun x => ?_
      change operator (productInj i (Plane.rep ℝ (valueB φ) x)) -
          sig i • productInj i (Plane.F ℝ (Plane.rep ℝ (valueB φ) x)) =
        (operator (productInj i (Plane.rep ℝ (valueB φ) x)) -
          productInj i (Plane.rep ℝ (valueB φ) (sig i • Plane.F ℝ x))) -
          sig i • productInj i (Plane.F ℝ (Plane.rep ℝ (valueB φ) x) -
            Plane.rep ℝ (valueB φ) (Plane.F ℝ x))
      rw [map_smul, map_smul, map_sub, smul_sub]
      abel
    rw [e]
    exact hm.sub ((hc.clm_comp (productInj i)).smul (sig i))
  · have hT : connT i 1 φ =
        (productInj i).comp (Plane.rep ℝ (valueB φ) * Plane.reflection ℝ) := by
      rfl
    have ho : Plane.mirrored ℝ (valueB φ) = -valueB φ := by
      rw [hp]
      change (-1 : ℝ) ^ 1 • valueB φ = -valueB φ
      rw [pow_one]
      exact neg_one_smul ℝ (valueB φ)
    have hc := Plane.F_rep_reflection_compact ℝ (valueB φ) hv ho
    have e : (connGap i).comp (Plane.rep ℝ (valueB φ)) =
        (operator.comp (connT i 1 φ) - (connT i 1 φ).comp (sig i • Plane.F ℝ)).comp
            (Plane.reflection ℝ) -
          sig i • (productInj i).comp
            ((Plane.F ℝ * (Plane.rep ℝ (valueB φ) * Plane.reflection ℝ) -
              Plane.rep ℝ (valueB φ) * Plane.reflection ℝ * Plane.F ℝ).comp
                (Plane.reflection ℝ)) := by
      rw [hT]
      refine ContinuousLinearMap.ext fun x => ?_
      have hr (y : Plane.HS ℝ) : Plane.reflection ℝ (Plane.reflection ℝ y) = y :=
        DFunLike.congr_fun reflection_square y
      change operator (productInj i (Plane.rep ℝ (valueB φ) x)) -
          sig i • productInj i (Plane.F ℝ (Plane.rep ℝ (valueB φ) x)) =
        (operator (productInj i (Plane.rep ℝ (valueB φ)
            (Plane.reflection ℝ (Plane.reflection ℝ x)))) -
          productInj i (Plane.rep ℝ (valueB φ) (Plane.reflection ℝ
            (sig i • Plane.F ℝ (Plane.reflection ℝ x))))) -
          sig i • productInj i (Plane.F ℝ (Plane.rep ℝ (valueB φ)
              (Plane.reflection ℝ (Plane.reflection ℝ x))) -
            Plane.rep ℝ (valueB φ) (Plane.reflection ℝ (Plane.F ℝ (Plane.reflection ℝ x))))
      rw [hr, map_smul, map_smul, map_smul, map_sub, smul_sub]
      abel
    rw [e]
    exact (hm.comp_clm (Plane.reflection ℝ)).sub
      (((hc.comp_clm (Plane.reflection ℝ)).clm_comp (productInj i)).smul (sig i))

def repCLM : (Plane.Euc →ᵇ ℝ) →L[ℝ] Plane.SOp ℝ :=
  (Plane.repHom ℝ).toLinearMap.mkContinuous 2 fun ψ => by
    change ‖Plane.tensorMat ℝ 1 (Plane.mulOp ψ)‖ ≤ 2 * ‖ψ‖
    refine (Plane.tensorMat_norm_le _ _).trans ?_
    have h : (∑ i : Plane.Spin, ∑ j : Plane.Spin,
        ‖(1 : Matrix Plane.Spin Plane.Spin ℝ) i j‖) = 2 := by
      simp [Fin.sum_univ_two]
      norm_num
    rw [h]
    exact mul_le_mul_of_nonneg_left (Plane.mulOp_norm ψ) zero_le_two

def halfFun (c : ℝ) (g : Plane.Euc → ℝ) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    CompactC1 where
  toFun x := (g x + c * g (Plane.mirror x)) / 2
  smooth := by
    have h : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    exact (h.add (contDiff_const.mul
      (h.comp Plane.mirror.toContinuousLinearEquiv.contDiff))).div_const 2
  support := by
    have h : HasCompactSupport fun x => g (Plane.mirror x) :=
      hs.comp_homeomorph Plane.mirror.toContinuousLinearEquiv.toHomeomorph
    have h' : HasCompactSupport fun x => g x + c * g (Plane.mirror x) :=
      hs.add (h.comp_left (g := fun y => c * y) (mul_zero c))
    exact h'.comp_left (g := fun y => y / 2) (zero_div 2)

theorem gap_compact (i : Fin 2) (ψ : Plane.Euc →ᵇ ℝ) (hψ : Plane.Vanishes ψ) :
    IsCompactOperator ((connGap i).comp (Plane.rep ℝ ψ)) := by
  let K : Set (Plane.Euc →ᵇ ℝ) := {χ | IsCompactOperator ((connGap i).comp (repCLM χ))}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator.preimage
    ((compL ℝ (Plane.HS ℝ) (Plane.HS ℝ) HZ (connGap i)).continuous.comp repCLM.continuous)
  change ψ ∈ K
  apply hK.closure_subset
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  obtain ⟨g, hg1, hg2, hg3⟩ := Plane.vanishes_approx ψ hψ (δ / 2) (half_pos hδ)
  refine ⟨g, ?_, by rw [dist_eq_norm]; exact hg3.trans_lt (half_lt_self hδ)⟩
  let e := halfFun 1 g hg2 hg1
  let o := halfFun (-1) g hg2 hg1
  have he : Parity 0 e := fun x => by
    change (g (Plane.mirror x) + 1 * g (Plane.mirror (Plane.mirror x))) / 2 =
      (-1 : ℝ) ^ 0 * ((g x + 1 * g (Plane.mirror x)) / 2)
    rw [Plane.mirror_mirror]
    ring
  have ho : Parity 1 o := fun x => by
    change (g (Plane.mirror x) + (-1) * g (Plane.mirror (Plane.mirror x))) / 2 =
      (-1 : ℝ) ^ 1 * ((g x + (-1) * g (Plane.mirror x)) / 2)
    rw [Plane.mirror_mirror]
    ring
  have hsum : g = valueB e + valueB o := by
    ext x
    change g x = (g x + 1 * g (Plane.mirror x)) / 2 + (g x + (-1) * g (Plane.mirror x)) / 2
    ring
  change IsCompactOperator ((connGap i).comp (repCLM g))
  rw [hsum, map_add, comp_add]
  exact (gap_compact_parity i 0 e he).add (gap_compact_parity i 1 o ho)

theorem connection_scalar (i : Fin 2) (φ : C₀(Plane.Euc, ℝ)) :
    IsCompactOperator (((operator.comp (productInj i)) -
      ((-1 : ℝ) ^ (i : ℕ)) • (productInj i).comp (Plane.F ℝ)).comp (Plane.rep ℝ φ.toBCF)) := by
  exact gap_compact i φ.toBCF (c0_vanishes φ)

end Bost.KK.Bott11.Osc
