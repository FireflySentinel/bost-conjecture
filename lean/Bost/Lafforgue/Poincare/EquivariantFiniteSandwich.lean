module

public import Bost.Lafforgue.Poincare.EquivariantCompactDual
public import Bost.Lafforgue.Poincare.EquivariantGraphDefect

@[expose] public section

open Set Filter Topology ContinuousLinearMap

namespace Bost.Lafforgue

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem AnticommutatorOn.smoothing_sandwich {D : Submodule ℂ (X × X)} {S B P C' L : X →L[ℂ] X}
    (hS : AnticommutatorOn D S B) (hL : ∀ x, (P x,L x) ∈ D)
    (hR : ∀ x ∈ D, P x.2 = (L-C') x.1) :
    L.comp (S.comp P) + P.comp (S.comp (L-C')) = P.comp (B.comp P) + C'.comp (S.comp P) - P.comp (S.comp C') := by
  apply ContinuousLinearMap.ext
  intro x
  have hx := hS _ (hL x)
  have he := hR _ hx
  change P (B (P x)-S (L x)) = L (S (P x))-C' (S (P x)) at he
  rw [map_sub] at he
  simp only [add_apply,sub_apply,comp_apply,map_sub]
  have he' : L (S (P x)) = P (B (P x))-P (S (L x))+C' (S (P x)) := by
    calc _ = (L (S (P x))-C' (S (P x)))+C' (S (P x)) := (sub_add_cancel _ _).symm
      _ = _ := congrArg (fun z => z+C' (S (P x))) he.symm
  rw [he']
  abel

theorem AnticommutatorOn.smoothing_approx {D : Submodule ℂ (X × X)} {S B P C' L R : X →L[ℂ] X}
    (hS : AnticommutatorOn D S B) (hL : ∀ x, (P x,L x) ∈ D)
    (hR : ∀ x ∈ D, P x.2 = (L-C') x.1) :
    AnticommutatorOn D (S-P.comp (R.comp P))
      (B-(P.comp (B.comp P)+C'.comp (S.comp P)-P.comp (S.comp C')) +
        (L.comp ((S-R).comp P)+P.comp ((S-R).comp (L-C')))) := by
  have he := hS.smoothing_sandwich hL hR
  have h1 : B-(P.comp (B.comp P)+C'.comp (S.comp P)-P.comp (S.comp C')) +
      (L.comp ((S-R).comp P)+P.comp ((S-R).comp (L-C'))) =
      B-(L.comp (R.comp P)+P.comp (R.comp (L-C'))) := by
    rw [← he]
    ext x
    simp only [add_apply,sub_apply,comp_apply,map_sub]
    abel
  rw [h1]
  apply hS.sub
  intro x hx
  have h2 := hL (R (P x.1))
  have h3 : (L.comp (R.comp P)+P.comp (R.comp (L-C'))) x.1-(P.comp (R.comp P)) x.2 = L (R (P x.1)) := by
    simp only [comp_apply,add_apply,hR x hx,add_sub_cancel_right]
  rw [h3]
  exact h2

theorem bounded_smoothing_sandwich_tendsto {ι : Type*} {l : Filter ι} (S B : X →L[ℂ] X)
    (hS : IsCompactOperator S) (hB : IsCompactOperator B)
    (P C' : ι → X →L[ℂ] X) {M : ℝ} (hM : ∀ᶠ i in l, ‖P i‖ ≤ M)
    (hP : ∀ x, Tendsto (fun i => P i x) l (𝓝 x))
    (hD : ∀ y, Tendsto (fun i => compactDualMap (P i) y) l (𝓝 y))
    (hC : Tendsto C' l (𝓝 0)) :
    Tendsto (fun i => (P i).comp (S.comp (P i))) l (𝓝 S) ∧
      Tendsto (fun i => (P i).comp (B.comp (P i)) + (C' i).comp (S.comp (P i)) - (P i).comp (S.comp (C' i))) l (𝓝 B) := by
  refine ⟨compact_sandwich_tendsto S hS P hM hP hD,?_⟩
  have hB' := compact_sandwich_tendsto B hB P hM hP hD
  have hC1 : Tendsto (fun i => (C' i).comp (S.comp (P i))) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (by
      simpa only [norm_zero,zero_mul] using ((hC.norm.mul_const ‖S‖).mul_const |M|))
    filter_upwards [hM] with i hi
    calc _ ≤ ‖C' i‖*‖S.comp (P i)‖ := opNorm_comp_le _ _
      _ ≤ ‖C' i‖*(‖S‖*‖P i‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖C' i‖*‖S‖*|M| := by rw [mul_assoc]; gcongr; exact hi.trans (le_abs_self M)
  have hC2 : Tendsto (fun i => (P i).comp (S.comp (C' i))) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (by
      simpa only [norm_zero,mul_zero] using (hC.norm.const_mul (|M| * ‖S‖)))
    filter_upwards [hM] with i hi
    calc _ ≤ ‖P i‖*‖S.comp (C' i)‖ := opNorm_comp_le _ _
      _ ≤ |M| * (‖S‖*‖C' i‖) := mul_le_mul (hi.trans (le_abs_self M)) (opNorm_comp_le _ _) (norm_nonneg _) (abs_nonneg _)
      _ = _ := by ring
  simpa only [add_zero,sub_zero] using (hB'.add hC1).sub hC2

end Bost.Lafforgue
