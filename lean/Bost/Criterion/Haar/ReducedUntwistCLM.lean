module

public import Bost.Criterion.Haar.Inner

@[expose] public noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact Universal

universe u v
variable {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace ℂ G) (X : Obj.{u} ℂ G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := ℂ) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact E
local notation "P" => actionCLM (trivialV V) X
local notation "S" => actionCLM V X
local notation "R" => unitaryCLM V X

theorem reducedUnitary_plain_commute (g h : G) : (R) g * (P) h = (P) h * (R) g := by
  apply ext_tmul
  intro v a
  change (R) g ((P) h (tmul (𝕜 := ℂ) B V.H v a)) =
    (P) h ((R) g (tmul (𝕜 := ℂ) B V.H v a))
  rw [trivial_tmul V X h v a, unitary_tmul V X g v (X.alg.action h a),
    unitary_tmul V X g v a, trivial_tmul V X h (V.U g v) a]

private theorem untwist_assoc {T : Type*} [Semigroup T] (r s a t p q u v : T)
    (hl : r*s=p) (hr : q*u*v=t) : r*(s*a*t) = (p*(a*q)*u)*v := by
  rw [← hr, ← hl]
  simp only [mul_assoc]

theorem reducedUntwist_CLM (g t : G) (a : K) :
    (R) t * ((S) t⁻¹ * a.val.val * (S) t) =
      ((P) t⁻¹ * (a.val.val * (R) g) * (P) t) * (R) (g⁻¹*t) := by
  have hl : (R) t * (S) t⁻¹ = (P) t⁻¹ := by
    rw [← unitary_left V X t⁻¹,← mul_assoc,← unitary_mul,mul_inv_cancel,unitary_one,one_mul]
  have hr : (R) g * (P) t * (R) (g⁻¹*t) = (S) t := by
    rw [mul_assoc,← reducedUnitary_plain_commute V X (g⁻¹*t) t,← mul_assoc,
      ← unitary_mul,mul_inv_cancel_left,unitary_left]
  exact untwist_assoc ((R) t) ((S) t⁻¹) a.val.val ((S) t) ((P) t⁻¹)
    ((R) g) ((P) t) ((R) (g⁻¹*t)) hl hr

end Bost.Criterion.Haar
