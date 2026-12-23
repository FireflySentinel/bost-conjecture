module

public import Bost.Almost.DeRhamFieldCorrected
public import Bost.Almost.DeRhamNeumannApproximation

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

theorem orderedStepUnits_const_norm {R : Type*} [NormedRing R] (u : Rˣ) {a b : ℝ}
    (h₁ : ‖u.val‖ ≤ a) (h₂ : ‖u⁻¹.val‖ ≤ b) (n : ℕ) (hn : 0 < n) :
    ‖(orderedStepUnits (fun _ => u) n).val‖ ≤ a^n ∧ ‖(orderedStepUnits (fun _ => u) n)⁻¹.val‖ ≤ b^n := by
  have hpow (m : ℕ) : orderedStepUnits (fun _ => u) m = u^m := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih => rw [orderedStepUnits,ih,pow_succ']
  rw [hpow,← inv_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  exact ⟨(norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) h₁ _),
    (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) h₂ _)⟩

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

section Correction

variable {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (a : ℝ) (n : ℕ) (hn : n ≠ 0) (hz : C.regionA t a p)
    {r : ℝ} (hr : r < 1)
    (hA : ‖((a/n:ℝ):ℂ) • C.rhoWedgeOp t p*C.KOp (s := t) hp‖ ≤ r)

local notation "Y" => C.wLp t p
local notation "U" => C.deRhamCorrectionAmbient (t := t) hp a n (hA.trans_lt hr)
local notation "c" => ((a/n:ℝ):ℂ)
local notation "B" => (c • C.rhoWedgeOp t p)*C.KOp (s := t) hp
local instance : CompleteSpace (Y →L[ℂ] Y) := correction_clmComplete

include hn in
theorem deRhamCorrectionAmbient_uniform_norm :
    ‖(U).val‖ ≤ (1+r)^n ∧ ‖(U)⁻¹.val‖ ≤ (1+(1-r)⁻¹)^n := by
  have hneg : ‖-B‖ ≤ r := by simpa only [norm_neg] using hA
  have hval : (C.deRhamCorrectionAmbientStep (t := t) (p := p) hp (a/n) (hA.trans_lt hr)).val =
      (Units.oneSub (-B) (hneg.trans_lt hr)).val := by
    refine (differentialStepUnit_val _ _ _).trans ?_
    exact (sub_neg_eq_add _ _).symm
  have h₁ : ‖(C.deRhamCorrectionAmbientStep (t := t) (p := p) hp (a/n) (hA.trans_lt hr)).val‖
      ≤ 1+r := by
    rw [hval,Units.val_oneSub,sub_neg_eq_add]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hA)
  have h₂ : ‖(C.deRhamCorrectionAmbientStep (t := t) (p := p) hp (a/n) (hA.trans_lt hr))⁻¹.val‖
      ≤ 1+(1-r)⁻¹ := by
    rw [Units.ext hval]
    exact (invOneSub_norm_le (-B) hr hneg).trans
      (add_le_add_left ContinuousLinearMap.norm_id_le _)
  exact orderedStepUnits_const_norm _ h₁ h₂ n (Nat.pos_of_ne_zero hn)

include hn in
theorem deRhamCorrectedJPForm_bound {M : ℝ} (hJ : ‖C.deRhamThetaJForm (t := t) (p := p) a‖ ≤ M)
    (hP : ‖scalarRankMap (C.deRhamThetaAugCoeff (t := t) (p := p) a) (C.deRhamThetaOne a hz)‖ ≤ M) :
    let Q₀ := (1+(1-r)⁻¹)^n*M*(1+r)^n
    ‖C.deRhamCorrectedJForm hp a n (hA.trans_lt hr)‖ ≤ Q₀ ∧
      ‖C.deRhamCorrectedPForm hp a n (hA.trans_lt hr) hz‖ ≤ Q₀ := by
  obtain ⟨hU,hI⟩ := C.deRhamCorrectionAmbient_uniform_norm hp a n hn hr hA
  have hM := (norm_nonneg _).trans hJ
  have hI₀ : 0 ≤ (1+(1-r)⁻¹)^n := by positivity [sub_pos.mpr hr]
  have h₀ (T : Y →L[ℂ] Y) (hT : ‖T‖ ≤ M) : ‖(U)⁻¹.val*T*(U).val‖ ≤ (1+(1-r)⁻¹)^n*M*(1+r)^n :=
    (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul hI hT (norm_nonneg _) hI₀))
      hU (norm_nonneg _) (mul_nonneg hI₀ hM))
  exact ⟨h₀ _ hJ,h₀ _ hP⟩

end Correction

section Field

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" z => ENNReal.ofReal (p z)
local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation "hA" z => C.deRhamFieldAmbientBound t a p q ht ha hp hq hp1 hq1 z

omit [T2Space Z] in
include ht ha hp hp1 in
theorem deRhamFieldThetaJP_uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖C.deRhamThetaJForm (t := t z) (p := P z) (a z)‖ ≤ M ∧
      ‖scalarRankMap (C.deRhamThetaAugCoeff (a z)) (C.deRhamThetaOne (a z) (hz z))‖ ≤ M := by
  let ρ := leftJRightWeight t p hp1
  let hρ := ht.prodMk (hp.subtype_mk (fun z => zero_lt_one.trans (hp1 z)))
  obtain ⟨M,hM,hMz⟩ := C.uniform_JAop_field_bound ρ a hρ ha hz
  obtain ⟨N,hN,hNz⟩ := C.uniform_deRhamThetaOne_norm t a p ht ha hp hp1 hz
  refine ⟨M+M*N,by positivity,fun z => ?_⟩
  have hJ := C.thetaRightJForm_norm_le (a z) M hM (hMz z)
  have hℓ := C.thetaRightAugCoeff_norm_le (a z) M hM (hMz z)
  have hP := thetaRightProjection_norm_bound (C.deRhamThetaAugCoeff (a z)) (C.deRhamThetaOne (a z) (hz z))
    M N hM hN hℓ (hNz z)
  exact ⟨hJ.trans (le_add_of_nonneg_right (mul_nonneg hM hN)),
    hP.trans (le_add_of_nonneg_left hM)⟩

theorem deRhamFieldCorrectedJP_uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖C.deRhamCorrectedJForm ENNReal.ofReal_ne_top (a z) n (hA z)‖ ≤ M ∧
      ‖C.deRhamCorrectedPForm ENNReal.ofReal_ne_top (a z) n (hA z) (hz z)‖ ≤ M := by
  let r := C.deRhamCorrectionBound t a p q ht ha hp hq hp1 hq1
  obtain ⟨hr0,hr,hrz⟩ := C.deRhamFieldAmbientUniform t a p q ht ha hp hq hp1 hq1
  obtain ⟨M,hM,hMz⟩ := C.deRhamFieldThetaJP_uniform t a p ht ha hp hp1 hz
  have hn := C.deRhamFieldCorrectionCount_ne_zero t a p q ht ha hp hq hp1 hq1
  refine ⟨(1+(1-r)⁻¹)^n*M*(1+r)^n,by positivity [show r < 1 from hr,show 0 ≤ r from hr0],fun z => ?_⟩
  exact C.deRhamCorrectedJPForm_bound ENNReal.ofReal_ne_top (a z) n hn (hz z) hr (hrz z)
    (hMz z).1 (hMz z).2

end Field
end Chart

end Bost.Lafforgue
