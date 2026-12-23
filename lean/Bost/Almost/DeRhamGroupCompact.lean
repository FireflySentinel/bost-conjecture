module

public import Bost.Almost.DeRhamGroupOperator
public import Bost.Almost.DeRhamVanishingMultiplier
public import Bost.Almost.DiracPhaseCompact
public import Bost.Almost.DeRhamPhase

@[expose] public section

noncomputable section
open Set Topology Filter MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance deRhamGroupCompactExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance deRhamGroupCompactInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance deRhamGroupCompactComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

omit [MeasurableSpace V] [BorelSpace V] in
theorem deltaWedgeField_vanishing (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ R, ∀ x, R < ‖x‖ → ‖C.wedgeField (fderiv ℝ (C.weightDelta g)) x‖ ≤ ε := by
  let κ := Classical.choose C.wedgeField_bound
  have hκ : 0 ≤ κ := (Classical.choose_spec C.wedgeField_bound).1
  let δ := ε/(κ+1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨R,hR⟩ := C.weightDelta_frame_fderiv_far ‖g • (0:V)‖ δ hδ
  refine ⟨R,fun x hx => ((Classical.choose_spec C.wedgeField_bound).2 _ x).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (hR g x hx.le le_rfl) hκ).trans ?_
  dsimp only [δ]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem hilbertDeltaWedge_graphBounded_compact (g : Q) (S : L2 →L[ℂ] L2) (c : ℝ)
    (hS : ∀ x, S x ∈ (C.twistedDirac hs).domain)
    (hBound : ∀ x, ‖Dirac.tot (E := L2) (C.twistedDirac hs) (S x)‖ ≤ c * ‖x‖) :
    IsCompactOperator (↑(C.hilbertDeltaWedge g * S) : L2 → L2) :=
  C.hilbertPointField_graphBounded_compact hs 0 _ _ _ _ (C.deltaWedgeField_vanishing g) S c hS hBound

theorem hilbertDeltaWedge_star_graphBounded_compact (g : Q) (S : L2 →L[ℂ] L2) (c : ℝ)
    (hS : ∀ x, S x ∈ (C.twistedDirac hs).domain)
    (hBound : ∀ x, ‖Dirac.tot (E := L2) (C.twistedDirac hs) (S x)‖ ≤ c * ‖x‖) :
    IsCompactOperator (↑(star (C.hilbertDeltaWedge g) * S) : L2 → L2) := by
  let P := C.wedgeField (fderiv ℝ (C.weightDelta g))
  let A := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Lam V) (F := Lam V)
  have hfar (ε : ℝ) (hε : 0 < ε) : ∃ R, ∀ x, R < ‖x‖ → ‖A (P x)‖ ≤ ε := by
    obtain ⟨R,hR⟩ := C.deltaWedgeField_vanishing g ε hε
    exact ⟨R,fun x hx => (A.norm_map (P x)).le.trans (hR x hx)⟩
  unfold hilbertDeltaWedge
  rw [C.hilbertPointField_star]
  exact C.hilbertPointField_graphBounded_compact hs 0 _ _ _ _ hfar S c hS hBound

private theorem res_covariant_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T) (U Z : E →L[ℂ] E)
    (h : ∀ x ∈ T.domain, U x ∈ T.domain ∧ Dirac.tot T (U x)-U (Dirac.tot T x) = Z x) :
    ∀ x, ‖Dirac.tot T ((U * Dirac.res hT) x)‖ ≤ (‖U‖+‖Z‖) * ‖x‖ := by
  intro x
  let R := Dirac.res hT
  have he := (h (R x) (Dirac.res_mem hT x)).2
  have he' : Dirac.tot T (U (R x)) = U (Dirac.tot T (R x)) + Z (R x) := sub_eq_iff_eq_add'.mp he
  have h₁ : ‖R x‖ ≤ ‖x‖ := Dirac.resFun_norm_le hT x
  have h₂ : ‖Dirac.tot T (R x)‖ ≤ ‖x‖ := Dirac.resFun_T_norm_le hT x
  change ‖Dirac.tot T (U (R x))‖ ≤ _
  rw [he', add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
    ((Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))))

theorem twistedExteriorGroupDefect_res_compact (g : Q) :
    IsCompactOperator (↑(C.twistedExteriorGroupDefect s g * Dirac.res (C.twistedDirac_selfAdjoint hs)) : L2 → L2) := by
  let T : L2 →ₗ.[ℂ] L2 := C.twistedDirac hs
  let hT := C.twistedDirac_selfAdjoint hs
  let R := Dirac.res hT
  let U := C.deRhamHilbertGroupOperator g
  let Z := C.twistedDiracGroupDefect s g
  let S : L2 →L[ℂ] L2 := U*R
  have h (x : L2) (hx : x ∈ T.domain) : U x ∈ T.domain ∧ Dirac.tot T (U x)-U (Dirac.tot T x)=Z x :=
    C.twistedDiracGroupCovariant hs g hx
  have hS (x : L2) : S x ∈ T.domain := (h (R x) (Dirac.res_mem hT x)).1
  have hB (x : L2) : ‖Dirac.tot T (S x)‖ ≤ (‖U‖+‖Z‖) * ‖x‖ := res_covariant_bound hT U Z h x
  have hL := C.hilbertDeltaWedge_graphBounded_compact hs g S (‖U‖+‖Z‖) hS hB
  unfold twistedExteriorGroupDefect
  rw [smul_mul_assoc,mul_assoc]
  exact hL.smul ((-s:ℝ):ℂ)

private theorem star_smul_mul_res_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (a : ℂ) (B U R : E →L[ℂ] E) (hR : IsCompactOperator (star B*R)) :
    IsCompactOperator (star (a • (B*U))*R) := by
  rw [star_smul,star_mul,smul_mul_assoc,mul_assoc]
  exact (hR.clm_comp (star U)).smul (star a)

theorem twistedExteriorGroupDefect_star_res_compact (g : Q) :
    IsCompactOperator (↑(star (C.twistedExteriorGroupDefect s g) * Dirac.res (C.twistedDirac_selfAdjoint hs)) : L2 → L2) := by
  let T : L2 →ₗ.[ℂ] L2 := C.twistedDirac hs
  let hT := C.twistedDirac_selfAdjoint hs
  let R := Dirac.res hT
  have hR := C.hilbertDeltaWedge_star_graphBounded_compact hs g R 1 (Dirac.res_mem hT)
    (fun x => (one_mul ‖x‖).symm ▸ Dirac.resFun_T_norm_le hT x)
  exact @star_smul_mul_res_compact L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) ((-s:ℝ):ℂ)
    (C.hilbertDeltaWedge g) (C.deRhamHilbertGroupOperator g) R hR

theorem twistedDiracGroupDefect_res_compact (g : Q) :
    IsCompactOperator (↑(C.twistedDiracGroupDefect s g * Dirac.res (C.twistedDirac_selfAdjoint hs)) : L2 → L2) := by
  unfold twistedDiracGroupDefect
  rw [sub_mul]
  exact (C.twistedExteriorGroupDefect_res_compact hs g).sub (C.twistedExteriorGroupDefect_star_res_compact hs g⁻¹)

theorem deRhamHilbertPhase_group_commutator_compact (g : Q) :
    IsCompactOperator (↑(C.deRhamHilbertPhase hs * C.deRhamHilbertGroupOperator g -
      C.deRhamHilbertGroupOperator g * C.deRhamHilbertPhase hs) : L2 → L2) := by
  let T : L2 →ₗ.[ℂ] L2 := C.twistedDirac hs
  let hT := C.twistedDirac_selfAdjoint hs
  have hK : IsCompactOperator (↑(C.twistedDiracGroupDefect s g * Dirac.res hT) : L2 → L2) :=
    C.twistedDiracGroupDefect_res_compact hs g
  have hB := Dirac.btr_intertwine_compact hT hT
    (fun x hx => (C.twistedDiracGroupCovariant hs g (x := x) hx).1)
    (fun x hx => (C.twistedDiracGroupCovariant hs g (x := x) hx).2) hK
  exact @Dirac.phase_commutator_compact L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2)) T hT
    (C.twistedDirac_kernel_finiteDimensional hs) (C.deRhamHilbertGroupOperator g) (C.twistedDirac_gap hs) hB

end Bost.Lafforgue.Chart
