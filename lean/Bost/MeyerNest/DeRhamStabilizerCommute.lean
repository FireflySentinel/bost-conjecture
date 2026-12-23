module

public import Bost.Almost.DeRhamHilbertCycle
public import Bost.Almost.DeRhamHilbertCutoff
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public noncomputable section

open Set MeasureTheory ContinuousLinearMap LinearPMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem starProjection_commutes_isometry (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (U : H ≃ₗᵢ[ℂ] H) (h : ∀ x ∈ P, U x ∈ P) (hinv : ∀ x ∈ P, U.symm x ∈ P) (x : H) :
    P.starProjection (U x) = U (P.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h _ (P.starProjection_apply_mem x)
  · intro y hy
    rw [← U.map_sub, ← U.apply_symm_apply y, U.inner_map_map]
    exact P.starProjection_inner_eq_zero x _ (hinv _ hy)

theorem harmonicRepresentative_fixed {d : H →ₗ.[ℂ] H} (hR : IsClosed (d.toFun.range : Set H))
    (U : H ≃ₗᵢ[ℂ] H) (v : H) (hv : U v = v)
    (h : ∀ x ∈ d.toFun.range, U x ∈ d.toFun.range)
    (hinv : ∀ x ∈ d.toFun.range, U.symm x ∈ d.toFun.range) :
    U (harmonicRepresentative hR v) = harmonicRepresentative hR v := by
  let : CompleteSpace d.toFun.range := hR.completeSpace_coe
  change U (v-d.toFun.range.starProjection v) = v-d.toFun.range.starProjection v
  rw [_root_.map_sub, ← starProjection_commutes_isometry _ U h hinv,hv]

theorem phase_commutes_isometry {d : H →ₗ.[ℂ] H} (hd : IsSelfAdjoint d) (U : H ≃ₗᵢ[ℂ] H)
    (h : ∀ x ∈ d.domain, U x ∈ d.domain ∧ tot d (U x) = U (tot d x))
    (hinv : ∀ x ∈ d.domain, U.symm x ∈ d.domain ∧ tot d (U.symm x) = U.symm (tot d x)) :
    Commute (phase hd) U.toLinearIsometry.toContinuousLinearMap := by
  let u := U.toLinearIsometry.toContinuousLinearMap
  have hb : Commute (btr hd) u := by
    have hz := btr_intertwine_norm_le hd hd (Y := u) (Z := 0)
      (fun x hx => (h x hx).1) (fun x hx => by
        change tot d (U x) - U (tot d x) = 0
        rw [(h x hx).2,sub_self])
    rw [norm_zero,mul_zero] at hz
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  have hr : Commute (res hd) u := by
    have he : res hd = 1 - btr hd * btr hd := by rw [btr_mul_btr,sub_sub_cancel]
    rw [he]
    exact (Commute.one_left u).sub_left (hb.mul_left hb)
  have hmem (x : H) (hx : x ∈ pker d) : U x ∈ pker d := by
    obtain ⟨hx,hz⟩ := mem_pker.mp hx
    refine mem_pker.mpr ⟨(h x hx).1,?_⟩
    rw [← tot_of_mem (h x hx).1,(h x hx).2,tot_of_mem hx,hz,_root_.map_zero]
  have hmem' (x : H) (hx : x ∈ pker d) : U.symm x ∈ pker d := by
    obtain ⟨hx,hz⟩ := mem_pker.mp hx
    refine mem_pker.mpr ⟨(hinv x hx).1,?_⟩
    rw [← tot_of_mem (hinv x hx).1,(hinv x hx).2,tot_of_mem hx,hz,_root_.map_zero]
  have hp : Commute (kernelProjection hd) u := by
    let : CompleteSpace (pker d) := (isClosed_pker hd.isClosed).completeSpace_coe
    exact ContinuousLinearMap.ext (starProjection_commutes_isometry _ U hmem hmem')
  exact hb.mul_left ((hr.sub_left hp).cfc_real _)

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

open Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local instance stabilizerExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local notation "L2" => Lp (Lam V) 2 C.vol
local instance stabilizerInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance stabilizerComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace Q] in
theorem inverse_smul_zero (g : Q) (hg : g • (0 : V) = 0) : g⁻¹ • (0 : V) = 0 := by
  exact (congrArg (fun x : V => g⁻¹ • x) hg).symm.trans (inv_smul_smul g 0)

omit [MeasurableSpace V] [BorelSpace V] in
theorem weightDelta_eq_zero (g : Q) (hg : g • (0 : V) = 0) : C.weightDelta g = 0 := by
  funext x
  rw [weightDelta,hg]
  have h := C.rhoCenter_eq (1:Q) x
  simp only [one_smul,inv_one] at h
  rw [h,sub_self,Pi.zero_apply]

theorem twistedExteriorGroupDefect_eq_zero (g : Q) (hg : g • (0 : V) = 0) :
    C.twistedExteriorGroupDefect s g = 0 := by
  have h : C.hilbertDeltaWedge g = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    refine Eq.trans ?_ (_root_.zero_apply x).symm
    apply Lp.ext
    filter_upwards [C.hilbertDeltaWedge_coe g x,Lp.coeFn_zero (E:=Lam V) (p:=2) (μ:=C.vol)] with v hv hz
    rw [hv,hz]
    have he : fderiv ℝ (C.weightDelta g) v = 0 := by simp [C.weightDelta_eq_zero g hg]
    rw [C.wedgeField_eq_zero_of_fderiv he,_root_.zero_apply,Pi.zero_apply]
  rw [twistedExteriorGroupDefect,h,zero_mul,smul_zero]

theorem twistedDirac_stabilizer_covariant (g : Q) (hg : g • (0 : V) = 0)
    (x : L2) (hx : x ∈ (C.twistedDirac hs).domain) :
    C.deRhamHilbertAct g x ∈ (C.twistedDirac hs).domain ∧
      tot (C.twistedDirac hs) (C.deRhamHilbertAct g x) = C.deRhamHilbertAct g (tot (C.twistedDirac hs) x) := by
  obtain ⟨h₁,h₂⟩ := C.twistedDiracGroupCovariant hs g hx
  rw [twistedDiracGroupDefect,C.twistedExteriorGroupDefect_eq_zero g hg,
    C.twistedExteriorGroupDefect_eq_zero g⁻¹ (inverse_smul_zero g hg),
    show (0 : L2 →L[ℂ] L2) - star (0 : L2 →L[ℂ] L2) = 0 by
      rw [ContinuousLinearMap.star_eq_adjoint,_root_.map_zero,sub_zero],
    _root_.zero_apply] at h₂
  exact ⟨h₁,sub_eq_zero.mp h₂⟩

theorem deRhamHilbertAct_symm (g : Q) : (C.deRhamHilbertAct g).symm = C.deRhamHilbertAct g⁻¹ := by
  refine LinearIsometryEquiv.ext fun x => ?_
  apply (C.deRhamHilbertAct g).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← C.deRhamHilbertAct_mul,mul_inv_cancel,C.deRhamHilbertAct_one]

theorem deRhamHilbertPhase_commutes_stabilizer (g : Q) (hg : g • (0 : V) = 0) :
    Commute (C.deRhamHilbertPhase hs) (C.deRhamHilbertGroupOperator g) := by
  apply phase_commutes_isometry (C.twistedDirac_selfAdjoint hs) (C.deRhamHilbertAct g)
  · exact C.twistedDirac_stabilizer_covariant hs g hg
  · rw [C.deRhamHilbertAct_symm g]
    exact C.twistedDirac_stabilizer_covariant hs g⁻¹ (inverse_smul_zero g hg)

end Bost.Lafforgue.Chart
