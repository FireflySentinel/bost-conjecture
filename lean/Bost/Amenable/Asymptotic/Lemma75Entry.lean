module

public import Bost.Amenable.Asymptotic.RhoCalkin
public import Bost.Amenable.Asymptotic.EtaRadiusFamily
public import Bost.Amenable.Asymptotic.WeightCalculus
public import Bost.Amenable.Asymptotic.RhoPath

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance entryStage1 : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance entryStage2 : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance entryStage3 : PartialOrder E.module.hilbert.adjointable := CStarAlgebra.spectralOrder _

local instance entryStage4 : StarOrderedRing E.module.hilbert.adjointable :=
  CStarAlgebra.spectralOrderedRing _

local instance entryStage5 : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance entryStage6 : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance entryStage7 : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance entryStage8 : ContinuousFunctionalCalculus ℝ (openCube 1 →ᵇ E.module.hilbert.adjointable)
    IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance entryStage9 : ContinuousFunctionalCalculus ℝ (Calkin E) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

def evaluationHom (x : openCube 1) :
    (openCube 1 →ᵇ E.module.hilbert.adjointable) →⋆ₐ[ℂ] E.module.hilbert.adjointable where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem continuous_evaluationHom (x : openCube 1) : Continuous (evaluationHom E x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    rw [NNReal.coe_one, one_mul]
    exact BoundedContinuousFunction.dist_coe_le_dist x).continuous

theorem unitSectionHomTwo_section (f g : C₀(openCube 1, ℂ)) :
    unitSectionHomTwo.{u} (G := G) (scalarCoefficientSection f g) =
      scalarCoefficientSection f (unitSectionHom g) :=
  ZeroAtInftyContinuousMap.ext fun y => map_smul (unitSectionHom.{u} (G := G)) (f y) g

variable {S : Set E.module.hilbert.adjointable}
  (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion S)

theorem spectrum_unitPath (t : Set.Ici (1 : ℝ)) : spectrum ℝ (unitPath w t) ⊆ Icc 0 1 :=
  spectrum_subset_of_norm (norm_unitPath_le w t)
    (norm_one_sub_le_of_nonneg (nonneg_unitPath w t) (norm_unitPath_le w t))

theorem etaRadius_zero_apply (x : openCube 1) :
    etaRadius w 0 x = (rhoWeight x : ℂ) • unitPath w (rhoTime x) := by
  rw [etaRadius_apply, radiusBlend, unitBlend, sub_zero, Complex.ofReal_one, one_smul,
    Complex.ofReal_zero, zero_smul, add_zero]

theorem cfc_etaRadius_apply (h : ℝ → ℝ) (hh : Continuous h) (x : openCube 1) :
    cfc h (etaRadius w 0) x = cfc h (etaRadius w 0 x) := by
  have hsa := (etaRadius_bounds w le_rfl zero_le_one).selfAdjoint
  exact (evaluationHom E x).map_cfc h (etaRadius w 0) (hf := hh.continuousOn)
    (hφ := continuous_evaluationHom E x) (ha := hsa) (hφa := hsa.map (evaluationHom E x))

theorem cfc_etaRadius_mem (h : ℝ → ℝ) (hh : Continuous h) (h0 : h 0 = 0) (x : openCube 1) :
    (cfc h (etaRadius w 0) x).val ∈ E.module.hilbert.compactOperators := by
  have hu : IsSelfAdjoint (w.unit (rhoTime x)) :=
    isSelfAdjoint_unit E.compacts.alg.action E.compactsInclusion w _
  have hv : IsSelfAdjoint ((rhoWeight x : ℂ) • w.unit (rhoTime x)) :=
    IsSelfAdjoint.smul (show IsSelfAdjoint (rhoWeight x : ℂ) from Complex.conj_ofReal _) hu
  have hc : Continuous fun j : E.compacts.alg.carrier => E.compactsInclusion j :=
    continuous_subtype_val (p := fun T => T ∈ compact E.module)
  have e : cfc h (etaRadius w 0) x =
      E.compactsInclusion (cfcₙ h ((rhoWeight x : ℂ) • w.unit (rhoTime x))) := by
    have e1 : etaRadius w 0 x =
        E.compactsInclusion ((rhoWeight x : ℂ) • w.unit (rhoTime x)) := by
      rw [etaRadius_zero_apply, map_smul]
      rfl
    have e2 : E.compactsInclusion (cfcₙ h ((rhoWeight x : ℂ) • w.unit (rhoTime x))) =
        cfcₙ h (E.compactsInclusion ((rhoWeight x : ℂ) • w.unit (rhoTime x))) :=
      NonUnitalStarAlgHom.map_cfcₙ (S := ℂ) E.compactsInclusion h _ (hf := hh.continuousOn)
        (hf₀ := h0) (hφ := hc) (ha := hv) (hφa := hv.map E.compactsInclusion)
    rw [cfc_etaRadius_apply E w h hh, e1, e2,
      cfcₙ_eq_cfc (hf := hh.continuousOn) (hf0 := h0)]
  rw [e]
  exact E.compactsInclusion_mem _

variable (φ : AsymptoticMorphism
    (suspensionAction (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1)
    E.compacts.alg.action)
  (s : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → E.module.hilbert.adjointable)
  (hlim : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
    Tendsto (fun t => E.compactsInclusion (φ.map t (scalarCoefficientSection f x)) -
      cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * s x) atTop (𝓝 0))

include hlim

theorem negligible_rhoEntry_section (f g : C₀(openCube 1, ℂ)) (h : ℝ → ℝ) (hh : Continuous h)
    (h0 : h 0 = 0) (hf : ∀ t ∈ Icc (0 : ℝ) 1, extendZero cubeCoordinate f t = h t) :
    Negligible E (rhoEntry (B := B) ⟨E, φ⟩ (scalarCoefficientSection f g) -
      cfc h (etaRadius w 0) *
        BoundedContinuousFunction.const (openCube 1) (s (unitSectionHom g))) := by
  refine ⟨fun x => ?_, ?_⟩
  · exact E.module.hilbert.compactOperators.sub_mem
      (rhoEntry_mem (B := B) ⟨E, φ⟩ (scalarCoefficientSection f g) x)
      (E.module.hilbert.mul_adjointable_mem_compact (s (unitSectionHom g))
        (cfc_etaRadius_mem E w h hh h0 x))
  · let y := unitSectionHom.{u} (G := G) g
    let e : Set.Ici (1 : ℝ) → E.module.hilbert.adjointable := fun t =>
      E.compactsInclusion (φ.map t (scalarCoefficientSection f y)) - cfc h (unitPath w t) * s y
    have he : Tendsto e atTop (𝓝 0) := by
      refine (hlim f y).congr fun t => ?_
      have hsa := isSelfAdjoint_unitPath w t
      have e1 : cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) =
          cfc h (unitPath w t) :=
        cfc_complex_eq_real hsa (spectrum_unitPath E w t) _ h hf
      rw [e1]
    obtain ⟨M, hM⟩ := φ.bounded (scalarCoefficientSection f y)
    obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hh.continuousOn
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 ⟨le_rfl, zero_le_one⟩)
    have heb : ∀ t, ‖e t‖ ≤ M + N * ‖s y‖ := fun t => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (NonUnitalStarAlgHom.norm_apply_le E.compactsInclusion _).trans (hM t)
      · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact norm_cfc_le hN0 fun r hr => hN r (spectrum_unitPath E w t hr)
    have h1 := tendsto_rhoWeight_defectSmul (A := E.module.hilbert.adjointable) 0 e _ heb he
    have h2 := (tendsto_rhoWeight_cfc (unitPath w) (isSelfAdjoint_unitPath w)
      (spectrum_unitPath E w) h hh h0).mul_const (s y)
    rw [zero_mul] at h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun x => ?_
    have e1 : rhoEntry (B := B) ⟨E, φ⟩ (scalarCoefficientSection f g) x =
        (rhoWeight x : ℂ) •
          E.compactsInclusion (φ.map (rhoTime x) (scalarCoefficientSection f y)) := by
      change E.compactsInclusion (rhoWeight x • φ.map (rhoTime x)
        (unitSectionHomTwo.{u} (G := G) (scalarCoefficientSection f g))) = _
      rw [unitSectionHomTwo_section, ← Complex.coe_smul (rhoWeight x), map_smul]
      rfl
    change _ = rhoEntry (B := B) ⟨E, φ⟩ (scalarCoefficientSection f g) x -
      cfc h (etaRadius w 0) x * s y
    rw [e1, cfc_etaRadius_apply E w h hh, etaRadius_zero_apply, sub_zero, mul_one]
    change (rhoWeight x : ℂ) •
        (E.compactsInclusion (φ.map (rhoTime x) (scalarCoefficientSection f y)) -
          cfc h (unitPath w (rhoTime x)) * s y) +
        ((rhoWeight x : ℂ) • cfc h (unitPath w (rhoTime x)) -
          cfc h ((rhoWeight x : ℂ) • unitPath w (rhoTime x))) * s y = _
    rw [smul_sub, sub_mul, smul_mul_assoc, sub_add_sub_cancel]

def constantHom :
    E.module.hilbert.adjointable →⋆ₐ[ℂ] (openCube 1 →ᵇ E.module.hilbert.adjointable) where
  toFun T := BoundedContinuousFunction.const (openCube 1) T
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def calkinConstant : E.module.hilbert.adjointable →⋆ₐ[ℂ] Calkin E :=
  (calkinMap E).comp (constantHom E)

theorem rhoCalkin_section (f g : C₀(openCube 1, ℂ)) (h : ℝ → ℝ) (hh : Continuous h) (h0 : h 0 = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, extendZero cubeCoordinate f t = h t) :
    rhoCalkin (B := B) ⟨E, φ⟩ (scalarCoefficientSection f g) =
      cfc h (calkinMap E (etaRadius w 0)) * calkinConstant E (s (unitSectionHom g)) := by
  have h1 := (calkinMap_eq_iff E _ _).mpr
    (negligible_rhoEntry_section E w φ s hlim f g h hh h0 hf)
  rw [map_mul] at h1
  have h2 : calkinMap E (cfc h (etaRadius w 0)) = cfc h (calkinMap E (etaRadius w 0)) :=
    calkinMap_radiusCalculus (etaRadius_bounds w le_rfl zero_le_one) hh
  rw [h2] at h1
  exact h1

end Bost.Asymptotic
