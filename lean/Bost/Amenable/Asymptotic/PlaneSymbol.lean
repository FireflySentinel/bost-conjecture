module

public import Bost.Amenable.Asymptotic.CubeReflection
public import Bost.KK.BottProductSections
public import Bost.Amenable.HigsonKasparovVacuumPath
public import Bost.Amenable.HigsonKasparovVacuumScalar

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField

universe u

def lineTime : ℝ ≃ₜ OpenTime where
  toFun y := ⟨(1 - bottBoundedScalar y) / 2, by
    have h : |bottBoundedScalar y| < 1 := by
      have hs : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [bottBoundedScalar, abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (lt_one_add _)
    have h' := abs_lt.mp h
    exact ⟨by linarith [h'.2], by linarith [h'.1]⟩⟩
  invFun s := (1 - 2 * (s : ℝ)) / Real.sqrt (1 - (1 - 2 * (s : ℝ)) ^ 2)
  left_inv y := by
    have hp : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have hs : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have e : 1 - 2 * ((1 - bottBoundedScalar y) / 2) = bottBoundedScalar y := by ring
    have h : Real.sqrt (1 - bottBoundedScalar y ^ 2) = (Real.sqrt (1 + y ^ 2))⁻¹ := by
      rw [← Real.sqrt_inv, bottBoundedScalar, div_pow, Real.sq_sqrt hp.le]
      congr 1
      field_simp
      ring
    change (1 - 2 * ((1 - bottBoundedScalar y) / 2)) /
      Real.sqrt (1 - (1 - 2 * ((1 - bottBoundedScalar y) / 2)) ^ 2) = y
    rw [e, h, div_inv_eq_mul, bottBoundedScalar, div_mul_cancel₀ _ hs]
  right_inv s := by
    have hu : 0 < 1 - (1 - 2 * (s : ℝ)) ^ 2 := by nlinarith [s.property.1, s.property.2]
    have h : Real.sqrt (1 + ((1 - 2 * (s : ℝ)) / Real.sqrt (1 - (1 - 2 * (s : ℝ)) ^ 2)) ^ 2) =
        (Real.sqrt (1 - (1 - 2 * (s : ℝ)) ^ 2))⁻¹ := by
      rw [← Real.sqrt_inv, div_pow, Real.sq_sqrt hu.le]
      congr 1
      rw [inv_eq_one_div, eq_div_iff hu.ne', add_mul, one_mul, div_mul_cancel₀ _ hu.ne']
      ring
    refine Subtype.ext ?_
    change (1 - bottBoundedScalar ((1 - 2 * (s : ℝ)) /
      Real.sqrt (1 - (1 - 2 * (s : ℝ)) ^ 2))) / 2 = s
    rw [bottBoundedScalar, h, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hu)]
    ring
  continuous_toFun := by
    have h : Continuous fun y : ℝ => (1 - bottBoundedScalar y) / 2 :=
      (continuous_const.sub continuous_bottBoundedScalar).div_const 2
    exact h.subtype_mk _
  continuous_invFun := by
    have h : Continuous fun s : OpenTime => 1 - 2 * (s : ℝ) :=
      continuous_const.sub (continuous_const.mul continuous_subtype_val)
    refine h.div (continuous_const.sub (h.pow 2)).sqrt fun s => ?_
    refine Real.sqrt_ne_zero'.mpr ?_
    nlinarith [s.property.1, s.property.2]

def lineCube : ℝ ≃ₜ openCube 1 := lineTime.trans openTimeCube

theorem pullHom_apply_lineCube (g : C₀(openCube 1, ℂ)) (y : ℝ) : pullHom g y = g (lineCube y) := by
  change extendZero cubeCoordinate g (((1 - bottBoundedScalar y) / 2 : ℝ) : ℂ).re = _
  have h := extendZero_apply cubeCoordinate isOpenEmbedding_cubeCoordinate g (lineCube y)
  have e : cubeCoordinate (lineCube y) = (1 - bottBoundedScalar y) / 2 := by
    change cubeCoordinate (openTimeCube (lineTime y)) = _
    rw [cubeCoordinate_openTimeCube]
    rfl
  rwa [e] at h

def planeHomeomorph : openCube 1 × openCube 1 ≃ₜ DiracBase.{u} :=
  (openTimeCube.symm.prodCongr (cubeReflect.trans lineCube.symm)).trans diracBaseHomeomorph.symm

def planeSymbolHom : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)) →⋆ₙₐ[ℂ]
    C₀(DiracBase.{u}, ℂ) :=
  (transpositionSymbol.{u} 1 le_rfl).comp (reflectValues (ULift.{u} ℂ))

theorem planeSymbolHom_apply (a : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)))
    (y : DiracBase.{u}) : planeSymbolHom a y =
      (a (openTimeCube y.down.1) (cubeReflect (lineCube y.down.2))).down := by
  change transpositionSymbol 1 le_rfl (reflectValues (ULift.{u} ℂ) a) y = _
  rw [transpositionSymbol_apply, one_mul, timeExtension_of_mem _ y.down.1.property]
  exact pullHom_apply_lineCube (downSections (reflectValues (ULift.{u} ℂ) a
    (openTimeCube y.down.1))) y.down.2

theorem planeSymbolHom_planeHomeomorph (a : C₀(openCube 1, C₀(openCube 1, ULift.{u} ℂ)))
    (p q : openCube 1) : planeSymbolHom a (planeHomeomorph (p, q)) = (a p q).down := by
  rw [planeSymbolHom_apply]
  change (a (openTimeCube (openTimeCube.symm p))
    (cubeReflect (lineCube (lineCube.symm (cubeReflect q))))).down = _
  rw [openTimeCube.apply_symm_apply, lineCube.apply_symm_apply]
  have h : cubeReflect (cubeReflect q) = q :=
    Subtype.ext (funext fun i => unitInterval.symm_symm (q.val i))
  rw [h]

theorem injective_planeSymbolHom : Function.Injective planeSymbolHom.{u} := fun a b h =>
  ZeroAtInftyContinuousMap.ext fun p => ZeroAtInftyContinuousMap.ext fun q => ULift.down_injective
    (by rw [← planeSymbolHom_planeHomeomorph, ← planeSymbolHom_planeHomeomorph, h])

theorem surjective_planeSymbolHom : Function.Surjective planeSymbolHom.{u} := fun k => by
  let k' : C₀(openCube 1 × openCube 1, ULift.{u} ℂ) :=
    ⟨⟨fun z => ULift.up (k (planeHomeomorph z)),
      continuous_uliftUp.comp (k.continuous.comp planeHomeomorph.continuous)⟩,
      (continuous_uliftUp.tendsto (0 : ℂ)).comp
        ((zero_at_infty k).comp planeHomeomorph.isClosedEmbedding.tendsto_cocompact)⟩
  refine ⟨Bost.KK.BottCube.curryC0 k', ZeroAtInftyContinuousMap.ext fun y => ?_⟩
  obtain ⟨⟨p, q⟩, rfl⟩ := planeHomeomorph.surjective y
  rw [planeSymbolHom_planeHomeomorph]
  rfl

end Bost.Amenable.HigsonKasparov
