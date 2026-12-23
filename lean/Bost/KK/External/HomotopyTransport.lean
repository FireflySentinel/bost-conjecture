module

public import Bost.KK.External.SmallModule
public import Bost.LocallyCompact.KasparovGroupRestriction
public import Bost.Analytic.SeparablePathCoefficients
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public section

noncomputable section
open Bost.Analytic TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.External

universe u v

set_option Elab.async false

section Coefficients

variable {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  (e : IsometricStarAlgebraEquiv ℂ B C)

local notation "E" => e.toLinearIsometryEquiv

def pathIso : IsometricStarAlgebraEquiv ℂ C(I,B) C(I,C) where
  toLinearIsometryEquiv :=
    { toFun := fun f => ⟨fun t => (E) (f t),(E).continuous.comp f.continuous⟩
      invFun := fun f => ⟨fun t => (E).symm (f t),(E).symm.continuous.comp f.continuous⟩
      left_inv f := ContinuousMap.ext fun t => (E).symm_apply_apply (f t)
      right_inv f := ContinuousMap.ext fun t => (E).apply_symm_apply (f t)
      map_add' f k := ContinuousMap.ext fun t => map_add (E) (f t) (k t)
      map_smul' r f := ContinuousMap.ext fun t => map_smul (E) r (f t)
      norm_map' f := by
        rw [ContinuousMap.norm_eq_iSup_norm,ContinuousMap.norm_eq_iSup_norm]
        exact iSup_congr fun t => (E).norm_map (f t) }
  map_mul f k := ContinuousMap.ext fun t => e.map_mul (f t) (k t)
  map_star f := ContinuousMap.ext fun t => e.map_star (f t)

variable {G : Type*} [Group G] [TopologicalSpace G]
  {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  (he : ∀ g b, (E) (β g b) = γ g ((E) b))

omit [TopologicalSpace G] in
theorem pathIso_equivariant (he : ∀ g b, (E) (β g b) = γ g ((E) b)) (g : G) (f : C(I,B)) :
    (pathIso e).toLinearIsometryEquiv (sectionAction β g f) = sectionAction γ g ((pathIso e).toLinearIsometryEquiv f) :=
  ContinuousMap.ext fun t => he g (f t)

variable {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
  {α : IsometricAction ℂ G A} {δ : IsometricAction ℂ G D} [δ.StronglyContinuous]
  (φ : D →⋆ₙₐ[ℂ] A) (hφ : ∀ g a, φ (δ g a) = α g (φ a))

def transportCycle (c : ContinuousKasparovCycle α β)
    (e : IsometricStarAlgebraEquiv ℂ B C)
    (he : ∀ g b, e.toLinearIsometryEquiv (β g b) = γ g (e.toLinearIsometryEquiv b))
    (φ : D →⋆ₙₐ[ℂ] A) (hφ : ∀ g a, φ (δ g a) = α g (φ a)) : ContinuousKasparovCycle δ γ where
  toKasparovCycle := (c.changeCoefficients (δ := γ) e he).toKasparovCycle.pullback
    φ (NonUnitalStarAlgHom.norm_apply_le φ) hφ
  continuous_domain := inferInstance
  continuous_codomain := (c.changeCoefficients (δ := γ) e he).continuous_codomain
  continuous_module := (c.changeCoefficients (δ := γ) e he).continuous_module
  continuous_equivariance_defect a := (c.changeCoefficients (δ := γ) e he).continuous_equivariance_defect (φ a)


end Coefficients

section Space

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [SeparableSpace B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

local instance homotopyTransportSep : SeparableSpace C(I,B) := separableSpace_pathCoefficients

instance smallCycleSpace (c : ContinuousKasparovCycle α β) : Small.{u} c.E.hilbert.V := by
  let := c.E.hilbert.separableSpace_of_countablyGenerated c.countablyGenerated
  exact smallOfSeparable _

variable {c : ContinuousKasparovCycle.{_,0,_,_,v} α β}
  {p : ContinuousKasparovCycle.{_,0,_,_,v} α (sectionAction (J := I) β)}
  {t : I} (f : KasparovFiberEvaluation p.toKasparovCycle t c.toKasparovCycle)


def smallEvaluation : KasparovFiberEvaluation (shrinkCycle.{u} p).toKasparovCycle t
    (shrinkCycle.{u} c).toKasparovCycle where
  map := (moduleIso.{u} c.E.hilbert).symm.toLinearIsometry.toContinuousLinearMap.comp (f.map.comp (moduleIso.{u} p.E.hilbert).toLinearIsometry.toContinuousLinearMap)
  dense := by
    have h₀ : DenseRange (f.map ∘ (moduleIso.{u} p.E.hilbert)) := f.dense.comp (moduleIso.{u} p.E.hilbert).surjective.denseRange f.map.continuous
    exact (moduleIso.{u} c.E.hilbert).symm.surjective.denseRange.comp h₀ (moduleIso.{u} c.E.hilbert).symm.continuous
  right x b := by
    apply (moduleIso.{u} c.E.hilbert).injective
    change (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) ((moduleIso.{u} p.E.hilbert).symm (p.E.hilbert.right b ((moduleIso.{u} p.E.hilbert) x)))))) =
      (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (c.E.hilbert.right (b t) ((moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) x))))))
    simp only [LinearIsometryEquiv.apply_symm_apply, f.right]
  inner x y := by
    change c.E.hilbert.inner ((moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) x)))) ((moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) y)))) = p.E.hilbert.inner ((moduleIso.{u} p.E.hilbert) x) ((moduleIso.{u} p.E.hilbert) y) t
    simpa only [LinearIsometryEquiv.apply_symm_apply] using f.inner ((moduleIso.{u} p.E.hilbert) x) ((moduleIso.{u} p.E.hilbert) y)
  action g x := by
    apply (moduleIso.{u} c.E.hilbert).injective
    change (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) ((moduleIso.{u} p.E.hilbert).symm (p.E.act g ((moduleIso.{u} p.E.hilbert) x)))))) =
      (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (c.E.act g ((moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) x))))))
    simp only [LinearIsometryEquiv.apply_symm_apply, f.action]
  grading x := by
    apply (moduleIso.{u} c.E.hilbert).injective
    change (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) ((moduleIso.{u} p.E.hilbert).symm (p.grading.val ((moduleIso.{u} p.E.hilbert) x)))))) =
      (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (c.grading.val ((moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) x))))))
    simp only [LinearIsometryEquiv.apply_symm_apply, f.grading]
  representation a x := by
    apply (moduleIso.{u} c.E.hilbert).injective
    change (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) ((moduleIso.{u} p.E.hilbert).symm (p.representation a ((moduleIso.{u} p.E.hilbert) x)))))) =
      (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (c.representation a ((moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) x))))))
    simp only [LinearIsometryEquiv.apply_symm_apply, f.representation]
  operator x := by
    apply (moduleIso.{u} c.E.hilbert).injective
    change (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) ((moduleIso.{u} p.E.hilbert).symm (p.operator.val ((moduleIso.{u} p.E.hilbert) x)))))) =
      (moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (c.operator.val ((moduleIso.{u} c.E.hilbert) ((moduleIso.{u} c.E.hilbert).symm (f.map ((moduleIso.{u} p.E.hilbert) x))))))
    simp only [LinearIsometryEquiv.apply_symm_apply, f.operator]

def smallHomotopy {c d : ContinuousKasparovCycle.{_,0,_,_,v} α β} (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (shrinkCycle.{u} c) (shrinkCycle.{u} d) where
  pathCycle := shrinkCycle.{u} h.pathCycle
  start := smallEvaluation h.start
  finish := smallEvaluation h.finish

end Space

end Bost.KK.External
