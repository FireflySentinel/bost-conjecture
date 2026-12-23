module

public import Bost.Amenable.HigsonKasparovOscillator
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace LinearPMap

namespace Bost.Amenable.HigsonKasparov

namespace BoundedTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (F S : H →L[ℂ] H) (hS : Function.Injective S)

def unbounded : H →ₗ.[ℂ] H where
  domain := S.range
  toFun := F.toLinearMap.comp (LinearEquiv.ofInjective S.toLinearMap hS).symm.toLinearMap

def preimage (x : H) : (unbounded F S hS).domain := ⟨S x,⟨x,rfl⟩⟩

omit [CompleteSpace H] in
theorem unbounded_preimage (x : H) : unbounded F S hS (preimage F S hS x) = F x :=
  congrArg F ((LinearEquiv.ofInjective S.toLinearMap hS).symm_apply_apply x)

omit [CompleteSpace H] in
theorem unbounded_resolvent_eq (hcomm : Commute F S) (x : (unbounded F S hS).domain) :
    S (unbounded F S hS x) = F (x : H) := by
  let y := (LinearEquiv.ofInjective S.toLinearMap hS).symm x
  have hy : S y = (x : H) := congrArg Subtype.val ((LinearEquiv.ofInjective S.toLinearMap hS).apply_symm_apply x)
  change S (F y) = F (x : H)
  rw [← hy]
  exact congrArg (fun L : H →L[ℂ] H => L y) hcomm.eq.symm

theorem unbounded_denseDomain (hs : IsSelfAdjoint S) : Dense ((unbounded F S hS).domain : Set H) := by
  have hK : S.ker = ⊥ := LinearMap.ker_eq_bot.mpr hS
  have hAdj : S.adjoint = S := hs.star_eq
  have hc : S.range.topologicalClosure = ⊤ := by
    apply (Submodule.orthogonal_eq_bot_iff).mp
    rw [Submodule.orthogonal_closure,ContinuousLinearMap.orthogonal_range,hAdj,hK]
  intro x
  exact (show x ∈ (S.range.topologicalClosure : Set H) from hc ▸ trivial)

theorem unbounded_symmetric (hf : IsSelfAdjoint F) (hs : IsSelfAdjoint S) (hcomm : Commute F S)
    (x y : (unbounded F S hS).domain) :
    ⟪unbounded F S hS x,(y : H)⟫_ℂ = ⟪(x : H),unbounded F S hS y⟫_ℂ := by
  let u := (LinearEquiv.ofInjective S.toLinearMap hS).symm x
  let v := (LinearEquiv.ofInjective S.toLinearMap hS).symm y
  have hu : S u = (x : H) := congrArg Subtype.val ((LinearEquiv.ofInjective S.toLinearMap hS).apply_symm_apply x)
  have hv : S v = (y : H) := congrArg Subtype.val ((LinearEquiv.ofInjective S.toLinearMap hS).apply_symm_apply y)
  change ⟪F u,(y : H)⟫_ℂ = ⟪(x : H),F v⟫_ℂ
  rw [← hu,← hv]
  have he : F (S v) = S (F v) := congrArg (fun L : H →L[ℂ] H => L v) hcomm.eq
  have hF : F.adjoint = F := hf.star_eq
  have hS' : S.adjoint = S := hs.star_eq
  calc
    _ = ⟪u,F (S v)⟫_ℂ := by
      simpa only [hF] using (ContinuousLinearMap.adjoint_inner_left F (S v) u)
    _ = ⟪u,S (F v)⟫_ℂ := by rw [he]
    _ = _ := by
      simpa only [hS'] using (ContinuousLinearMap.adjoint_inner_left S (F v) u).symm

theorem unbounded_selfAdjoint (hf : IsSelfAdjoint F) (hs : IsSelfAdjoint S) (hcomm : Commute F S)
    (hunit : F*F+S*S=1) : IsSelfAdjoint (unbounded F S hS) := by
  let T := unbounded F S hS
  have hD : Dense (T.domain : Set H) := unbounded_denseDomain F S hS hs
  rw [LinearPMap.isSelfAdjoint_def]
  change T.adjoint = T
  apply le_antisymm
  · have he (x : T.adjoint.domain) : F x = S (T.adjoint x) := by
      apply ext_inner_right ℂ
      intro y
      have hi := LinearPMap.adjoint_isFormalAdjoint hD x (preimage F S hS y)
      rw [unbounded_preimage] at hi
      change ⟪T.adjoint x,S y⟫_ℂ = ⟪(x : H),F y⟫_ℂ at hi
      have hF : F.adjoint = F := hf.star_eq
      have hS' : S.adjoint = S := hs.star_eq
      calc
        _ = ⟪(x : H),F y⟫_ℂ := by
          simpa only [hF] using (ContinuousLinearMap.adjoint_inner_left F y (x : H))
        _ = ⟪T.adjoint x,S y⟫_ℂ := hi.symm
        _ = _ := by
          simpa only [hS'] using (ContinuousLinearMap.adjoint_inner_left S y (T.adjoint x)).symm
    have hR (x : T.adjoint.domain) : (x : H) ∈ S.range := by
      refine ⟨F (T.adjoint x)+S x,?_⟩
      change S (F (T.adjoint x)+S x) = (x : H)
      rw [map_add,← show F (S (T.adjoint x)) = S (F (T.adjoint x)) from
        congrArg (fun L : H →L[ℂ] H => L (T.adjoint x)) hcomm.eq,← he x]
      exact congrArg (fun L : H →L[ℂ] H => L (x : H)) hunit
    refine ⟨fun x hx => hR ⟨x,hx⟩,?_⟩
    intro x y h
    apply hS
    rw [← he,unbounded_resolvent_eq F S hS hcomm]
    exact congrArg F h
  · apply LinearPMap.IsFormalAdjoint.le_adjoint hD
    exact unbounded_symmetric F S hS hf hs hcomm

end BoundedTransform

end Bost.Amenable.HigsonKasparov
