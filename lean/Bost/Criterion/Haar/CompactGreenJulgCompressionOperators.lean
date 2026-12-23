module

public import Bost.Criterion.Haar.CompactGreenJulgCompression

@[expose] public noncomputable section

namespace Bost.Analytic.HilbertModule

open Set

variable {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)
  (V : Submodule ℂ M.V) (hV : IsClosed (V : Set M.V))
  (hr : ∀ (b : B) (v : V), M.right b v.val ∈ V)
  (p : M.adjointable) (hp : p*p=p) (hs : star p=p)
  (he : (V : Set M.V) = Set.range p.val)

local notation "N" => M.closedModule V hV hr

include he in
theorem closedModule_preserves (T : M.adjointable) (hT : Commute T p) :
    MapsTo T.val (V : Set M.V) V := by
  rw [he]
  rintro _ ⟨x,rfl⟩
  exact ⟨T.val x,congrArg (fun S : M.adjointable => S.val x) hT.eq.symm⟩

include hs in
theorem closedModule_star_commute (T : M.adjointable) (hT : Commute T p) : Commute (star T) p := by
  apply Commute.symm
  change p*star T=star T*p
  have h := congrArg star hT.eq
  rw [star_mul,star_mul,hs] at h
  exact h

include hp hs he in
theorem closedModule_commute (T : M.adjointable)
    (hT : MapsTo T.val (V : Set M.V) V)
    (hS : MapsTo (star T).val (V : Set M.V) V) : Commute T p := by
  have ha (S : M.adjointable) (h : MapsTo S.val (V : Set M.V) V) : p*(S*p)=S*p := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have hx : p.val x ∈ (V : Set M.V) := by rw [he]; exact ⟨x,rfl⟩
    have hv : S.val (p.val x) ∈ range p.val := by rw [← he]; exact h hx
    obtain ⟨y,hy⟩ := hv
    change p.val (S.val (p.val x))=S.val (p.val x)
    rw [← hy]
    exact congrArg (fun T : M.adjointable => T.val y) hp
  have h₁ := ha T hT
  have h₂ := congrArg star (ha (star T) hS)
  rw [star_mul,star_mul,star_star,hs] at h₂
  exact h₁.symm.trans (by rw [← mul_assoc,h₂])

def closedModuleRestrict (T : M.adjointable) (hT : Commute T p) : (N).adjointable :=
  ⟨M.restrictOperator V T.val (closedModule_preserves M V p he T hT),
    M.restrictOperator V (star T).val (closedModule_preserves M V p he (star T) (closedModule_star_commute M p hs T hT)),
    fun x y => (M.isAdjoint_star T) x.val y.val⟩

theorem closedModuleRestrict_apply (T : M.adjointable) (hT : Commute T p) (x : (N).V) :
    ((closedModuleRestrict M V hV hr p hs he T hT).val x).val = T.val x.val := rfl

theorem closedModuleRestrict_star (T : M.adjointable) (hT : Commute T p) :
    star (closedModuleRestrict M V hV hr p hs he T hT)=
      closedModuleRestrict M V hV hr p hs he (star T) (closedModule_star_commute M p hs T hT) := by
  apply Subtype.ext
  apply ((N).isAdjoint_star _).unique
  exact fun x y => (M.isAdjoint_star T) x.val y.val

theorem closedModuleRestrict_mul (T U : M.adjointable) (hT : Commute T p) (hU : Commute U p) :
    closedModuleRestrict M V hV hr p hs he (T*U) (hT.mul_left hU) =
      closedModuleRestrict M V hV hr p hs he T hT * closedModuleRestrict M V hV hr p hs he U hU := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rfl

include hp hs in
theorem closedModuleRestrict_compact (T : M.adjointable) (hT : Commute T p)
    (hK : (T*p).val ∈ M.compactOperators) :
    (closedModuleRestrict M V hV hr p hs he T hT).val ∈ (N).compactOperators := by
  have heq : (closedModuleRestrict M V hV hr p hs he T hT).val =
      (closedModuleProject M V hV hr p he).comp ((T*p).val.comp (closedModuleInclude M V hV hr)) := by
    ext x
    apply Subtype.ext
    change T.val x.val = p.val (T.val (p.val x.val))
    have hfix : p.val x.val=x.val := congrArg Subtype.val (closedModuleProject_include M V hV hr p hp he x)
    rw [hfix]
    have hy := closedModule_preserves M V p he T hT x.property
    exact (congrArg Subtype.val (closedModuleProject_include M V hV hr p hp he ⟨T.val x.val,hy⟩)).symm
  rw [heq]
  exact closedModuleProject_compact M V hV hr p hp hs he (T*p).val hK

end Bost.Analytic.HilbertModule
