module

public import Bost.KK.Orbit.OpenSubgroupFunctor
public import Bost.KK.Orbit.OpenSubgroupSuspension
public import Bost.MeyerNest.KKCone.Basic
public import Bost.LocallyCompact.InducedPathSections

@[expose] public noncomputable section

open Set Topology Filter CategoryTheory unitInterval
open scoped Classical ZeroAtInfty

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact MeyerNest

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) {X Y : Obj.{u} 𝕜 U} (f : EquivHom X Y)

local notation "T" => Cosets U
local notation "AX" => X.alg.carrier
local notation "AY" => Y.alg.carrier
local notation "Q" => Cone.sub (KKCone.hom f)
local notation "P" => Cone.sub (KKCone.hom (indHom U f))

def indConeFst (a : C₀(T,Q)) : C₀(T,AX) :=
  HilbertModule.sectionOfNormBound (fun i => (a i).val.1) a 1 (fun i => by
    rw [one_mul]
    exact le_max_left _ _)

def indConePaths (a : C₀(T,Q)) : C₀(T,C(I,AY)) :=
  HilbertModule.sectionOfNormBound (fun i => (a i).val.2) a 1 (fun i => by
    rw [one_mul]
    exact le_max_right _ _)

def indConeCurry (a : C₀(T,Q)) : P :=
  ⟨(indConeFst U f a,fiberPathsToSectionPath (indConePaths U f a)),by
    constructor
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      exact (a i).property.1
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      exact (a i).property.2⟩

def indConeUncurry (p : P) : C₀(T,Q) where
  toFun i := ⟨(p.val.1 i,sectionPathToFiberPaths (𝕜 := 𝕜) p.val.2 i),by
    constructor
    · exact congrArg (fun z : C₀(T,AY) => z i) p.property.1
    · exact congrArg (fun z : C₀(T,AY) => z i) p.property.2⟩
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp p.val.1.zero_at_infty' ε hε,
      Metric.tendsto_nhds.mp (sectionPathToFiberPaths (𝕜 := 𝕜) p.val.2).zero_at_infty' ε hε] with i h₁ h₂
    rw [dist_zero_right] at h₁ h₂ ⊢
    exact max_lt h₁ h₂

omit [LocallyCompactSpace G] [T2Space G] in
theorem indConeCurry_fst (a : C₀(T,Q)) (i : T) :
    (indConeCurry U f a).val.1 i = (a i).val.1 := rfl

omit [LocallyCompactSpace G] [T2Space G] in
theorem indConeCurry_snd (a : C₀(T,Q)) (t : I) (i : T) :
    (indConeCurry U f a).val.2 t i = (a i).val.2 t := rfl

omit [LocallyCompactSpace G] [T2Space G] in
theorem indConeCurry_bijective : Function.Bijective (indConeCurry U f) := by
  constructor
  · apply Function.LeftInverse.injective (g := indConeUncurry U f)
    intro a
    apply ZeroAtInftyContinuousMap.ext
    intro i
    apply Subtype.ext
    apply Prod.ext
    · change (indConeCurry U f a).val.1 i = (a i).val.1
      exact indConeCurry_fst U f a i
    · apply ContinuousMap.ext
      intro t
      exact indConeCurry_snd U f a t i
  · apply Function.RightInverse.surjective (g := indConeUncurry U f)
    intro p
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (indConeUncurry U f p)).val.1 i = p.val.1 i
      rw [indConeCurry_fst]
      rfl
    · apply ContinuousMap.ext
      intro t
      apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (indConeUncurry U f p)).val.2 t i = p.val.2 t i
      rw [indConeCurry_snd]
      rfl

def indConeRawHom : C₀(T,Q) →⋆ₙₐ[𝕜] P where
  toFun := indConeCurry U f
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f 0).val.1 i = 0
      rw [indConeCurry_fst]
      rfl
    · apply ContinuousMap.ext
      intro t
      apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f 0).val.2 t i = 0
      rw [indConeCurry_snd]
      rfl
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (a+b)).val.1 i =
        (indConeCurry U f a).val.1 i + (indConeCurry U f b).val.1 i
      rfl
    · apply ContinuousMap.ext
      intro t
      apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (a+b)).val.2 t i =
        (indConeCurry U f a).val.2 t i + (indConeCurry U f b).val.2 t i
      rfl
  map_mul' a b := by
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (a*b)).val.1 i =
        (indConeCurry U f a).val.1 i * (indConeCurry U f b).val.1 i
      rfl
    · apply ContinuousMap.ext
      intro t
      apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (a*b)).val.2 t i =
        (indConeCurry U f a).val.2 t i * (indConeCurry U f b).val.2 t i
      rfl
  map_smul' r a := by
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (r • a)).val.1 i = r • (indConeCurry U f a).val.1 i
      rfl
    · apply ContinuousMap.ext
      intro t
      apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (r • a)).val.2 t i = r • (indConeCurry U f a).val.2 t i
      rfl
  map_star' a := by
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (star a)).val.1 i = star ((indConeCurry U f a).val.1 i)
      rfl
    · apply ContinuousMap.ext
      intro t
      apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (star a)).val.2 t i = star ((indConeCurry U f a).val.2 t i)
      rfl

def indConeHom : EquivHom (indObj U (KKCone.obj f)) (KKCone.obj (indHom U f)) where
  toHom := indConeRawHom U f
  equivariant g a := by
    apply Subtype.ext
    apply Prod.ext
    · apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (indAction U (KKCone.obj f) g a)).val.1 i =
        indAction U X g (indConeCurry U f a).val.1 i
      rfl
    · apply ContinuousMap.ext
      intro t
      apply ZeroAtInftyContinuousMap.ext
      intro i
      change (indConeCurry U f (indAction U (KKCone.obj f) g a)).val.2 t i =
        indAction U Y g ((indConeCurry U f a).val.2 t) i
      rfl

def indConeIso : indObj U (KKCone.obj f) ≅ KKCone.obj (indHom U f) :=
  KKCone.isoOfBijective (indConeHom U f) (indConeCurry_bijective U f)

omit [LocallyCompactSpace G] [T2Space G] in
theorem indConeProj : (indConeHom U f).comp (KKCone.proj (indHom U f)) =
    indHom U (KKCone.proj f) := by
  apply EquivHom.ext
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro i
  exact indConeCurry_fst U f a i

omit [LocallyCompactSpace G] [T2Space G] in
theorem indConeIncl : (indHom U (KKCone.incl f)).comp (indConeHom U f) =
    (indSuspensionHom U Y 1).comp (KKCone.incl (indHom U f)) := by
  apply EquivHom.ext
  intro a
  apply Subtype.ext
  apply Prod.ext
  · apply ZeroAtInftyContinuousMap.ext
    intro i
    rfl
  · apply ContinuousMap.ext
    intro t
    apply ZeroAtInftyContinuousMap.ext
    intro i
    let b : C₀(T,Susp 1 AY) := a
    change Cone.interior (Y := Y.alg) (b i) t = (Cone.interior (Y := (indObj U Y).alg) (indSuspensionCurry U Y 1 b) t) i
    erw [Cone.interior_apply',Cone.interior_apply']
    split_ifs <;> rfl

end Bost.KK.Orbit
