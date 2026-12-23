module

public import Bost.MeyerNest.ClosedInductionHom
public import Bost.MeyerNest.KKCone.Basic
public import Bost.Almost.InducedPathCoefficients

@[expose] public noncomputable section

open CategoryTheory Set Topology unitInterval
open scoped BoundedContinuousFunction

namespace Bost.MeyerNest.ClosedInduction

open KK Analytic Statement Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (K : Subgroup G) [IsClosed (K : Set G)]
  {X Y : Obj.{max u v} ℂ K} (f : EquivHom X Y)

local notation "Q" => Cone.sub (KKCone.hom f)
local notation "D" => Induced K (GAlgebra.action (Obj.alg (KKCone.obj f)))
local notation "P" => Cone.sub (KKCone.hom (indHom K f))
local notation "α" => X.alg.action
local notation "β" => Y.alg.action

def indConePaths (a : D) : Induced K (sectionAction (J := I) β) := by
  let p := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun g => (a.val g).val.2)
    (continuous_snd.comp (continuous_subtype_val.comp a.val.continuous))
    ‖a‖ (fun g => (le_max_right _ _).trans (a.norm_apply_le g))
  refine ⟨p,fun g k => ?_,a.vanishes.mono (fun g => le_max_right _ _)⟩
  apply ContinuousMap.ext
  intro t
  exact congrArg (fun q : Q => q.val.2 t) (a.apply_mul g k)

def indConeCurry (a : D) : P :=
  ⟨((indHom K (KKCone.proj f)).toHom a,
    inducedPathToContinuous K (indConePaths K f a)), by
      constructor
      · apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro g
        exact (a.val g).property.1
      · apply Subtype.ext
        apply BoundedContinuousFunction.ext
        intro g
        exact (a.val g).property.2⟩

@[simp] theorem indConeCurry_fst (a : D) (g : G) :
    ((indConeCurry K f a).val.1).val g = (a.val g).val.1 := rfl

@[simp] theorem indConeCurry_snd (a : D) (t : I) (g : G) :
    ((indConeCurry K f a).val.2 t).val g = (a.val g).val.2 t := rfl

def indConeUncurry (p : P) : D := by
  let y := continuousToInducedPath K p.val.2
  let a (g : G) : Q := ⟨(p.val.1.val g, y.val g), by
    constructor
    · exact congrArg (fun z : Induced K β => z.val g) p.property.1
    · exact congrArg (fun z : Induced K β => z.val g) p.property.2⟩
  let b := BoundedContinuousFunction.ofNormedAddCommGroup a
    (Continuous.subtype_mk (p.val.1.val.continuous.prodMk y.val.continuous) _)
    (max ‖p.val.1‖ ‖y‖) (fun g =>
      max_le_max (p.val.1.norm_apply_le g) (y.norm_apply_le g))
  refine ⟨b,fun g k => ?_,?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · exact p.val.1.apply_mul g k
    · exact y.apply_mul g k
  · intro ε hε
    obtain ⟨L,hL,hx⟩ := p.val.1.vanishes ε hε
    obtain ⟨M,hM,hy⟩ := y.vanishes ε hε
    refine ⟨L ∪ M,hL.union hM,fun g hg => ?_⟩
    simp only [Set.mem_union,not_or] at hg
    exact max_lt (hx g hg.1) (hy g hg.2)

theorem indConeCurry_bijective : Function.Bijective (indConeCurry K f) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : P => z.val.1.val g) h
    · apply ContinuousMap.ext
      intro t
      exact congrArg (fun z : P => (z.val.2 t).val g) h
  · intro p
    refine ⟨indConeUncurry K f p,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact BoundedContinuousFunction.ext (fun _ => by with_unfolding_all rfl)
    · apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      exact BoundedContinuousFunction.ext (fun _ => by with_unfolding_all rfl)

def indConeHom : EquivHom ((KKCone.obj f).ind K) (KKCone.obj (indHom K f)) where
  toHom := {
    toFun := indConeCurry K f
    map_zero' := Subtype.ext (Prod.ext
      (Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))
      (ContinuousMap.ext (fun _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))))
    map_add' _ _ := Subtype.ext (Prod.ext
      (Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))
      (ContinuousMap.ext (fun _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))))
    map_mul' _ _ := Subtype.ext (Prod.ext
      (Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))
      (ContinuousMap.ext (fun _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))))
    map_smul' _ _ := Subtype.ext (Prod.ext
      (Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))
      (ContinuousMap.ext (fun _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))))
    map_star' _ := Subtype.ext (Prod.ext
      (Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))
      (ContinuousMap.ext (fun _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl))))) }
  equivariant _ _ := Subtype.ext (Prod.ext
    (Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))
    (ContinuousMap.ext (fun _ => Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)))))

def indConeIso : (KKCone.obj f).ind K ≅ KKCone.obj (indHom K f) :=
  KKCone.isoOfBijective (indConeHom K f) (indConeCurry_bijective K f)

end Bost.MeyerNest.ClosedInduction
