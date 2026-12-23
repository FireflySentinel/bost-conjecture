module

public import Bost.KK.Descent.Factorization.CycleAlgebraAction

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X X' Y Y' : Obj.{u} 𝕜 G}
  (c : X.Cycle Y) (d : X'.Cycle Y') (f : EquivHom X X')

local notation "D" => c.E.hilbert.adjointable
local notation "D'" => d.E.hilbert.adjointable
local notation "K" => compact (Matrix2.E X)

set_option backward.isDefEq.respectTransparency false

local instance cycleGraphDataCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleGraphDataTargetCStar : Fact (IsCStar 𝕜 Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩
local instance cycleGraphDataRealAlgebra : NormedAlgebra ℝ ↥D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleGraphDataTargetRealAlgebra : NormedAlgebra ℝ ↥D' := NormedAlgebra.restrictScalars ℝ 𝕜 _

section Abstract

variable {C C' R R' : Type*} [Ring R] [StarRing R] [Algebra 𝕜 R]
  [Ring R'] [StarRing R'] [Algebra 𝕜 R']

structure GraphAmplification (isCompact : R → Prop) (isCompact' : R' → Prop)
    (act : G → R → R) (act' : G → R' → R') (rho : C → R) (rho' : C' → R')
    (f : C → C') (p : R) (p' : R') (F : R) (F' : R') where
  amp : R →⋆ₙₐ[𝕜] R'
  compact : ∀ T : R, isCompact T → isCompact' (amp T)
  equivariant : ∀ g (T : R), amp (act g T) = act' g (amp T)
  rep : ∀ a : C, amp (rho a) = rho' (f a)
  left : ∀ T : R, amp (p * T) = p' * amp T
  right : ∀ T : R, amp (T * p) = amp T * p'
  operator : ∀ T : R, amp (T * F) = amp T * F'

end Abstract

set_option backward.isDefEq.respectTransparency true in
abbrev CycleGraphMapData :=
  GraphAmplification (𝕜 := 𝕜) (G := G) (C := X.alg.carrier) (C' := X'.alg.carrier) (R := ↥D) (R' := ↥D')
    (fun T => T.val ∈ c.E.hilbert.compactOperators)
    (fun T => T.val ∈ d.E.hilbert.compactOperators)
    (fun g T => translateAction c g T) (fun g T => translateAction d g T)
    (fun a => repHom c a) (fun a => repHom d a) (fun a => f.toHom a)
    (evenProjection c) (evenProjection d) c.operator d.operator

namespace CycleGraphMapData

variable {c d f} (H : CycleGraphMapData c d f)

def comp {X'' Y'' : Obj.{u} 𝕜 G} {e : X''.Cycle Y''} {f' : EquivHom X' X''}
    (J : CycleGraphMapData d e f') : CycleGraphMapData c e (f.comp f') where
  amp := J.amp.comp H.amp
  compact T hT := J.compact (H.amp T) (H.compact T hT)
  equivariant g T := (congrArg J.amp (H.equivariant g T)).trans (J.equivariant g (H.amp T))
  rep a := (congrArg J.amp (H.rep a)).trans (J.rep (f.toHom a))
  left T := (congrArg J.amp (H.left T)).trans (J.left (H.amp T))
  right T := (congrArg J.amp (H.right T)).trans (J.right (H.amp T))
  operator T := (congrArg J.amp (H.operator T)).trans (J.operator (H.amp T))


end CycleGraphMapData

end Bost.KK.Factorization
