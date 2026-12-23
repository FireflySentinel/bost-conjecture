module

public import Bost.Criterion.Universal.MeyerFiberPush
public import Bost.KK.Descent.Factorization.CycleGraphActual

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped unitInterval

namespace Bost.Criterion.Universal

open KK Statement Analytic KK.Factorization KK.Group

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (p : X.Cycle Y.path) (d : X.Cycle Y) (t : I)
  (f : KasparovFiberEvaluation p.toKasparovCycle t d.toKasparovCycle)

local instance fiberCornerCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance fiberPathCornerCStar : Fact (IsCStar 𝕜 Y.path.alg.carrier) := ⟨Y.path.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

local notation "P" => addEvenStandard p
local notation "D" => addEvenStandard d
local notation "s" => addedEvenStandard p
local notation "s'" => addedEvenStandard d

def addedFiber : KasparovFiberEvaluation (P).toKasparovCycle t (D).toKasparovCycle :=
  sumEvaluation f (homotopyFiber (EquivHom.zero X Y.path) t)

theorem addedFiber_create (a : Y.path.alg.carrier) :
    (addedFiber p d t f).map ((s).create a)=(s').create (a t) := by
  apply SumSpace.ext
  · change f.map 0=0
    exact map_zero _
  · rfl

theorem addedFiber_annihilate (x : (P).E.hilbert.V) :
    (s').annihilate ((addedFiber p d t f).map x)=((s).annihilate x) t := rfl

local notation "w" => fiberPushWitness (P) (D) t (addedFiber p d t f)
local notation "H" => pushGraphData (P) (D) (Y.ev t) (w)

theorem addedFiber_morita_square :
    (s).cornerData.corner.comp ((H).compactMap (s) (s')) =
      (Y.ev t).comp (s').cornerData.corner := by
  apply EquivHom.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  apply Amplify.ext_of_T (w).dense
  intro x b
  change (pushAmp (P) (D) (Y.ev t) (w) ((s).cornerData.cornerAdj a)).val ((w).T x b) =
    (s').cornerData.cornerOp (a t) ((w).T x b)
  rw [pushAmp_apply]
  change (D).E.hilbert.right b ((addedFiber p d t f).map ((s).cornerData.cornerOp a x)) =
    (s').cornerData.cornerOp (a t) ((D).E.hilbert.right b ((addedFiber p d t f).map x))
  rw [CornerData.cornerOp_apply,addedFiber_create]
  change (D).E.hilbert.right b ((s').create (a t*((s).annihilate x) t)) = _
  rw [(s').cornerData.create_right,CornerData.cornerOp_apply,(s').cornerData.annihilate_right,
    addedFiber_annihilate,mul_assoc]

end Bost.Criterion.Universal
