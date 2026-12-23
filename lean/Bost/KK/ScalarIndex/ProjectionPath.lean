module

public import Bost.Criterion.Haar.CompactGreenJulgProjectionCycle
public import Bost.KK.Unit.RepresentationPath

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Classical unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar _root_.Bost.KK.Group Factorization

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {G : Type v} [Group G] [TopologicalSpace G]
  {β : IsometricAction 𝕜 G B} [β.StronglyContinuous]
  (E : EquivariantHilbertModule.{w} β) [E.StronglyContinuous] (hE : E.hilbert.CountablyGenerated)

local notation "H" => E.hilbert
local notation "D" => HilbertModule.adjointable (H)
local notation "L" => sumModule (H) (H)
local notation "τ" => (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜)

variable (p q : C(I,E.hilbert.adjointable)) (hp : ∀ t, p t*p t=p t) (hq : ∀ t, q t*q t=q t)
  (hps : ∀ t, star (p t)=p t) (hqs : ∀ t, star (q t)=q t)
  (hpg : ∀ t g, E.translate g (p t)=p t) (hqg : ∀ t g, E.translate g (q t)=q t)
  (he : ∀ t, (p t).val-(q t).val ∈ E.hilbert.compactOperators)

abbrev projectionPathFamily (t : I) : ContinuousKasparovCycle.{v,0,0,u,w} (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜) β :=
  Criterion.Haar.greenRelativeProjectionCycle E hE (p t) (q t) (hp t) (hq t)
    (hps t) (hqs t) (hpg t) (hqg t) (he t)

theorem projectionPathFamily_representation_continuous (z : 𝕜) :
    Continuous (fun t => (show (L).V →L[𝕜] (L).V from
      (projectionPathFamily E hE p q hp hq hps hqs hpg hqg he t).representation z)) := by
  change Continuous (fun t => diagOp (H) (H) (z • (p t).val) (z • (q t).val))
  have hp' : Continuous (fun t => (p t).val) := continuous_subtype_val.comp p.continuous
  have hq' : Continuous (fun t => (q t).val) := continuous_subtype_val.comp q.continuous
  have hz : Continuous (fun _ : I => z) := continuous_const
  have h : Continuous (fun t => (diagOpCLM (H) (H)) (z • (p t).val,z • (q t).val)) :=
    (diagOpCLM (H) (H)).continuous.comp ((hz.smul hp').prodMk (hz.smul hq'))
  exact h

local notation "c" => projectionPathFamily E hE p q hp hq hps hqs hpg hqg he

def projectionPathRepresentation : 𝕜 →ₙₐ[𝕜] C(I,(L).V →L[𝕜] (L).V) where
  toFun z := ⟨fun t => (c t).representation z,
    projectionPathFamily_representation_continuous E hE p q hp hq hps hqs hpg hqg he z⟩
  map_zero' := ContinuousMap.ext fun t => map_zero (c t).representation
  map_add' z w := ContinuousMap.ext fun t => map_add (c t).representation z w
  map_mul' z w := ContinuousMap.ext fun t => map_mul (c t).representation z w
  map_smul' z w := ContinuousMap.ext fun t => map_smul (c t).representation z w

set_option backward.isDefEq.respectTransparency false in
def projectionPathData : RepresentationPath (c 0) where
  repr := projectionPathRepresentation E hE p q hp hq hps hqs hpg hqg he
  repr_star z t := (c t).representation_star z
  repr_bound z t := (c t).representation_bound z
  repr_even z t := (c t).representation_even z
  repr_equivariant g z t := (c t).representation_equivariant g z
  compact_commutator z t := (c t).compact_commutator z
  compact_square z t := (c t).compact_square z
  compact_adjoint z t := (c t).compact_adjoint z
  compact_equivariance g z t := (c t).compact_equivariance g z
  continuous_defect z := by
    change Continuous (fun v : G × I =>
      ((sumEquivariant E E).translateMap v.1 (swapAdj (H)).val-(swapAdj (H)).val) * (show (L).V →L[𝕜] (L).V from (c v.2).representation z))
    refine (continuous_const : Continuous (fun _ : G × I => (0 : (L).V →L[𝕜] (L).V))).congr fun v => ?_
    rw [pairSwitch_fixed E v.1,sub_self,zero_mul]

def projectionPathHomotopy : ContinuousKasparovHomotopy (c 0) (c 1) :=
  (projectionPathData E hE p q hp hq hps hqs hpg hqg he).homotopy

end Bost.KK.ScalarIndex
