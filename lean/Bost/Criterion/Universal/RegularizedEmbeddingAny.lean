module

public import Bost.Criterion.Universal.RegularizedEmbedding

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Universal

open KK Statement Analytic

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]


local instance regularizedSmallGroup : Small.{0} G := small_secondCountable G
local notation "q" => MulEquiv.toMonoidHom (Shrink.mulEquiv (α:=G))
local notation "q'" => MulEquiv.toMonoidHom (MulEquiv.symm (Shrink.mulEquiv (α:=G)))

set_option backward.isDefEq.respectTransparency false

def regularAny (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] : GHilbertSpace 𝕜 G :=
  let V := regularHilbert (𝕜:=𝕜) (smallGroupCompact G)
  { H := (V).H
    normed := V.normed
    inner := V.inner
    complete := V.complete
    separable := V.separable
    U := V.U.comp (Shrink.mulEquiv (α:=G)).symm.toMonoidHom
    isUnitary := fun _ => V.isUnitary _
    continuous := fun x => (V.continuous x).comp (Shrink.homeomorph G).continuous
    unit := V.unit
    norm_unit := V.norm_unit }

variable (X : Obj.{u} 𝕜 G)

def shrinkObj : Obj.{u} 𝕜 (Shrink.{0} G) where
  alg := { carrier := X.alg.carrier, action := X.alg.action.pullbackGroup q }
  admissible := ⟨⟨fun g a => IsometricAction.PreservesStar.map_star (α:=X.alg.action) (q g) a⟩,
    X.admissible.2.1,X.admissible.2.2⟩
  continuous := X.continuous.pullbackGroup q (Shrink.homeomorph G).symm.continuous

variable {X} (E N : EquivariantHilbertModule.{u} X.alg.action) [E.StronglyContinuous] [N.StronglyContinuous]

abbrev shrinkEquivariant : EquivariantHilbertModule (shrinkObj X).alg.action :=
  E.pullbackGroupAs q _ fun _ _ => rfl

instance shrinkEquivariantContinuous : (shrinkEquivariant E).StronglyContinuous :=
  (inferInstance : E.StronglyContinuous).pullbackGroupAs q (Shrink.homeomorph G).symm.continuous _ (fun _ _ => rfl)

local instance regularizedAnyCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local instance regularizedAnyShrinkCStar : Fact (IsCStar 𝕜 (shrinkObj X).alg.carrier) := ⟨X.admissible.2.1⟩

local notation "V" => regularAny (𝕜:=𝕜) G
local notation "W" => regularHilbert (𝕜:=𝕜) (smallGroupCompact G)

omit [E.StronglyContinuous] in
theorem regularAny_action (g : G) (x : (HilbertTensor.equivariant (V) E).hilbert.V) :
    (HilbertTensor.equivariant (V) E).act g x =
      (HilbertTensor.equivariant (W) (shrinkEquivariant E)).act (q' g) x := by
  change HilbertTensor.actionCLM (V) E g x=HilbertTensor.actionCLM (W) (shrinkEquivariant E) (q' g) x
  have h : HilbertTensor.actionCLM (V) E g=HilbertTensor.actionCLM (W) (shrinkEquivariant E) (q' g) := by
    apply HilbertTensor.ext_tmul
    intro v z
    rw [HilbertTensor.actionCLM_tmul (V) E g v z]
    change HilbertTensor.tmul E.hilbert (V).H ((V).U g v) (E.act g z) =
      HilbertTensor.actionCLM (W) (shrinkEquivariant E) (q' g)
        (HilbertTensor.tmul (shrinkEquivariant E).hilbert (W).H v z)
    rw [HilbertTensor.actionCLM_tmul (W) (shrinkEquivariant E) (q' g) v z]
    change HilbertTensor.tmul E.hilbert (V).H ((W).U (q' g) v) (E.act g z) =
      HilbertTensor.tmul E.hilbert (V).H ((W).U (q' g) v) (E.act (q (q' g)) z)
    rw [show q (q' g)=g from (Shrink.mulEquiv (α:=G)).apply_symm_apply g]
  exact congrArg (fun T : _ →L[𝕜] _ => T x) h

variable (A : E.hilbert.V →L[𝕜] N.hilbert.V) (B : N.hilbert.V →L[𝕜] E.hilbert.V)
  (ha : ∀ x y, N.hilbert.inner (A x) y=E.hilbert.inner x (B y)) (hi : Function.LeftInverse B A)

def regularizedTensorEmbeddingAny : ModuleEmbedding (HilbertTensor.equivariant (V) E) (HilbertTensor.equivariant (V) N) := by
  let i := regularizedTensorEmbedding (shrinkEquivariant E) (shrinkEquivariant N) (smallGroupCompact G) A B ha hi
  exact ⟨i.map,i.adjoint,i.adjoint_inner,i.left_inverse,fun g x => by
    rw [regularAny_action E,regularAny_action N]
    exact i.equivariant (q' g) x⟩

end Bost.Criterion.Universal
