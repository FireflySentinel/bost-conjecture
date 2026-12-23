module

public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.KK.Homomorphism

@[expose] public noncomputable section

open TopologicalSpace TensorProduct ContinuousLinearMap

namespace Bost.Criterion.Universal

open KK Statement Analytic

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    (X : Obj.{u} 𝕜 G) (V : GHilbertSpace 𝕜 G)

local instance selfTensorCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=X.alg.carrier)
local notation "P" => pre (𝕜:=𝕜) X.alg.carrier V.H
local notation "Q" => HilbertTensor.pre (M) V.H

set_option backward.isDefEq.respectTransparency false

theorem selfTensor_pair (x y : V.H ⊗[𝕜] X.alg.carrier) :
    (P).pair x y=(Q).pair x y := by
  induction x with
  | tmul v a =>
    induction y with
    | tmul w b => rfl
    | add y z hy hz => rw [map_add,map_add,hy,hz]
  | add x z hx hz => rw [(P).pair_add_left,(Q).pair_add_left,hx,hz]

def fromSelfTensor : (P).toModule.V →L[𝕜] (Q).toModule.V :=
  (P).extend Q LinearMap.id 1 zero_le_one (fun x => by
    change ‖(Q).pair x x‖ ≤ 1^2 * ‖(P).pair x x‖
    rw [selfTensor_pair X V x x,one_pow,one_mul])

def toSelfTensor : (Q).toModule.V →L[𝕜] (P).toModule.V :=
  (Q).extend P LinearMap.id 1 zero_le_one (fun x => by
    change ‖(P).pair x x‖ ≤ 1^2 * ‖(Q).pair x x‖
    rw [selfTensor_pair X V x x,one_pow,one_mul])

theorem fromSelfTensor_embed (x : (P).X) : fromSelfTensor X V ((P).embed x)=(Q).embed x :=
  (P).extend_embed Q LinearMap.id 1 zero_le_one _ _

theorem toSelfTensor_embed (x : (Q).X) : toSelfTensor X V ((Q).embed x)=(P).embed x :=
  (Q).extend_embed P LinearMap.id 1 zero_le_one _ _

theorem selfTensor_adjoint (x : (P).toModule.V) (y : (Q).toModule.V) :
    (Q).toModule.inner (fromSelfTensor X V x) y=(P).toModule.inner x (toSelfTensor X V y) :=
  (P).inner_extend_adjoint Q LinearMap.id 1 zero_le_one _ LinearMap.id 1 zero_le_one _
    (fun a b => (selfTensor_pair X V a b).symm) x y

theorem selfTensor_left_inverse : Function.LeftInverse (toSelfTensor X V) (fromSelfTensor X V) := by
  intro x
  refine isClosed_property (P).denseRange_embed (isClosed_eq
    ((toSelfTensor X V).continuous.comp (fromSelfTensor X V).continuous) continuous_id) (fun z => ?_) x
  change toSelfTensor X V (fromSelfTensor X V ((P).embed z))=(P).embed z
  rw [fromSelfTensor_embed,toSelfTensor_embed]

theorem selfTensor_right_inverse : Function.RightInverse (toSelfTensor X V) (fromSelfTensor X V) := by
  intro x
  refine isClosed_property (Q).denseRange_embed (isClosed_eq
    ((fromSelfTensor X V).continuous.comp (toSelfTensor X V).continuous) continuous_id) (fun z => ?_) x
  change fromSelfTensor X V (toSelfTensor X V ((Q).embed z))=(Q).embed z
  rw [toSelfTensor_embed,fromSelfTensor_embed]

end Bost.Criterion.Universal
