module

public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.Criterion.Universal.ModuleCorner

@[expose] public noncomputable section

open TensorProduct ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Criterion.Universal.HilbertTensor

open KK Statement Analytic

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (E : EquivariantHilbertModule.{u} X.alg.action) (V : GHilbertSpace 𝕜 G)
  (v : V.H) (hv : ‖v‖=1)

local instance tensorCornerCStar : Fact (IsCStar 𝕜 X.alg.carrier) := ⟨X.admissible.2.1⟩
local notation "M" => E.hilbert
local notation "P" => pre E.hilbert V.H
local notation "N" => hilb E.hilbert V.H

set_option backward.isDefEq.respectTransparency false

def create : (M).V →L[𝕜] (N).V := tmul M V.H v

def annihilateLin : (P).X →ₗ[𝕜] (M).V :=
  TensorProduct.lift ((LinearMap.lsmul 𝕜 (M).V).comp (innerSL 𝕜 v).toLinearMap)

theorem annihilateLin_tmul (w : V.H) (x : (M).V) :
    annihilateLin E V v (w ⊗ₜ x)=inner 𝕜 v w • x := rfl

theorem create_pair (x : (M).V) (z : (P).X) :
    (N).inner (create E V v x) ((P).embed z)=(M).inner x (annihilateLin E V v z) := by
  change V.H ⊗[𝕜] (M).V at z
  induction z with
  | tmul w y => rw [← tmul_apply,create,inner_tmul,annihilateLin_tmul,(M).inner_smul]
  | add z w hz hw => rw [map_add,(N).inner_add,hz,hw,map_add,(M).inner_add]

include hv in
theorem annihilateLin_bound (z : (P).X) : ‖annihilateLin E V v z‖≤‖(P).embed z‖ := by
  let x := annihilateLin E V v z
  have h := (N).inner_bound (create E V v x) ((P).embed z)
  change ‖(N).inner (create E V v x) ((P).embed z)‖ ≤ ‖tmul M V.H v x‖*‖(P).embed z‖ at h
  rw [create_pair,norm_tmul,hv,one_mul,show annihilateLin E V v z=x from rfl,(M).inner_norm,pow_two] at h
  change ‖x‖≤_
  rcases eq_or_lt_of_le (norm_nonneg x) with h₀ | hp
  · rw [← h₀]; positivity
  · exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_comm] using h)

def annihilateSep : (P).Sep →ₗ[𝕜] (M).V :=
  (P).radical.liftQ (annihilateLin E V v) (fun x hx => by
    have h := annihilateLin_bound E V v hv x
    have hz : (P).embed x = 0 := by
      have hsq := (P).norm_embed_sq x
      rw [((P).mem_radical x).mp hx,norm_zero,pow_two] at hsq
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hsq)
    rw [hz,norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

local instance tensorCornerSepNormedGroup : NormedAddCommGroup (P).Sep := (P).sepNormedAddCommGroup
local instance tensorCornerSepNormedSpace : NormedSpace 𝕜 (P).Sep := (P).sepNormedSpace

def annihilateSepCLM : (P).Sep →L[𝕜] (M).V :=
  (annihilateSep E V v hv).mkContinuous 1 fun x => by
    induction x using Submodule.Quotient.induction_on with | _ x =>
    rw [one_mul]
    exact (annihilateLin_bound E V v hv x).trans_eq (UniformSpace.Completion.norm_coe _)

def annihilate : (N).V →L[𝕜] (M).V := (annihilateSepCLM E V v hv).extend (P).inclusion

theorem annihilate_embed (z : (P).X) : annihilate E V v hv ((P).embed z)=annihilateLin E V v z :=
  ContinuousLinearMap.extend_eq _ (P).dense_inclusion (P).isUniformInducing_inclusion (Submodule.Quotient.mk z)

theorem annihilate_tmul (w : V.H) (x : (M).V) :
    annihilate E V v hv (tmul M V.H w x)=inner 𝕜 v w • x := by
  rw [tmul_apply,annihilate_embed,annihilateLin_tmul]

theorem create_adjoint (x : (M).V) (z : (N).V) :
    (N).inner (create E V v x) z=(M).inner x (annihilate E V v hv z) := by
  refine isClosed_property (P).denseRange_embed (isClosed_eq ((N).innerCLM _).continuous
    (((M).innerCLM x).continuous.comp (annihilate E V v hv).continuous)) (fun y => ?_) z
  change (N).inner (create E V v x) ((P).embed y)=(M).inner x (annihilate E V v hv ((P).embed y))
  rw [annihilate_embed,create_pair]

theorem annihilate_create (x : (M).V) : annihilate E V v hv (create E V v x)=x := by
  rw [create,annihilate_tmul,inner_self_eq_norm_sq_to_K,hv]
  simp

def scalarEmbedding (hfix : ∀ g, V.U g v=v) : ModuleEmbedding E (equivariant V E) where
  map := create E V v
  adjoint := annihilate E V v hv
  adjoint_inner := create_adjoint E V v hv
  left_inverse := annihilate_create E V v hv
  equivariant g x := by
    change tmul M V.H v (E.act g x)=(equivariant V E).act g (tmul M V.H v x)
    rw [act_tmul,hfix]

end Bost.Criterion.Universal.HilbertTensor
