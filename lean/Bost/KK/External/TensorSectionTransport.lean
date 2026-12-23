module

public import Bost.KK.External.TensorAlgebra
public import Bost.LocallyCompact.C0SectionAction
public import Bost.LocallyCompact.KasparovCycle

@[expose] public noncomputable section

open Bost.Analytic Bost.LocallyCompact OAI.WeakPureInfiniteness TopologicalSpace ContinuousLinearMap

namespace Bost.KK.External

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G]
    {X : Type w} [TopologicalSpace X] [MulAction G X]
    {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (α : IsometricAction ℂ G A) [α.PreservesStar] (T : SectionTransport G X D)

def minimalSectionTransport (g : G) (x : X) :
    MinimalTensor A D →⋆ₙₐ[ℂ] MinimalTensor A D :=
  minimalMapBoth (actionHom α g) (T.transport g x)

theorem minimalSectionTransport_one (x : X) (b : MinimalTensor A D) :
    minimalSectionTransport α T 1 x b = b := by
  have hα : actionHom α 1 = NonUnitalStarAlgHom.id ℂ A := NonUnitalStarAlgHom.ext α.one_apply
  have hT : T.transport 1 x = NonUnitalStarAlgHom.id ℂ D := NonUnitalStarAlgHom.ext (T.transport_one x)
  rw [minimalSectionTransport,hα,hT,minimalMapBoth_id]
  rfl

theorem minimalSectionTransport_mul (g h : G) (x : X) (b : MinimalTensor A D) :
    minimalSectionTransport α T (g*h) x b =
      minimalSectionTransport α T g x (minimalSectionTransport α T h (g⁻¹ • x) b) := by
  have hα : actionHom α (g*h) = (actionHom α g).comp (actionHom α h) :=
    NonUnitalStarAlgHom.ext (α.mul_apply g h)
  have hT : T.transport (g*h) x = (T.transport g x).comp (T.transport h (g⁻¹ • x)) :=
    NonUnitalStarAlgHom.ext (T.transport_mul g h x)
  rw [minimalSectionTransport,hα,hT,minimalMapBoth_comp]
  rfl

theorem minimalSectionTransport_norm (g : G) (x : X) (b : MinimalTensor A D) :
    ‖minimalSectionTransport α T g x b‖ = ‖b‖ := by
  apply le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ _) _
  have h := NonUnitalStarAlgHom.norm_apply_le (minimalSectionTransport α T g⁻¹ (g⁻¹ • x))
    (minimalSectionTransport α T g x b)
  have h' := minimalSectionTransport_mul α T g⁻¹ g (g⁻¹ • x) b
  rw [inv_inv,smul_inv_smul, inv_mul_cancel,minimalSectionTransport_one] at h'
  exact (congrArg norm h').le.trans h

variable [α.StronglyContinuous]

def minimalSectionTransportCLM (p : G × X) : MinimalTensor A D →L[ℂ] MinimalTensor A D :=
  (minimalSectionTransport α T p.1 p.2 : MinimalTensor A D →ₗ[ℂ] MinimalTensor A D).mkContinuous 1
    (fun b => by rw [one_mul]; exact (minimalSectionTransport_norm α T p.1 p.2 b).le)

theorem continuous_minimalSectionTransport_orbit (b : MinimalTensor A D) :
    Continuous fun p : G × X => minimalSectionTransport α T p.1 p.2 b := by
  have hi : ∀ p : G × X, Isometry (minimalSectionTransportCLM α T p) := fun p =>
    AddMonoidHomClass.isometry_of_norm (minimalSectionTransport α T p.1 p.2)
      (minimalSectionTransport_norm α T p.1 p.2)
  have hc : ∀ z ∈ Set.range (fun p : A × D => minimalElementary p.1 p.2),
      Continuous fun p : G × X => minimalSectionTransportCLM α T p z := by
    rintro _ ⟨⟨a,d⟩,rfl⟩
    have ha : Continuous fun p : G × X => α p.1 a :=
      (IsometricAction.StronglyContinuous.continuous_orbit a).comp continuous_fst
    have hd : Continuous fun p : G × X => T.transport p.1 p.2 d :=
      T.continuous_transport.comp (continuous_id.prodMk continuous_const)
    have he := ((spatialBilinear A D).continuous₂.comp (ha.prodMk hd)).subtype_mk
      (fun p => spatialElementary_mem (α p.1 a) (T.transport p.1 p.2 d))
    refine he.congr fun p => ?_
    exact (minimalMapBoth_elementary (actionHom α p.1) (T.transport p.1 p.2) a d).symm
  have h := @continuous_of_dense_linear_span (G × X) (MinimalTensor A D) _ _ _
    (minimalSectionTransportCLM α T) hi _ dense_minimalElementary hc b
  exact h

theorem continuous_minimalSectionTransport :
    Continuous fun q : (G × X) × MinimalTensor A D => minimalSectionTransport α T q.1.1 q.1.2 q.2 :=
  continuous_uncurry_isometric (fun p : G × X => minimalSectionTransport α T p.1 p.2)
    (fun p => AddMonoidHomClass.isometry_of_norm (minimalSectionTransport α T p.1 p.2)
      (minimalSectionTransport_norm α T p.1 p.2))
    (continuous_minimalSectionTransport_orbit α T)

variable [SeparableSpace A] [SeparableSpace D]

def tensorSectionTransport : SectionTransport G X (Tensor A D) where
  transport g x := tensorMap (actionHom α g) (T.transport g x)
  transport_one x b := by
    change shrinkEquiv.symm (minimalSectionTransport α T 1 x (shrinkEquiv b)) = b
    rw [minimalSectionTransport_one,Equiv.symm_apply_apply]
  transport_mul g h x b := by
    change shrinkEquiv.symm (minimalSectionTransport α T (g*h) x (shrinkEquiv b)) =
      shrinkEquiv.symm (minimalSectionTransport α T g x (shrinkEquiv (shrinkEquiv.symm
        (minimalSectionTransport α T h (g⁻¹ • x) (shrinkEquiv b)))))
    rw [Equiv.apply_symm_apply,minimalSectionTransport_mul]
  transport_norm g x b := by
    change ‖shrinkEquiv (shrinkEquiv.symm (minimalSectionTransport α T g x (shrinkEquiv b)))‖ =
      ‖shrinkEquiv b‖
    rw [Equiv.apply_symm_apply,minimalSectionTransport_norm]
  continuous_transport := by
    have h := (shrinkIsometry (X := MinimalTensor A D)).symm.continuous.comp
      ((continuous_minimalSectionTransport α T).comp
        (continuous_fst.prodMk ((shrinkIsometry (X := MinimalTensor A D)).continuous.comp continuous_snd)))
    exact h

end Bost.KK.External
