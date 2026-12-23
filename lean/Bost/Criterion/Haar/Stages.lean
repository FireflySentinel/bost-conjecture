module

public import Bost.Criterion.Haar.StageObject
public import Bost.LocallyCompact.KasparovSeparableCycle
public import Bost.KK.SuspensionAlgebra
public import Bost.Statement.Assembly
public import Bost.KK.Category

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages

variable (D : SeparableCoefficientStage A.action)

variable (m : ℕ)

def susp : NonUnitalStarSubalgebra 𝕜 (Susp m A.carrier) where
  carrier := {f | ∀ t, f t ∈ D.algebra}
  zero_mem' _ := D.algebra.zero_mem
  add_mem' hf hg t := D.algebra.add_mem (hf t) (hg t)
  mul_mem' hf hg t := D.algebra.mul_mem (hf t) (hg t)
  smul_mem' r _ hf t := D.algebra.smul_mem r (hf t)
  star_mem' hf t := D.algebra.star_mem' (hf t)

omit [TopologicalSpace G] [SecondCountableTopology G] [A.action.StronglyContinuous]
  [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)] in
theorem susp_closed : IsClosed (susp D m : Set (Susp m A.carrier)) := by
  have he : (susp D m : Set (Susp m A.carrier)) =
      ⋂ t, (fun f : Susp m A.carrier => f t) ⁻¹' (D.algebra : Set A.carrier) := by
    ext f
    simp only [mem_iInter, mem_preimage]
    rfl
  rw [he]
  exact isClosed_iInter fun t => D.closed.preimage
    ((BoundedContinuousFunction.evalCLM 𝕜 t).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous)

omit [TopologicalSpace G] [SecondCountableTopology G] [A.action.StronglyContinuous]
  [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)] in
theorem susp_invariant (g : G) : MapsTo ((A.susp m).action g)
    (susp D m : Set (Susp m A.carrier)) (susp D m : Set (Susp m A.carrier)) :=
  fun _ hf t => D.invariant g (hf t)

def asStage (f : susp D m) : Susp m (alg D).carrier :=
  ⟨⟨fun t => ⟨f.val t,f.property t⟩, f.val.continuous.subtype_mk _⟩,by
    apply tendsto_subtype_rng.mpr
    exact f.val.zero_at_infty'⟩

def suspEquiv : IsometricStarAlgebraEquiv 𝕜 (susp D m) (Susp m (alg D).carrier) where
  toLinearEquiv :=
    { toFun := asStage D m
      invFun := fun f => ⟨suspHom (incl D) (incl_norm D) m f, fun t => (f t).property⟩
      left_inv f := Subtype.ext (ZeroAtInftyContinuousMap.ext fun _ => rfl)
      right_inv f := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext rfl
      map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext rfl
      map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext rfl }
  norm_map' f := by
    change ‖asStage D m f‖ = ‖f.val‖
    exact le_antisymm
      ((BoundedContinuousFunction.norm_le (norm_nonneg f.val)).mpr fun t =>
        f.val.toBCF.norm_coe_le_norm t)
      ((BoundedContinuousFunction.norm_le (norm_nonneg (asStage D m f))).mpr fun t =>
        (asStage D m f).toBCF.norm_coe_le_norm t)
  map_mul _ _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext rfl
  map_star _ := ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext rfl

def restrictedAction : IsometricAction 𝕜 G (susp D m) :=
  restrictCoefficients (suspensionAction A.action m) (B := susp D m) (susp_invariant D m)

instance restrictedAction_cont : (restrictedAction D m).StronglyContinuous := by
  have h := Suspension.stronglyContinuous_suspensionAction A.action m
  exact ⟨fun f => (IsometricAction.StronglyContinuous.continuous_orbit
    (α := suspensionAction A.action m) f.val).subtype_mk _⟩

omit [TopologicalSpace G] [SecondCountableTopology G] [A.action.StronglyContinuous]
  [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)] in
theorem suspEquiv_act (g : G) (f : susp D m) :
    (suspEquiv D m).toLinearIsometryEquiv (restrictedAction D m g f) =
      ((alg D).susp m).action g ((suspEquiv D m).toLinearIsometryEquiv f) :=
  ZeroAtInftyContinuousMap.ext fun _ => Subtype.ext rfl

omit [TopologicalSpace G] [SecondCountableTopology G] [A.action.StronglyContinuous]
  [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)] in
theorem suspEquiv_incl (f : susp D m) :
    suspHom (incl D) (incl_norm D) m ((suspEquiv D m).toLinearIsometryEquiv f) = f.val :=
  ZeroAtInftyContinuousMap.ext fun _ => rfl

variable {m} {B : GAlgebra.{u} 𝕜 G} (c : ContinuousKasparovCycle.{v,0,u,u,w} B.action (suspensionAction A.action m))

def inner (x y : c.E.hilbert.V) : Susp m A.carrier :=
  c.E.hilbert.inner x y

omit [SecondCountableTopology G] [A.action.StronglyContinuous] [A.action.PreservesStar]
  [Fact (IsCStar 𝕜 A.carrier)] in
theorem inner_separable (W : Set c.E.hilbert.V) (hW : W.Countable) :
    IsSeparable (⋃ x : W, ⋃ y : W, range (fun t => inner c x.val y.val t)) := by
  let := hW.to_subtype
  exact IsSeparable.iUnion fun x => IsSeparable.iUnion fun y =>
    isSeparable_range (inner c x.val y.val).continuous

variable [SeparableSpace B.carrier]

omit [A.action.PreservesStar] in
theorem exists_stage {S : Set A.carrier} (hS : IsSeparable S) :
    ∃ (D : SeparableCoefficientStage A.action) (y : GAlgebra.Cycle.{u,v,w} B ((alg D).susp m)),
      S ⊆ (D.algebra : Set A.carrier) ∧
      Nonempty (KasparovCycle.PushWitness y.toKasparovCycle
        (suspHom (incl D) (incl_norm D) m) c.toKasparovCycle) := by
  have hA : IsCStar 𝕜 (Susp m A.carrier) := Suspension.isCStar_c0 (Fact.out : IsCStar 𝕜 A.carrier)
  have : Fact (IsCStar 𝕜 (Susp m A.carrier)) := ⟨hA⟩
  let Q (_ : Set c.E.hilbert.V) (E : NonUnitalStarSubalgebra 𝕜 (Susp m A.carrier)) :=
    ∃ D : SeparableCoefficientStage A.action, E = susp D m ∧ S ⊆ (D.algebra : Set A.carrier)
  obtain ⟨E,d,hE,_,W,hW,hQ,hV,v,hv,hd⟩ := c.exists_restrictionData_of_coefficient_choice
    (Q := Q) (fun _ W hw _ _ => by
      have hs := hS.union (inner_separable c W hw)
      let D := SeparableCoefficientStage.hull A.action _ hs
      have h := SeparableCoefficientStage.subset_hull A.action hs
      refine ⟨susp D m,susp_closed D m,susp_invariant D m,?_,D,rfl,subset_union_left.trans h⟩
      intro x hx y hy t
      exact h (Or.inr (mem_iUnion.mpr ⟨⟨x,hx⟩,mem_iUnion.mpr ⟨⟨y,hy⟩,mem_range_self t⟩⟩)))
  obtain ⟨D,rfl,hD⟩ := hQ
  have hc := restriction_countable (c := c) hA (susp D m) hE d hW hV
  have h := restrictPush (c := c) (δ := restrictedAction D m) (τ := suspensionAction (alg D).action m)
    d (fun _ _ => rfl) hc (suspEquiv D m) (suspEquiv_act D m) (suspHom (incl D) (incl_norm D) m)
    (suspEquiv_incl D m) v hv hd
  exact ⟨D,_,hD,⟨h⟩⟩

end Stages

end Bost.Criterion.Haar
