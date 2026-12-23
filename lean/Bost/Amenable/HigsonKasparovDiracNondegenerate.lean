module

public import Bost.Amenable.HigsonKasparovDiracCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic Bost.Asymptotic Bost.KK Bost.KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P) (hF : ∀ a, Continuous fun g => F.map g a)
  [E.StronglyContinuous] [SeparableSpace E.hilbert.V] (τ : ExtensionLift P E)
  (hL : ∀ (g : G) (a : P.obj.alg.carrier), F.map g a - τ.lift a ∈ compactPart E)

local notation "A" => P.obj.alg.carrier

local instance nondegenerateOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance nondegenerateStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [E.StronglyContinuous]
  [SeparableSpace E.hilbert.V] in
include d in
theorem dense_repE :
    Dense (Submodule.span ℂ (range fun p : A × (essentialModule F hD).V =>
      (repE F hD p.1).val p.2) : Set (essentialModule F hD).V) := by
  let S := Submodule.span ℂ (range fun p : A × (essentialModule F hD).V =>
    (repE F hD p.1).val p.2)
  let J : (essentialModule F hD).V →ₗ[ℂ] (stinespring F hD).V :=
    { toFun := inclusionE F hD
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T := (S.map J).topologicalClosure
  have hT : IsClosed (T : Set (stinespring F hD).V) := Submodule.isClosed_topologicalClosure _
  have h₁ (y : (stinespring F hD).V) (hy : y ∈ essential F hD) : y ∈ T := by
    refine essential_induction F hD (C := fun z => z ∈ T) hT (zero_mem _)
      (fun _ _ => add_mem) (fun r _ => T.smul_mem r) (fun a m => ?_) hy
    have hrep : Continuous (rep F hD) :=
      AddMonoidHomClass.continuous_of_bound (rep F hD) 1 fun b => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le (rep F hD) b
    have h₂ : Tendsto (fun N => (rep F hD (d.unit N * a)).val m) atTop
        (𝓝 ((rep F hD a).val m)) :=
      (((ContinuousLinearMap.apply ℂ (stinespring F hD).V m).continuous.comp
        continuous_subtype_val).comp hrep).tendsto a |>.comp (d.tendsto_left a)
    refine hT.mem_of_tendsto h₂ (.of_forall fun N => ?_)
    refine Submodule.le_topologicalClosure _ ⟨(repE F hD (d.unit N)).val
      (mkE F hD ((rep F hD a).val m) (rep_mem F hD a m)),
      Submodule.subset_span ⟨(d.unit N,_),rfl⟩,?_⟩
    change (rep F hD (d.unit N)).val ((rep F hD a).val m)=(rep F hD (d.unit N * a)).val m
    rw [map_mul]
    rfl
  have hJ : Isometry J := AddMonoidHomClass.isometry_of_norm J fun x => norm_inclusionE F hD x
  intro x
  change x ∈ closure (S : Set (essentialModule F hD).V)
  rw [hJ.isEmbedding.closure_eq_preimage_closure_image]
  exact h₁ _ (inclusionE_mem F hD x)

omit [LocallyCompactSpace G] in
include d in
theorem dense_diracRepresentation :
    Dense (Submodule.span ℂ (range fun p : A × (diracTarget F hD d hF).module.hilbert.V =>
      (diracRepresentation F hD d hF p.1).val p.2) :
      Set (diracTarget F hD d hF).module.hilbert.V) := by
  let := small_essential F hD d hF
  let e : (diracTarget F hD d hF).module.hilbert.V ≃ₗᵢ[ℂ] (essentialModule F hD).V :=
    moduleIso (essentialEquivariant F hD d).hilbert
  have h₁ := (e.symm.surjective.denseRange).dense_image e.symm.continuous (dense_repE F hD d)
  refine h₁.mono ?_
  rintro _ ⟨x,hx,rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a,v⟩,rfl⟩ := hx
    refine Submodule.subset_span ⟨(a,e.symm v),?_⟩
    change e.symm ((repE F hD a).val (e (e.symm v)))=e.symm ((repE F hD a).val v)
    rw [LinearIsometryEquiv.apply_symm_apply]
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

end Bost.Amenable.HigsonKasparov.ProperExtension
