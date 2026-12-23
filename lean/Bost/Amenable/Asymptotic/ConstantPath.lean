module

public import Bost.Amenable.Asymptotic.EtaModule
public import Bost.Amenable.Asymptotic.CompHom
public import Bost.KK.Group.Section

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

def compGAlgebra {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A]
    {α : IsometricAction ℂ G A} (B₁ B₂ : GAlgebra.{u} ℂ G)
    (φ : AsymptoticMorphism α B₁.action) (ρ : B₁.carrier →⋆ₙₐ[ℂ] B₂.carrier)
    (hρ : ∀ g b, ρ (B₁.action g b) = B₂.action g (ρ b)) : AsymptoticMorphism α B₂.action :=
  φ.compHom ρ hρ

namespace HilbertObj

variable {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance constantPathCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem continuous_sectionModule_orbit [IsTopologicalGroup G]
    (x : C(I, E.module.hilbert.V)) :
    Continuous fun g : G => (KK.Group.sectionEquivariantModule E.module (J := I)).act g x := by
  have hact : Continuous fun z : G × E.module.hilbert.V => E.module.act z.1 z.2 := by
    refine continuous_iff_continuousAt.mpr fun z₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun z : G × E.module.hilbert.V => ‖z.2 - z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto z₀)
    have h2 : Tendsto (fun z : G × E.module.hilbert.V =>
        ‖E.module.act z.1 z₀.2 - E.module.act z₀.1 z₀.2‖) (𝓝 z₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (((EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E.module)
          z₀.2).comp continuous_fst).tendsto z₀)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) h3
    refine (norm_sub_le_norm_sub_add_norm_sub _ (E.module.act z.1 z₀.2) _).trans
      (add_le_add ?_ le_rfl)
    rw [← map_sub, (E.module.act z.1).norm_map]
  let f : C(G × I, E.module.hilbert.V) := ⟨fun z => E.module.act z.1 (x z.2),
    hact.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))⟩
  exact f.curry.continuous

variable [IsTopologicalGroup G]

def constantPath : HilbertObj B.path where
  module := KK.Group.sectionEquivariantModule E.module (J := I)
  continuous := ⟨E.continuous_sectionModule_orbit⟩
  separable := inferInstanceAs (SeparableSpace C(I, E.module.hilbert.V))

def constantPathHom : E.compacts.path.alg.carrier →⋆ₙₐ[ℂ] E.constantPath.compacts.alg.carrier :=
  have hval : Continuous fun k : E.compacts.alg.carrier => (show compact E.module from k).val :=
    continuous_subtype_val
  let F (f : C(I, E.compacts.alg.carrier)) : C(I, E.module.hilbert.adjointable) :=
    ⟨fun r => (show compact E.module from f r).val, hval.comp f.continuous⟩
  have hF (f : C(I, E.compacts.alg.carrier)) :
      (KK.Group.sectionAdjointable E.module.hilbert (F f)).val ∈
        (KK.Group.sectionModule E.module.hilbert (J := I)).compactOperators := by
    refine KK.Group.sectionOperator_mem_compact E.module.hilbert _ fun r => ?_
    exact (show compact E.module from f r).property
  { toFun := fun f => (⟨KK.Group.sectionAdjointable E.module.hilbert (F f), hF f⟩ :
      compact E.constantPath.module)
    map_smul' := fun c f => Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun x =>
      ContinuousMap.ext fun r => rfl))
    map_zero' := Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun x =>
      ContinuousMap.ext fun r => rfl))
    map_add' := fun f g => Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun x =>
      ContinuousMap.ext fun r => rfl))
    map_mul' := fun f g => Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun x =>
      ContinuousMap.ext fun r => rfl))
    map_star' := fun f => by
      refine Subtype.ext ?_
      change (show E.constantPath.module.hilbert.adjointable from
          KK.Group.sectionAdjointable E.module.hilbert (F (star f))) =
        star (show E.constantPath.module.hilbert.adjointable from
          KK.Group.sectionAdjointable E.module.hilbert (F f))
      refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
      have h1 : E.constantPath.module.hilbert.IsAdjoint
          (KK.Group.sectionAdjointable E.module.hilbert (F f)).val
          (KK.Group.sectionAdjointable E.module.hilbert (F (star f))).val := by
        intro y z
        refine ContinuousMap.ext fun r => ?_
        exact E.module.hilbert.isAdjoint_star (F f r) ((show C(I, E.module.hilbert.V) from y) r)
          ((show C(I, E.module.hilbert.V) from z) r)
      have h2 := E.constantPath.module.hilbert.isAdjoint_star
        (show E.constantPath.module.hilbert.adjointable from
          KK.Group.sectionAdjointable E.module.hilbert (F f))
      exact DFunLike.congr_fun (h1.unique h2) x }

theorem constantPathHom_apply (f : E.compacts.path.alg.carrier) (x : C(I, E.module.hilbert.V))
    (r : I) :
    (show C(I, E.module.hilbert.V) from
      (show compact E.constantPath.module from E.constantPathHom f).val.val x) r =
      (show compact E.module from (show C(I, E.compacts.alg.carrier) from f) r).val.val (x r) :=
  rfl

theorem constantPathHom_equivariant (g : G) (f : E.compacts.path.alg.carrier) :
    E.constantPathHom (E.compacts.path.alg.action g f) =
      E.constantPath.compacts.alg.action g (E.constantPathHom f) :=
  Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl))

def constantPathFiber (r : I) : ModuleFiber E.constantPath r E where
  map := ContinuousMap.evalCLM ℂ (M := E.module.hilbert.V) r
  dense x := subset_closure ⟨ContinuousMap.const I x, rfl⟩
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl

theorem nonempty_moduleHomotopy_of_homotopy {A : Obj.{u} ℂ G}
    {φ ψ : AsymptoticMorphism A.alg.action E.compacts.alg.action} (H : Homotopy φ ψ) :
    Nonempty (ModuleHomotopy (A := A) ⟨E, φ⟩ ⟨E, ψ⟩) := by
  let P : AsymptoticMorphism A.alg.action E.compacts.path.alg.action := H.path
  refine ⟨{ path := ⟨E.constantPath,
              compGAlgebra E.compacts.path.alg E.constantPath.compacts.alg P E.constantPathHom
                E.constantPathHom_equivariant⟩
            start := E.constantPathFiber 0
            finish := E.constantPathFiber 1
            start_map := fun t a x => ?_
            finish_map := fun t a x => ?_ }⟩
  · change (show compact E.module from φ.map t a).val.val
        ((show C(I, E.module.hilbert.V) from x) 0) =
      (show compact E.module from (show C(I, E.compacts.alg.carrier) from H.path.map t a) 0).val.val
        ((show C(I, E.module.hilbert.V) from x) 0)
    rw [H.start]
  · change (show compact E.module from ψ.map t a).val.val
        ((show C(I, E.module.hilbert.V) from x) 1) =
      (show compact E.module from (show C(I, E.compacts.alg.carrier) from H.path.map t a) 1).val.val
        ((show C(I, E.module.hilbert.V) from x) 1)
    rw [H.finish]

theorem classes_eq_of_eqvGen {A : Obj.{u} ℂ G}
    {φ ψ : AsymptoticMorphism A.alg.action E.compacts.alg.action}
    (h : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ ψ) :
    Quotient.mk (moduleHomotopySetoid A B) ⟨E, φ⟩ =
      Quotient.mk (moduleHomotopySetoid A B) ⟨E, ψ⟩ := by
  induction h with
  | rel x y h =>
    obtain ⟨H⟩ := h
    exact Quotient.sound (Relation.EqvGen.rel _ _ (E.nonempty_moduleHomotopy_of_homotopy H))
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

end HilbertObj

end Bost.Asymptotic
