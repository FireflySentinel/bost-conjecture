module

public import Bost.KK.Coproduct.Creation

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (z : (obj X).Cycle Y)


local notation "R" => GAlgebra.carrier (Obj.alg (obj X))

local notation "M" => carriers (pieces z)
local notation "H" => moduleSum M
local notation "P" => pre M (Fact.out : IsCStar 𝕜 Y.alg.carrier)
local notation "N" => EquivariantHilbertModule.hilbert
    (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle z))

local notation "W" => equivariant (modules (pieces z))

theorem single_induction {Q : R → Prop} (hc : IsClosed {x | Q x}) (hz : Q 0)
    (hadd : ∀ x y, Q x → Q y → Q (x+y))
    (hi : ∀ i a, Q ((ιHom X i).toHom a)) (x : R) : Q x := by
  apply finite_induction (X := X) hc _ x
  intro a s hs
  rw [components_sum a s hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s hn ih =>
    rw [Finset.sum_insert hn]
    exact hadd _ _ (hi i ((πHom X i).toHom a)) ih

theorem creation_insert (i : ι) (a : (X i).alg.carrier) :
    creation z ((ιHom X i).toHom a) =
      (z.representation ((ιHom X i).toHom a)).comp (proj M i) := by
  apply ext M
  intro j y
  erw [creation_inj, component_apply, ContinuousLinearMap.comp_apply]
  by_cases h : j = i
  · subst j
    erw [eval_insert, proj_inj]
  · erw [eval_insert_ne i h, map_zero, map_zero, zero_apply, proj_inj_ne M (Ne.symm h),
      map_zero]

theorem creation_dense (he : Essential z) :
    Dense (Submodule.span 𝕜
      (Set.range fun p : R × (H).V => creation z p.1 p.2) : Set (N).V) := by
  let U := (Submodule.span 𝕜 (Set.range fun p : R × (H).V => creation z p.1 p.2))
  suffices hh : ∀ a x, z.representation a x ∈ U.topologicalClosure by
    have h : Submodule.span 𝕜
        (Set.range fun p : R × (N).V => z.representation p.1 p.2) ≤ U.topologicalClosure := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,x⟩,rfl⟩
      exact hh a x
    intro x
    exact closure_minimal h U.isClosed_topologicalClosure (he x)
  intro a x
  have hcont : Continuous (fun b => z.representation b x) :=
    (KasparovCycle.representationCLM _ z.toKasparovCycle).continuous.clm_apply continuous_const
  apply single_induction (X := X) (Q := fun b => z.representation b x ∈ U.topologicalClosure)
    (U.isClosed_topologicalClosure.preimage hcont) _ _ _ a
  · rw [map_zero, zero_apply]
    exact Submodule.zero_mem _
  · intro b c hb hc
    rw [map_add, add_apply]
    exact Submodule.add_mem _ hb hc
  · intro i b
    apply U.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(((ιHom X i).toHom b),inj M i x),?_⟩
    change creation z ((ιHom X i).toHom b) (inj M i x) = _
    erw [creation_inj, component_apply, eval_insert]

end Bost.KK.Coproduct
