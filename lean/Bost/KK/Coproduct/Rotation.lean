module

public import Bost.KK.Coproduct.Restriction

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)

local notation "AA" => GAlgebra.carrier (Obj.alg (obj X))
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

variable (kc : ∀ i, ‖(c i).operator‖ ≤ 1) (i : ι)

open ContinuousLinearMap

def componentCreation : (X i).alg.carrier →L[𝕜] ((H).V →L[𝕜] ((M) i).V) :=
  ((compL 𝕜 (H).V ((M) i).V ((M) i).V).flip (proj M i)).comp
    (KasparovCycle.representationCLM _ (c i).toKasparovCycle)

omit [Countable ι] in
theorem componentCreation_apply (a : (X i).alg.carrier) (x : (H).V) :
    componentCreation c i a x = (c i).representation a (proj M i x) := rfl

def componentRotation (he : Essential (c i)) :
    Unit.RotationData (restrict c kc i) (c i) where
  creation := componentCreation c i
  inner a b x y := by
    change (H).V at x y
    change ((M) i).inner (componentCreation c i a x) (componentCreation c i b y) =
      (H).inner x (representation c ((ιHom X i).toHom (star a*b)) y)
    rw [componentCreation_apply, componentCreation_apply, (c i).representation_star, rep_insert,
      ← project_inj_inner, map_mul]
    rfl
  dense := by
    apply he.mono
    apply Submodule.span_mono
    rintro _ ⟨⟨a,x⟩,rfl⟩
    refine ⟨(a,inj M i x),?_⟩
    change componentCreation c i a (inj M i x) = (c i).representation a x
    rw [componentCreation_apply, proj_inj]
  rep a b x := by
    change (H).V at x
    change (c i).representation a (componentCreation c i b x) = componentCreation c i (a*b) x
    rw [componentCreation_apply, componentCreation_apply, map_mul]
    rfl
  grading a x := by
    change (H).V at x
    change (c i).grading.val (componentCreation c i a x) =
      componentCreation c i a ((grade c).val x)
    rw [componentCreation_apply, componentCreation_apply, proj_grade]
    exact DFunLike.congr_fun ((c i).representation_even a) _
  action g a x := by
    change (H).V at x
    change (c i).E.act g (componentCreation c i a x) =
      componentCreation c i ((X i).alg.action g a) ((W).act g x)
    rw [componentCreation_apply, componentCreation_apply, proj_act,
      ← (c i).representation_equivariant, EquivariantHilbertModule.translateMap_apply,
      ← EquivariantHilbertModule.act_mul, inv_mul_cancel, EquivariantHilbertModule.act_one]
  connection a := by
    let R := (c i).operator.val * (c i).representation a -
      (c i).representation a * (c i).operator.val
    have h : (-R).comp (proj M i) ∈ (H).mixedCompactOperators ((M) i) :=
      (H).compact_comp_mem_mixedCompact ((M) i) (proj M i) (inj M i) (project_inj_inner c i)
        (((M) i).compactOperators.neg_mem ((c i).compact_commutator a))
    have heq : (componentCreation c i a).comp (op c zero_le_one kc).val -
        (c i).operator.val.comp (componentCreation c i a) = (-R).comp (proj M i) := by
      apply ContinuousLinearMap.ext
      intro x
      rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, componentCreation_apply,
        componentCreation_apply, proj_operator]
      dsimp [R]
      rw [neg_sub, sub_apply]
      rfl
    rw [← heq] at h
    exact h

theorem dense_products (R : Obj.{u} 𝕜 G) (b : R.alg.carrier) :
    b ∈ closure (Submodule.span 𝕜
      (Set.range fun p : R.alg.carrier × R.alg.carrier => p.1 * p.2) : Set R.alg.carrier) := by
  have he := RealCStar.mem_closure_span_mul_star_rclike R.admissible.2.1 b
  refine closure_mono (Submodule.span_mono ?_) he
  rintro _ ⟨⟨a,d⟩,rfl⟩
  exact ⟨(a,star d),rfl⟩

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem component_class (he : Essential (c i)) (hs : ∀ j, star (c j).operator = (c j).operator) :
    ofHom (ιHom X i) ≫ cls (cycle c zero_le_one kc) = cls (c i) := by
  rw [Criterion.Haar.pullback_class]
  exact (componentRotation c kc i he).sameClass (dense_products (X i))
    (cycle_selfAdjoint c zero_le_one kc hs) (hs i)

end Bost.KK.Coproduct
