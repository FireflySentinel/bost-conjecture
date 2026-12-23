module

public import Bost.KK.Coproduct.Restriction

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (z : (obj X).Cycle Y)


local notation "R" => GAlgebra.carrier (Obj.alg (obj X))

abbrev pieces (i : ι) : (X i).Cycle Y :=
  z.homPullback (ιHom X i).toHom (ιHom X i).norm_le (ιHom X i).equivariant

local notation "M" => carriers (pieces z)
local notation "H" => moduleSum M
local notation "P" => pre M (Fact.out : IsCStar 𝕜 Y.alg.carrier)
local notation "N" => EquivariantHilbertModule.hilbert
    (KasparovCycle.E (ContinuousKasparovCycle.toKasparovCycle z))

def component (X : ι → Obj.{u} 𝕜 G) (i : ι) : EquivHom (obj X) (obj X) :=
  (πHom X i).comp (ιHom X i)

theorem component_apply (i : ι) (a : R) :
    (component X i).toHom a = (ιHom X i).toHom ((πHom X i).toHom a) := rfl

theorem components_sum (a : R) (s : Finset ι) (hs : ∀ i, i ∉ s → (πHom X i).toHom a = 0) :
    a = ∑ i ∈ s, (component X i).toHom a :=
  c0CoefficientStage_eq_sum (A := fun j => (X j).alg.carrier) (𝕜 := 𝕜) (s := s) a hs

theorem components_mul (a : R) (i : ι) (b : R) :
    a * (component X i).toHom b = (component X i).toHom (a*b) := by
  apply Subtype.ext
  apply lp.ext
  funext j
  change (πHom X j).toHom (a * (ιHom X i).toHom ((πHom X i).toHom b)) =
    (πHom X j).toHom ((ιHom X i).toHom ((πHom X i).toHom (a*b)))
  rw [map_mul]
  by_cases h : j = i
  · subst j
    rw [eval_insert, eval_insert, map_mul]
  · rw [eval_insert_ne i h, eval_insert_ne i h, mul_zero]

theorem components_orthogonal (a b : R) {i j : ι} (h : i ≠ j) :
    (component X i).toHom a * (component X j).toHom b = 0 := by
  rw [components_mul, component_apply j, component_apply i, map_mul,
    eval_insert_ne i (Ne.symm h), zero_mul, map_zero]

def finiteCreation (a : R) : FiniteVectors M →ₗ[𝕜] (N).V :=
  DFinsupp.lsum 𝕜 fun i => (z.representation ((component X i).toHom a)).toLinearMap

omit [Fact (IsCStar 𝕜 Y.alg.carrier)] in
theorem finiteCreation_single (a : R) (i : ι) (x : (N).V) :
    finiteCreation z a (DFinsupp.single i x) = z.representation ((component X i).toHom a) x := by
  unfold finiteCreation
  erw [DFinsupp.lsum_single]
  rfl

theorem finiteCreation_inner_single (a b : R) (i j : ι) (x y : (N).V) :
    (N).inner (finiteCreation z a (DFinsupp.single i x)) (finiteCreation z b (DFinsupp.single j y)) =
      (H).inner (inj M i x) (representation (pieces z) (star a*b) (inj M j y)) := by
  rw [finiteCreation_single, finiteCreation_single, z.representation_star,
    ← map_star]
  erw [representation_inj]
  change (N).inner x ((z.representation ((component X i).toHom (star a)) *
    z.representation ((component X j).toHom b)) y) = _
  rw [← map_mul]
  by_cases h : i = j
  · subst j
    erw [inj_inner, ← map_mul]
    rfl
  · erw [components_orthogonal _ _ h, map_zero, zero_apply,
      HilbertModule.inner_zero_right, inj_inner_ne M h]

end Bost.KK.Coproduct
