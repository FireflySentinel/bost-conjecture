module

public import Bost.KK.Orbit.Counit
public import Bost.KK.Pullback

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty ENNReal

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Filter

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
  (T : Type) [TopologicalSpace T] [DiscreteTopology T] [Countable T]
  [MulAction G T] [ContinuousSMul G T] (X : Obj.{u} 𝕜 G)

variable [Fact (IsCStar 𝕜 X.alg.carrier)]

local notation "A" => GAlgebra.carrier (Obj.alg X)
local notation "C" => C₀(T, A)
local notation "D" => selfEquivariantModule X.alg.action
local notation "M" => fun _ : T => EquivariantHilbertModule.hilbert D
local notation "H" => Coproduct.moduleSum M
local notation "W" => onSum T D

open CategoryTheory

variable (K : Subgroup G) [LocallyCompactSpace K] (i : T)
  (hi : ∀ k : K, (k : G) • i = i)

open Coproduct

def single (a : A) : C where
  toFun t := if t = i then a else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Set.finite_singleton i).compl_mem_cofinite] with t ht
    exact (ite_eq_right (show t ≠ i from ht)).symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [Countable T] [MulAction G T] [ContinuousSMul G T] [Fact (IsCStar 𝕜 X.alg.carrier)] in
theorem single_apply (a : A) (t : T) :
    single T X i a t = if t = i then a else 0 := rfl

def singleHom : A →⋆ₙₐ[𝕜] C where
    toFun := single T X i
    map_zero' := ZeroAtInftyContinuousMap.ext fun t => by rw [single_apply]; split <;> rfl
    map_add' := fun a b => ZeroAtInftyContinuousMap.ext fun t => by
      change single T X i (a+b) t = single T X i a t + single T X i b t
      simp only [single_apply]
      split <;> simp
    map_mul' := fun a b => ZeroAtInftyContinuousMap.ext fun t => by
      change single T X i (a*b) t = single T X i a t * single T X i b t
      simp only [single_apply]
      split <;> simp
    map_smul' := fun r a => ZeroAtInftyContinuousMap.ext fun t => by
      change single T X i (r • a) t = r • single T X i a t
      simp only [single_apply]
      split <;> simp
    map_star' := fun a => ZeroAtInftyContinuousMap.ext fun t => by
      change single T X i (star a) t = star (single T X i a t)
      simp only [single_apply]
      split <;> simp

def embed (hi : ∀ k : K, (k : G) • i = i) : EquivHom (X.res K) ((obj T X).res K) where
  toHom := singleHom T X i
  equivariant := by
    intro k a
    apply ZeroAtInftyContinuousMap.ext
    intro t
    change single T X i (X.alg.action k.val a) t =
      X.alg.action k.val (single T X i a (k.val⁻¹ • t))
    erw [single_apply, single_apply, inv_smul_eq_iff, hi k]
    by_cases h : t = i
    · erw [ite_eq_left h, ite_eq_left h]
    · erw [ite_eq_right h, ite_eq_right h, map_zero]

theorem rep_single (a : A) (x : (H).V) :
    rep T X (single T X i a) x = inj M i (a * proj M i x) := by
  suffices he : rep T X (single T X i a) =
      (inj M i).comp ((selfLeft a).comp (proj M i)) from DFunLike.congr_fun he x
  apply Coproduct.ext M
  intro j y
  erw [Orbit.rep_inj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, single_apply]
  by_cases h : j = i
  · subst j
    rw [proj_inj, ite_eq_left rfl]
    rfl
  · erw [ite_eq_right h, zero_mul, map_zero, proj_inj_ne M (Ne.symm h), map_zero, map_zero]

end Bost.KK.Orbit
