module

public import Bost.KK.Coproduct.Reconstruction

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

theorem finiteCreation_inner (a b : R) (x y : FiniteVectors M) :
    (N).inner (finiteCreation z a x) (finiteCreation z b y) =
      (H).inner ((P).embed x) (representation (pieces z) (star a*b) ((P).embed y)) := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i t x _ _ hx =>
    rw [map_add, map_add, HilbertModule.inner_add_left, HilbertModule.inner_add_left, hx]
    congr 1
    clear hx
    induction y using DFinsupp.induction with
    | h0 => simp
    | ha j s y _ _ hy =>
      rw [map_add, map_add, map_add, HilbertModule.inner_add, HilbertModule.inner_add, hy]
      exact congrArg (· + _) (finiteCreation_inner_single z a b i j t s)

theorem finiteCreation_norm (a : R) (x : FiniteVectors M) :
    ‖finiteCreation z a x‖ ≤ ‖a‖ * ‖(P).embed x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (N).inner_norm, finiteCreation_inner]
  refine ((H).inner_bound _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_of_opNorm_le _ (representation_bound (pieces z) (star a*a)) _)
    (norm_nonneg _)).trans ?_
  rw [CStarRing.norm_star_mul_self]
  exact le_of_eq (by ring)

def creationAt (a : R) : (H).V →L[𝕜] (N).V :=
  (finiteCreation z a).extendOfNorm (P).embed

theorem creationAt_embed (a : R) (x : FiniteVectors M) :
    creationAt z a ((P).embed x) = finiteCreation z a x :=
  LinearMap.extendOfNorm_eq (f := finiteCreation z a) (P).denseRange_embed
    ⟨‖a‖, finiteCreation_norm z a⟩ x

theorem creationAt_inj (a : R) (i : ι) (x : (N).V) :
    creationAt z a (inj M i x) = z.representation ((component X i).toHom a) x := by
  erw [inj_apply, creationAt_embed, finiteCreation_single]

def creation : R →L[𝕜] ((H).V →L[𝕜] (N).V) :=
  LinearMap.mkContinuous ({
    toFun := creationAt z
    map_add' := by
      intro a b
      apply ext M
      intro i x
      erw [add_apply, creationAt_inj, creationAt_inj, creationAt_inj,
        map_add, map_add, add_apply]
    map_smul' := by
      intro r a
      apply ext M
      intro i x
      change creationAt z (r • a) (inj M i x) = r • creationAt z a (inj M i x)
      erw [creationAt_inj, creationAt_inj, map_smul, map_smul, smul_apply]
  } : R →ₗ[𝕜] ((H).V →L[𝕜] (N).V)) 1 fun a => by
    rw [one_mul]
    exact LinearMap.opNorm_extendOfNorm_le (f := finiteCreation z a) (P).denseRange_embed
      (norm_nonneg _) (finiteCreation_norm z a)

theorem creation_inj (a : R) (i : ι) (x : (N).V) :
    creation z a (inj M i x) = z.representation ((component X i).toHom a) x :=
  creationAt_inj z a i x

end Bost.KK.Coproduct
