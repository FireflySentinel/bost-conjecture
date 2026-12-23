module

public import Bost.KK.Induction
public import Bost.KK.Pullback
public import Bost.MeyerNest.KKCone
public import Bost.Criterion.Haar.CompactInducedObjects

@[expose] public noncomputable section

open CategoryTheory Set Topology
open scoped BoundedContinuousFunction

namespace Bost.MeyerNest

open KK Analytic Lafforgue.Dirac

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable (A : Obj.{max u v} ℂ G)

local notation "K" => (⊤ : Subgroup G)

local instance : IsClosed (K : Set G) := isClosed_univ

local notation "D" => Obj.ind K (A.res K)

def inducedTopEval : EquivHom D A where
  toHom := {
    toFun := fun f => f.val 1
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    map_star' := fun _ => rfl }
  equivariant g f := by
    change f.val (g⁻¹ * 1) = A.alg.action g (f.val 1)
    rw [mul_one]
    let k : K := ⟨g⁻¹, Subgroup.mem_top _⟩
    have h := f.apply_mul 1 k
    change f.val (1 * g⁻¹) = A.alg.action (g⁻¹)⁻¹ (f.val 1) at h
    simpa only [one_mul, inv_inv] using h

theorem inducedTopEval_bijective : Function.Bijective (inducedTopEval A).toHom := by
  constructor
  · intro f h h0
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    let k : K := ⟨g, Subgroup.mem_top _⟩
    have hf := f.apply_mul 1 k
    have hh := h.apply_mul 1 k
    change f.val (1*g) = A.alg.action g⁻¹ (f.val 1) at hf
    change h.val (1*g) = A.alg.action g⁻¹ (h.val 1) at hh
    change f.val 1 = h.val 1 at h0
    rw [one_mul] at hf hh
    rw [hf,hh,h0]
  · intro b
    let f : G →ᵇ A.alg.carrier :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun g => A.alg.action g⁻¹ b)
        ((IsometricAction.StronglyContinuous.continuous_orbit (α := A.alg.action) b).comp continuous_inv)
        ‖b‖ (fun g => (A.alg.action.norm_apply _ _).le)
    let z : Lafforgue.Dirac.Induced K (A.res K).alg.action :=
      ⟨f, fun g k => by
        change A.alg.action (g*(k:G))⁻¹ b =
          A.alg.action (k:G)⁻¹ (A.alg.action g⁻¹ b)
        rw [mul_inv_rev, IsometricAction.mul_apply],
        fun ε hε => by
          let : Subsingleton (G ⧸ K) := QuotientGroup.subsingleton_quotient_top
          refine ⟨{QuotientGroup.mk (1:G)}, isCompact_singleton, fun g hg => ?_⟩
          exact (hg (Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))).elim⟩
    refine ⟨z,?_⟩
    change A.alg.action (1:G)⁻¹ b = b
    rw [inv_one, IsometricAction.one_apply]

def inducedTopIso : D ≅ A :=
  KKCone.isoOfBijective (inducedTopEval A) (inducedTopEval_bijective A)

theorem compactInduced_of_compact [CompactSpace G] :
    Criterion.Haar.compactInducedComplex.{u,v} (Stable.mk KK.suspension A 0) := by
  refine ⟨K, ?_, A.res K, ⟨(Stable.incl KK.suspension 0).mapIso (inducedTopIso A)⟩⟩
  change IsCompact (Set.univ : Set G)
  exact isCompact_univ

end Bost.MeyerNest
