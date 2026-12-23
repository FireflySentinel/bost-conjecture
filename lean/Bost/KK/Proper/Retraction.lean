module

public import Bost.KK.Proper.Homotopy
public import Bost.KK.Proper.SequentialCone

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open unitInterval MeyerNest.Loop MeyerNest.KKCone Factorization

variable {𝕜 : Type} [RCLike 𝕜] {R A B : SubMulAction G Y}

namespace Division

variable (d : Division R A B) (x : (ideal 𝕜 R).susp.alg.carrier)

omit [SecondCountableTopology G] in
theorem from_to :
    (d.deform 1).toHom x = d.fromCone.toHom (d.toCone.toHom x) := by
  apply atTime_injective (ideal 𝕜 R)
  intro t
  rw [fromCone, join_eval]
  apply forget_ext
  intro y
  refine (d.deform_one_at x t y).trans ?_
  rcases le_total (2*t.val) 1 with h|h
  · rw [join_early _ _ _ _ _ h,eval_toCone]
    change _ = values x (cut ((cut (2*t.val)).val - 1 + (d.time y).val)) y
    rw [cut_value (by linarith [t.prop.1]) h]
  · rw [join_late _ _ _ d.same _ _ h,eval_toCone]
    change _ = values x (cut (1 - (cut (2-2*t.val)).val + (d.time y).val)) y
    rw [cut_value (r := 2-2*t.val) (by linarith [t.prop.2]) (by linarith),
      show 1 - (2 - 2*t.val) = 2*t.val - 1 by ring]

variable [T2Space G]

theorem identity (d : Division R A B) :
    ofHom (d.toCone (𝕜 := 𝕜)) ≫ ofHom d.fromCone = 𝟙 (ideal 𝕜 R).susp := by
  rw [← ofHom_comp, ← ofHom_id]
  exact (MeyerNest.Loop.homotopic (p := EquivHom.id (ideal 𝕜 R).susp)
    (q := d.toCone.comp d.fromCone) d.deform d.deform_continuous d.deform_zero d.from_to).symm

open Orbit

theorem local_of_pair (d : Division R A B) (ha : Sequential (ideal 𝕜 A)) (hb : Sequential (ideal 𝕜 B))
    (hi : Sequential (ideal 𝕜 (A ⊓ B))) : Sequential (ideal 𝕜 R) :=
  Sequential.of_susp (Sequential.retract (Sequential.cone hi (Sequential.prod ha hb) (common 𝕜 A B))
    _ _ (d.identity (𝕜 := 𝕜)))

end Division

end Bost.KK.Proper
