module

public import Bost.Spec.Evaluate

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

variable [Center X]
namespace Std

def stage (c : Std 𝕜 G X (Euclid N)) : Stage 𝕜 G X N := ⟨c.idx,c.pi⟩

theorem stage_loop {c : Std 𝕜 G X (Euclid N)} {r : ℝ} (h : c.Bound r) :
    c.stage = Stage.ofLoop (loop h) := by
  unfold stage
  rw [pi_eq_at h]
  rfl

theorem stage_add (c d : Std 𝕜 G X (Euclid N)) :
    (c.block d).stage.cls = c.stage.cls + d.stage.cls := by
  obtain ⟨r,h⟩ := c.hasBound
  obtain ⟨s,k⟩ := d.hasBound
  have a := h.mono (le_max_left r s)
  have b := k.mono (le_max_right r s)
  have ab : (c.block d).Bound (max r s) := by
    refine ⟨a.1,fun z hz => ?_⟩
    simp only [block,Fam.add,Fam.reindex,a.2 z hz,b.2 z hz]
  rw [stage_loop ab,stage_loop a,stage_loop b]
  refine Stage.cls_sum ⟨fun _ _ _ => rfl,?_⟩
  rintro x ((i|i)|(i|i)) <;> rfl

theorem stage_iso {c d : Std 𝕜 G X (Euclid N)} (e : c.Iso d) :
    c.stage.cls = d.stage.cls := by
  obtain ⟨r,h⟩ := c.hasBound
  obtain ⟨s,k⟩ := d.hasBound
  obtain ⟨u,hp,hq,hl⟩ := e
  rw [stage_loop (h.mono (le_max_left r s)),stage_loop (k.mono (le_max_right r s))]
  refine Stage.cls_iso ⟨u,fun x => hp ((2 * max r s) • expand 1 x),?_,?_⟩
  · intro i j
    simpa only [c.fixed,d.fixed] using hq 0 i j
  · intro x i
    exact congrArg (Center.hom (rate (expand 1 x))) (hl ((2 * max r s) • expand 1 x) i)

theorem stage_htpy (H : Std 𝕜 G X (Euclid N × I)) : (H.at' 0).stage = (H.at' 1).stage := by
  unfold stage
  rw [pi_htpy H]
  rfl

theorem stage_degen {c : Std 𝕜 G X (Euclid N)} (e : c.f.p = c.f.q) : c.stage.cls = 0 := by
  obtain ⟨r,h⟩ := c.hasBound
  rw [stage_loop h]
  refine Stage.zero_rel (Stage.Relation.degen (loop h) (fun x => ?_))
  exact (congrFun e ((2*r) • expand 1 x)).trans (c.fixed _)

end Std
end Bost.Spec
