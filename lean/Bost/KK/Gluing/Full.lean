module

public import Bost.KK.Gluing.Operators

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {A B C D L : Obj.{u} 𝕜 G}

variable {M : HilbertModule.{_,_,u} 𝕜 B.alg.carrier} {N : HilbertModule.{_,_,u} 𝕜 C.alg.carrier}
  {R : HilbertModule.{_,_,u} 𝕜 L.alg.carrier} {P : Diagram D B C L}

private theorem dense_of_quotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (j : E →L[𝕜] F) (hj : Function.Surjective j) (V : Submodule 𝕜 E)
    (hk : ∀ y, j y = 0 → y ∈ V.topologicalClosure)
    (hd : Dense (V.map j.toLinearMap : Set F)) : Dense (V : Set E) := by
  intro y
  rw [← closure_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨z,hz,rfl⟩, v, hv, hvz⟩ :=
    hd.inter_open_nonempty (j '' Metric.ball y ε)
      (j.isOpenMap hj _ Metric.isOpen_ball) ⟨j y,y,Metric.mem_ball_self hε,rfl⟩
  change j v = j z at hvz
  have h₁ := hk (z - v) (by rw [map_sub, hvz, sub_self])
  have h₂ := V.topologicalClosure.add_mem h₁ (V.le_topologicalClosure hv)
  rw [sub_add_cancel] at h₂
  exact ⟨z,h₂,by rw [dist_comm]; exact hz⟩

namespace Matching

variable (H : Matching P M N R)

theorem full_of_surjective (hj : Function.Surjective H.j)
    (hg : Function.Surjective P.g.toHom)
    (hi : Dense (Submodule.span 𝕜 (Set.range fun a : M.V × L.alg.carrier =>
      R.right a.2 (H.i a.1)) : Set R.V)) : H.Full := by
  constructor
  · intro x
    obtain ⟨y,hy⟩ := hj (H.i x)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb⟩ := exists_right_near B M x ε hε
    let z : H.vectors := ⟨(x,y),hy.symm⟩
    exact ⟨M.right b x, Submodule.subset_span ⟨(z,b),rfl⟩, by rwa [dist_eq_norm]⟩
  apply dense_of_quotient H.j hj
  · intro y hy
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨c,hc⟩ := exists_right_near C N y ε hε
    let z : H.vectors := ⟨(0,y),(map_zero H.i).trans hy.symm⟩
    exact ⟨N.right c y, Submodule.subset_span ⟨(z,c),rfl⟩, by rwa [dist_eq_norm]⟩
  apply hi.mono
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,d⟩,rfl⟩
  obtain ⟨y,hy⟩ := hj (H.i x)
  obtain ⟨c,hc⟩ := hg d
  let z : H.vectors := ⟨(x,y),hy.symm⟩
  exact ⟨N.right c y, Submodule.subset_span ⟨(z,c),rfl⟩, by
    change H.j (N.right c y) = R.right d (H.i x)
    rw [H.right_j,hc,hy]⟩

end Matching
end Bost.KK.Gluing
