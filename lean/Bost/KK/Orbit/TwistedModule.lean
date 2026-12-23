module

public import Bost.KK.Descent.Push

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open ContinuousLinearMap

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Uniqueness

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (Y : Obj.{u} 𝕜 G) (M : HilbertModule.{0,u,w} 𝕜 Y.alg.carrier)

local notation "β" => Y.alg.action

abbrev twistedModule (g : G) : HilbertModule.{0,u,w} 𝕜 Y.alg.carrier where
  V := M.V
  right := M.right.comp (LinearMap.mkContinuous
    ({ toFun := β g⁻¹, map_add' := map_add _, map_smul' := Y.alg.action.map_smul _ } : Y.alg.carrier →ₗ[𝕜] Y.alg.carrier)
    1 (fun b => by
      change ‖Y.alg.action g⁻¹ b‖ ≤ 1 * ‖b‖
      rw [Y.alg.action.norm_apply,one_mul]))
  right_mul b c x := by
    change M.right (β g⁻¹ (b*c)) x = M.right (β g⁻¹ c) (M.right (β g⁻¹ b) x)
    rw [map_mul, M.right_mul]
  right_bound b x := by
    change ‖M.right (β g⁻¹ b) x‖ ≤ ‖b‖*‖x‖
    exact (M.right_bound _ _).trans_eq (by rw [Y.alg.action.norm_apply])
  inner x y := β g (M.inner x y)
  inner_add x y z := by rw [M.inner_add, map_add]
  inner_smul r x y := by rw [M.inner_smul, Y.alg.action.map_smul]
  inner_right x y b := by
    change β g (M.inner x (M.right (β g⁻¹ b) y)) = β g (M.inner x y) * b
    rw [M.inner_right,map_mul,← Y.alg.action.mul_apply,mul_inv_cancel,Y.alg.action.one_apply]
  inner_star x y := by rw [← Y.admissible.1.map_star, M.inner_star]
  inner_positive x := by
    obtain ⟨b,hb⟩ := M.inner_positive x
    refine ⟨β g b,?_⟩
    rw [hb,map_mul,Y.admissible.1.map_star]
  inner_norm x := by rw [Y.alg.action.norm_apply,M.inner_norm]
  inner_bound x y := by rw [Y.alg.action.norm_apply]; exact M.inner_bound x y

@[simp] theorem twistedModule_inner (g : G) (x y : M.V) :
    (twistedModule Y M g).inner x y = β g (M.inner x y) := rfl

@[simp] theorem twistedModule_right (g : G) (b : Y.alg.carrier) (x : M.V) :
    (twistedModule Y M g).right b x = M.right (β g⁻¹ b) x := rfl

variable {Y M}

theorem twisted_right_dense (g : G) : Dense (Submodule.span 𝕜
    (Set.range fun p : M.V × Y.alg.carrier => (twistedModule Y M g).right p.2 p.1) : Set (twistedModule Y M g).V) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨b,hb⟩ := exists_right_near Y (twistedModule Y M g) x ε hε
  exact ⟨(twistedModule Y M g).right b x, Submodule.subset_span ⟨(x,b),rfl⟩,
    by simpa only [dist_eq_norm] using hb⟩

section Dense

variable {V W R J K : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup R] [NormedSpace 𝕜 R]
  (T : V →L[𝕜] W →L[𝕜] R) (f : J → V) (g : K → W)

theorem dense_bilinear_generators
    (hf : Dense (Submodule.span 𝕜 (Set.range f) : Set V))
    (hg : Dense (Submodule.span 𝕜 (Set.range g) : Set W))
    (hT : Dense (Submodule.span 𝕜 (Set.range fun p : V × W => T p.1 p.2) : Set R)) :
    Dense (Submodule.span 𝕜 (Set.range fun p : J × K => T (f p.1) (g p.2)) : Set R) := by
  let S := (Submodule.span 𝕜 (Set.range fun p : J × K => T (f p.1) (g p.2))).topologicalClosure
  have h₀ (j : J) (y : W) : T (f j) y ∈ S := by
    let L := T (f j)
    have hsub : Submodule.span 𝕜 (Set.range g) ≤ S.comap L.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(j,k),rfl⟩))
    exact closure_minimal hsub ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) (hg y)
  have h₁ (x : V) (y : W) : T x y ∈ S := by
    let L := T.flip y
    have hsub : Submodule.span 𝕜 (Set.range f) ≤ S.comap L.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h₀ j y)
    exact closure_minimal hsub ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) (hf x)
  have hsub : Submodule.span 𝕜 (Set.range fun p : V × W => T p.1 p.2) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨x,y⟩,rfl⟩; exact h₁ x y)
  exact fun z => closure_minimal hsub (Submodule.isClosed_topologicalClosure _) (hT z)


end Dense

end Bost.KK.Orbit
