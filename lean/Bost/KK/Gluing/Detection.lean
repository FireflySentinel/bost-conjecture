module

public import Bost.KK.Gluing.Weak

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace Bost.KK.Gluing

open Analytic Statement

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {C : Type v} [NonUnitalNormedRing C] [StarRing C]
  [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  (M : HilbertModule.{_,_,w} 𝕜 B) (N : HilbertModule.{_,_,w} 𝕜 C)

theorem vanishes_of_dense {ι : Type*} {l : Filter ι} {x : ι → M.V} (hx : ∀ i, ‖x i‖ ≤ 1)
    {V : Set M.V} (hd : Dense (Submodule.span 𝕜 V : Set M.V))
    (h : ∀ y ∈ V, Tendsto (fun i => M.inner y (x i)) l (𝓝 0)) : Vanishes M l x := by
  have hs (y : M.V) (hy : y ∈ Submodule.span 𝕜 V) :
      Tendsto (fun i => M.inner y (x i)) l (𝓝 0) := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp only [M.inner_zero_left]; exact tendsto_const_nhds
    | add y z _ _ h₁ h₂ => simpa [M.inner_add_left] using h₁.add h₂
    | smul a z _ hz =>
      simp only [show ∀ i, M.inner (a • z) (x i) = star a • M.inner z (x i) from fun i => by
        rw [← M.inner_star, M.inner_smul, star_smul, M.inner_star]]
      simpa using hz.const_smul (star a)
  refine ⟨hx, fun y => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨z,hz,he⟩ := Metric.mem_closure_iff.mp (hd y) (ε/2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (hs z hz) (ε/2) (half_pos hε)] with i hi
  refine (dist_triangle _ (M.inner z (x i)) _).trans_lt ?_
  rw [dist_eq_norm] at he ⊢
  have heq : M.inner y (x i) - M.inner z (x i) = M.inner (y-z) (x i) := by
    rw [← M.inner_star (x i) (y-z), M.inner_sub_right, star_sub, M.inner_star, M.inner_star]
  rw [heq]
  exact (add_lt_add (((M.inner_bound _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hx i))).trans_lt he) hi).trans_eq (add_halves ε)

structure Component where
  φ : B →⋆ₙₐ[𝕜] C
  cont : Continuous φ
  p : M.V →L[𝕜] N.V
  bound : ∀ x, ‖p x‖ ≤ ‖x‖
  inner : ∀ x y, N.inner (p x) (p y) = φ (M.inner x y)
  full : Dense (Submodule.span 𝕜 (Set.range fun a : M.V × C => N.right a.2 (p a.1)) : Set N.V)

variable {M N}

omit [StarModule 𝕜 B] in
theorem Component.vanishes (P : Component M N) {ι : Type*} {l : Filter ι} {x : ι → M.V}
    (hx : Vanishes M l x) : Vanishes N l (fun i => P.p (x i)) := by
  apply vanishes_of_dense N (fun i => (P.bound _).trans (hx.1 i)) P.full
  rintro _ ⟨⟨y,c⟩, rfl⟩
  have h := (P.cont.tendsto _).comp (hx.2 y)
  rw [map_zero] at h
  simpa only [N.inner_right_left, P.inner, Function.comp_def, mul_zero] using h.const_mul (star c)

omit [StarModule 𝕜 B] in
theorem Component.tendsto (P : Component M N) {ι : Type*} {l : Filter ι} {x : ι → M.V}
    (hx : Vanishes M l x) (T : M.V →L[𝕜] M.V) (U : N.V →L[𝕜] N.V)
    (hk : U ∈ N.compactOperators) (h : ∀ y, P.p (T y) = U (P.p y)) :
    Tendsto (fun i => P.p (T (x i))) l (𝓝 0) := by
  simp only [h]
  exact tendsto_of_compact N (P.vanishes hx) hk

variable {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D]
  [NormedSpace 𝕜 D] [StarModule 𝕜 D] {R : HilbertModule.{_,_,w} 𝕜 D}
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

theorem compact_of_components (P : Component M N) (Q : Component M R)
    (he : ∀ x, ‖x‖ = max ‖P.p x‖ ‖Q.p x‖)
    (T : M.adjointable) {U : N.V →L[𝕜] N.V} {V : R.V →L[𝕜] R.V}
    (hU : U ∈ N.compactOperators) (hV : V ∈ R.compactOperators)
    (hp : ∀ x, P.p (T.val x) = U (P.p x)) (hq : ∀ x, Q.p (T.val x) = V (Q.p x)) :
    T.val ∈ M.compactOperators := by
  apply compact_of_vanishes M T
  intro ι l x hx
  have hu := tendsto_zero_iff_norm_tendsto_zero.mp (P.tendsto hx T.val U hU hp)
  have hv := tendsto_zero_iff_norm_tendsto_zero.mp (Q.tendsto hx T.val V hV hq)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [he, max_self] using hu.max hv

end Bost.KK.Gluing
