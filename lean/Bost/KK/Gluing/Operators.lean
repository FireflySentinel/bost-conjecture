module

public import Bost.KK.Gluing.Generation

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

namespace Matching

variable (H : Matching P M N R)

def Good (T : M.V →L[𝕜] M.V) (U : N.V →L[𝕜] N.V) : Prop :=
  ∀ x : H.vectors, H.i (T x.val.1) = H.j (U x.val.2)

def op (T : M.V →L[𝕜] M.V) (U : N.V →L[𝕜] N.V) (h : H.Good T U) :
    H.vectors →L[𝕜] H.vectors where
  toFun x := ⟨(T x.val.1, U x.val.2), h x⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add T _ _) (map_add U _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul T _ _) (map_smul U _ _))
  cont := ((T.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (U.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem norm_bound {T U} {c : ℝ} (hc : 0 ≤ c) (hT : ‖T‖ ≤ c) (hU : ‖U‖ ≤ c) (h : H.Good T U) :
    ‖H.op T U h‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  change ‖(T x.val.1, U x.val.2)‖ ≤ c * ‖x.val‖
  rw [Prod.norm_def]
  exact max_le ((T.le_opNorm _).trans (mul_le_mul hT (norm_fst_le x.val) (norm_nonneg _) hc))
    ((U.le_opNorm _).trans (mul_le_mul hU (norm_snd_le x.val) (norm_nonneg _) hc))

theorem op_adjoint {T T' U U'} (h : H.Good T U) (h' : H.Good T' U')
    (ht : M.IsAdjoint T T') (hu : N.IsAdjoint U U') :
    H.moduleObj.IsAdjoint (H.op T U h) (H.op T' U' h') := by
  intro x y
  change H.inner (H.op T U h x) y = H.inner x (H.op T' U' h' y)
  apply P.ext
  · erw [H.inner_l, H.inner_l]
    exact ht _ _
  · erw [H.inner_r, H.inner_r]
    exact hu _ _

def adj (T : M.adjointable) (U : N.adjointable)
    (h : H.Good T.val U.val) (h' : H.Good (star T).val (star U).val) : H.moduleObj.adjointable :=
  ⟨H.op T.val U.val h, H.op (star T).val (star U).val h',
    H.op_adjoint h h' (M.isAdjoint_star T) (N.isAdjoint_star U)⟩

def left : H.vectors →L[𝕜] M.V :=
  (ContinuousLinearMap.fst 𝕜 M.V N.V).comp H.vectors.subtypeL

def rightProj : H.vectors →L[𝕜] N.V :=
  (ContinuousLinearMap.snd 𝕜 M.V N.V).comp H.vectors.subtypeL

theorem ext_vec {x y : H.vectors} (hl : H.left x = H.left y) (hr : H.rightProj x = H.rightProj y) :
    x = y := Subtype.ext (Prod.ext hl hr)

private theorem cont_max {I X Y Z : Type*} [TopologicalSpace I]
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {f : I → X} {g : I → Y} {h : I → Z}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ j i, dist (h j) (h i) ≤ max (dist (f j) (f i)) (dist (g j) (g i))) : Continuous h := by
  refine continuous_iff_continuousAt.mpr fun i => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto i) ε hε,
    Metric.tendsto_nhds.mp (hg.tendsto i) ε hε] with j h₁ h₂
  exact (hfg j i).trans_lt (max_lt h₁ h₂)

theorem op_continuous {I : Type*} [TopologicalSpace I] (T : I → M.V →L[𝕜] M.V)
    (U : I → N.V →L[𝕜] N.V) (k : ∀ i, H.Good (T i) (U i))
    (hT : Continuous T) (hU : Continuous U) : Continuous fun i => H.op (T i) (U i) (k i) := by
  refine cont_max (h := fun i => H.op (T i) (U i) (k i)) hT hU ?_
  intro j i
  let k' : H.Good (T j - T i) (U j - U i) := fun x => by
    change H.i (T j x.val.1 - T i x.val.1) = H.j (U j x.val.2 - U i x.val.2)
    rw [map_sub, map_sub, k j x, k i x]
  simp only [dist_eq_norm]
  have hdiff : H.op (T j) (U j) (k j) - H.op (T i) (U i) (k i) =
      H.op (T j - T i) (U j - U i) k' := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext rfl
  rw [hdiff]
  exact H.norm_bound (le_trans (norm_nonneg _) (le_max_left _ _))
    (le_max_left _ _) (le_max_right _ _) k'

def Full : Prop :=
  Dense (Submodule.span 𝕜 (Set.range fun a : H.vectors × B.alg.carrier =>
    M.right a.2 (H.left a.1)) : Set M.V) ∧
  Dense (Submodule.span 𝕜 (Set.range fun a : H.vectors × C.alg.carrier =>
    N.right a.2 (H.rightProj a.1)) : Set N.V)

def firstComponent (h : H.Full) : Component H.moduleObj M where
  φ := P.l.toHom
  cont := AddMonoidHomClass.continuous_of_bound _ 1 fun x => by simpa using P.l.norm_le x
  p := H.left
  bound x := norm_fst_le x.val
  inner x y := (H.inner_l _ _).symm
  full := h.1

def secondComponent (h : H.Full) : Component H.moduleObj N where
  φ := P.r.toHom
  cont := AddMonoidHomClass.continuous_of_bound _ 1 fun x => by simpa using P.r.norm_le x
  p := H.rightProj
  bound x := norm_snd_le x.val
  inner x y := (H.inner_r _ _).symm
  full := h.2

theorem compact (h : H.Full) {T : H.moduleObj.V →L[𝕜] H.moduleObj.V}
    (ht : T ∈ H.moduleObj.adjointable)
    {U : M.V →L[𝕜] M.V} {V : N.V →L[𝕜] N.V}
    (hU : U ∈ M.compactOperators) (hV : V ∈ N.compactOperators)
    (hp : ∀ x, H.left (T x) = U (H.left x))
    (hq : ∀ x, H.rightProj (T x) = V (H.rightProj x)) :
    T ∈ H.moduleObj.compactOperators := by
  let : Fact (IsCStar 𝕜 D.alg.carrier) := ⟨D.admissible.2.1⟩
  exact compact_of_components (H.firstComponent h) (H.secondComponent h)
    (fun x => Prod.norm_def x.val) ⟨T,ht⟩ hU hV hp hq

end Matching
end Bost.KK.Gluing
