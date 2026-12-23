module

public import Bost.KK.Gluing.Diagram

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

structure Matching (P : Diagram D B C L) (M : HilbertModule.{_,_,u} 𝕜 B.alg.carrier)
    (N : HilbertModule.{_,_,u} 𝕜 C.alg.carrier) (R : HilbertModule.{_,_,u} 𝕜 L.alg.carrier) where
  i : M.V →L[𝕜] R.V
  j : N.V →L[𝕜] R.V
  right_i (b x) : i (M.right b x) = R.right (P.f.toHom b) (i x)
  right_j (c y) : j (N.right c y) = R.right (P.g.toHom c) (j y)
  inner_i (x y) : R.inner (i x) (i y) = P.f.toHom (M.inner x y)
  inner_j (x y) : R.inner (j x) (j y) = P.g.toHom (N.inner x y)

namespace Matching

variable (H : Matching P M N R)

def vectors : Submodule 𝕜 (M.V × N.V) where
  carrier := {p | H.i p.1 = H.j p.2}
  add_mem' {x y} hx hy := by
    change H.i x.1 = H.j x.2 at hx
    change H.i y.1 = H.j y.2 at hy
    simp [hx,hy]
  zero_mem' := by simp
  smul_mem' c x hx := by
    change H.i x.1 = H.j x.2 at hx
    simp [hx]

theorem closed : IsClosed (H.vectors : Set (M.V × N.V)) :=
  isClosed_eq (H.i.continuous.comp continuous_fst) (H.j.continuous.comp continuous_snd)

theorem eq (x : H.vectors) : H.i x.val.1 = H.j x.val.2 := x.property

def inner (x y : H.vectors) : D.alg.carrier :=
  P.lift (M.inner x.val.1 y.val.1) (N.inner x.val.2 y.val.2) (by
    rw [← H.inner_i, ← H.inner_j, H.eq, H.eq])

@[simp] theorem inner_l (x y : H.vectors) :
    P.l.toHom (H.inner x y) = M.inner x.val.1 y.val.1 := P.left_lift _ _ _

@[simp] theorem inner_r (x y : H.vectors) :
    P.r.toHom (H.inner x y) = N.inner x.val.2 y.val.2 := P.right_lift _ _ _

def right (d : D.alg.carrier) (x : H.vectors) : H.vectors :=
  ⟨(M.right (P.l.toHom d) x.val.1, N.right (P.r.toHom d) x.val.2), by
    change H.i (M.right _ _) = H.j (N.right _ _)
    rw [H.right_i, H.right_j, P.comm, H.eq]⟩

def act : D.alg.carrier →ₗ[𝕜] H.vectors →ₗ[𝕜] H.vectors :=
  LinearMap.mk₂ 𝕜 H.right
    (fun a b x => by apply Subtype.ext; simp [right])
    (fun t a x => by apply Subtype.ext; simp [right])
    (fun a x y => by apply Subtype.ext; simp [right])
    (fun t a x => by apply Subtype.ext; simp [right])

theorem right_bound (d : D.alg.carrier) (x : H.vectors) : ‖H.right d x‖ ≤ ‖d‖ * ‖x‖ := by
  change ‖(M.right (P.l.toHom d) x.val.1, N.right (P.r.toHom d) x.val.2)‖ ≤ ‖d‖ * ‖x.val‖
  rw [Prod.norm_def]
  exact max_le ((M.right_bound _ _).trans (mul_le_mul (P.l.norm_le d) (norm_fst_le x.val)
    (norm_nonneg _) (norm_nonneg _))) ((N.right_bound _ _).trans
      (mul_le_mul (P.r.norm_le d) (norm_snd_le x.val) (norm_nonneg _) (norm_nonneg _)))

theorem norm_inner (x : H.vectors) : ‖H.inner x x‖ = ‖x‖^2 := by
  rw [P.norm_eq, inner_l, inner_r, M.inner_norm, N.inner_norm]
  change _ = ‖x.val‖^2
  rw [Prod.norm_def]
  rcases le_total ‖x.val.1‖ ‖x.val.2‖ with h|h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h _)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h _)]

def moduleObj : HilbertModule.{_,_,u} 𝕜 D.alg.carrier where
  V := H.vectors
  complete := H.closed.completeSpace_coe
  right := H.act.mkContinuous₂ 1 (fun d x => by rw [one_mul]; exact H.right_bound d x)
  right_mul d e x := by
    change H.right (d*e) x = H.right e (H.right d x)
    apply Subtype.ext
    simp [right, M.right_mul, N.right_mul]
  right_bound := H.right_bound
  inner := H.inner
  inner_add x y z := P.ext (by simp [M.inner_add]) (by simp [N.inner_add])
  inner_smul r x y := P.ext (by simp [M.inner_smul]) (by simp [N.inner_smul])
  inner_right x y d := by
    change H.inner x (H.right d y) = H.inner x y * d
    apply P.ext <;> simp [M.inner_right, N.inner_right, right]
  inner_star x y := P.ext (by simp [map_star, M.inner_star]) (by simp [map_star, N.inner_star])
  inner_positive x := P.positive _ (by rw [inner_l]; exact M.inner_positive _)
    (by rw [inner_r]; exact N.inner_positive _)
  inner_norm := H.norm_inner
  inner_bound x y := by
    rw [P.norm_eq, inner_l, inner_r]
    exact max_le ((M.inner_bound _ _).trans (mul_le_mul (norm_fst_le x.val) (norm_fst_le y.val)
      (norm_nonneg _) (norm_nonneg _))) ((N.inner_bound _ _).trans
        (mul_le_mul (norm_snd_le x.val) (norm_snd_le y.val) (norm_nonneg _) (norm_nonneg _)))

end Matching
end Bost.KK.Gluing
