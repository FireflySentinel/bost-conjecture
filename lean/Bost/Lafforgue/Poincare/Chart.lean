module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

open Set Filter Topology

namespace Bost.Lafforgue

structure Chart (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : Type) [Group Q] [TopologicalSpace Q] [MulAction Q V] where
  frame : V → V ≃L[ℝ] V
  frame_zero : frame 0 = ContinuousLinearEquiv.refl ℝ V
  contDiff_frame : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun A => (frame A : V →L[ℝ] V)
  contDiff_frame_symm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun A => ((frame A).symm : V →L[ℝ] V)
  frame_self : ∀ A, frame A A = A
  frame_deriv_le : ∃ C, ∀ A v w : V,
    ‖frame A (fderiv ℝ (fun B => ((frame B).symm : V →L[ℝ] V)) A ((frame A).symm v) w)‖ ≤
      C * ‖v‖ * ‖w‖
  dist : V → V → ℝ
  dist_self : ∀ A, dist A A = 0
  dist_comm : ∀ A B, dist A B = dist B A
  dist_triangle : ∀ A B C, dist A C ≤ dist A B + dist B C
  eq_of_dist_eq_zero : ∀ A B, dist A B = 0 → A = B
  dist_zero_left : ∀ A, dist 0 A = ‖A‖
  continuous_dist : Continuous fun p : V × V => dist p.1 p.2
  contDiff_dist_sq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : V × V => dist p.1 p.2 ^ 2
  continuous_smul : Continuous fun p : Q × V => p.1 • p.2
  contDiff_smul : ∀ g : Q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun A : V => g • A
  norm_frame_fderiv_smul : ∀ (g : Q) (A v : V),
    ‖frame (g • A) (fderiv ℝ (fun B : V => g • B) A ((frame A).symm v))‖ = ‖v‖
  frame_fderiv_smul_lip : ∃ c : ℝ, ∀ (g : Q) (w : V), ‖w‖ ≤ 1 →
    ‖(frame (g • w) : V →L[ℝ] V).comp
        ((fderiv ℝ (fun B : V => g • B) w).comp ((frame w).symm : V →L[ℝ] V)) -
      (frame (g • (0 : V)) : V →L[ℝ] V).comp (fderiv ℝ (fun B : V => g • B) 0)‖ ≤ c * ‖w‖
  dist_smul : ∀ (g : Q) (A B : V), dist (g • A) (g • B) = dist A B
  sec : V → Q
  continuous_sec : Continuous sec
  sec_smul_zero : ∀ A : V, sec A • (0 : V) = A
  geod : V → ℝ → V → V
  contDiff_geod : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : V × ℝ × V => geod p.1 p.2.1 p.2.2
  geod_zero_left : ∀ (t : ℝ) (A : V), geod 0 t A = t • A
  smul_geod : ∀ (g : Q) (u : V) (t : ℝ) (x : V), g • geod u t x = geod (g • u) t (g • x)
  geod_symm : ∀ (u : V) (t : ℝ) (x : V), geod u t x = geod x (1 - t) u
  dist_geod : ∀ (u x : V) (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    dist (geod u s x) (geod u t x) = |s - t| * dist u x
  dist_geod_geod_le : ∀ (x u v : V) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    dist (geod x t u) (geod x t v) ≤ t * dist u v
  curv : ℝ
  curv_pos : 0 < curv
  norm_frame_smul_le : ∀ (A : V) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    ‖(frame (t • A) : V →L[ℝ] V).comp ((frame A).symm : V →L[ℝ] V)‖ ≤ 1
  norm_frame_smul_symm_le : ∀ (A : V) (t : ℝ), t ∈ Ioc (0 : ℝ) 1 → A ≠ 0 →
    ‖(frame A : V →L[ℝ] V).comp ((frame (t • A)).symm : V →L[ℝ] V)‖ ≤
      t * Real.sinh (Real.sqrt curv * ‖A‖) / Real.sinh (Real.sqrt curv * (t * ‖A‖))
  norm_frame_deriv_geod : ∀ (u x : V) (t : ℝ),
    ‖frame (geod u t x) (fderiv ℝ (fun s : ℝ => geod u s x) t 1)‖ = dist u x
  radial_close : ∀ (R ρ₀ ε : ℝ), 0 < ε → ∃ N : ℝ, ∀ x u : V, ∀ r : ℝ, N ≤ ‖x‖ → ‖u‖ ≤ ρ₀ →
    r ∈ Icc (0 : ℝ) R →
    ‖(dist u x)⁻¹ • frame (geod x (r / dist u x) u)
          (fderiv ℝ (fun t : ℝ => geod x t u) (r / dist u x) 1) -
        ‖x‖⁻¹ • frame (geod x (r / ‖x‖) 0) (fderiv ℝ (fun t : ℝ => geod x t 0) (r / ‖x‖) 1)‖ ≤ ε
  jacobi_close : ∀ (R ρ₀ ε : ℝ), 0 < ε → ∃ N : ℝ, ∀ x u : V, ∀ r : ℝ, N ≤ ‖x‖ → ‖u‖ ≤ ρ₀ →
    r ∈ Icc (0 : ℝ) R →
    ‖(frame (geod x (r / dist u x) u) : V →L[ℝ] V).comp
          ((fderiv ℝ (fun y => geod u (1 - r / dist u x) y) x).comp
            ((frame x).symm : V →L[ℝ] V)) -
        (frame (geod x (r / ‖x‖) 0) : V →L[ℝ] V).comp
          ((fderiv ℝ (fun y => geod 0 (1 - r / ‖x‖) y) x).comp
            ((frame x).symm : V →L[ℝ] V))‖ ≤ ε

theorem Chart.exists_smul_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) (A : V) : ∃ g : Q, g • (0 : V) = A :=
  ⟨C.sec A, C.sec_smul_zero A⟩

end Bost.Lafforgue
