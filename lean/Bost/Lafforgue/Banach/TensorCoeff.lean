module

public import Bost.Lafforgue.Banach.TensorCycle
public import Bost.Analytic.ContinuousSectionSpan
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

noncomputable section

open scoped TensorProduct unitInterval
open UniformSpace Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

section CStar

variable (N : Type*) [NonUnitalCStarAlgebra N] [PartialOrder N] [StarOrderedRing N]

theorem cstar_approx_left (n : N) (ε : ℝ) (hε : 0 < ε) : ∃ u : N, ‖u‖ ≤ 1 ∧ ‖u * n - n‖ < ε := by
  have hl := CStarAlgebra.increasingApproximateUnit N
  obtain ⟨u, h1, h2⟩ := (((hl.tendsto_mul_right n).eventually
    (Metric.ball_mem_nhds n hε)).and hl.eventually_norm).exists
  exact ⟨u, h2, by rw [← dist_eq_norm]; exact h1⟩

theorem cstar_approx_right (n : N) (ε : ℝ) (hε : 0 < ε) : ∃ u : N, ‖u‖ ≤ 1 ∧ ‖n * u - n‖ < ε := by
  have hl := CStarAlgebra.increasingApproximateUnit N
  obtain ⟨u, h1, h2⟩ := (((hl.tendsto_mul_left n).eventually
    (Metric.ball_mem_nhds n hε)).and hl.eventually_norm).exists
  exact ⟨u, h2, by rw [← dist_eq_norm]; exact h1⟩

end CStar

namespace CoeffData

variable (N : Type*) [NonUnitalNormedRing N] [NormedSpace ℂ N] [IsScalarTower ℂ N N]
  [SMulCommClass ℂ N N]

def scalar : CoeffData ℂ N N where
  J := Unit
  χ _ := ContinuousLinearMap.id ℂ ℂ
  e := 1
  χ_e _ := rfl
  e_mul b := one_mul b
  mul_e b := mul_one b
  χ_mul _ _ _ := rfl
  norm_χ _ _ := le_rfl
  ι := ContinuousLinearMap.lsmul ℂ ℂ
  χD _ := ContinuousLinearMap.id ℂ N
  χD_ι _ _ _ := rfl
  norm_χD _ _ := le_rfl
  norm_le d _ _ h := h ()
  ι_mul φ m ψ n := smul_mul_smul_comm φ m ψ n
  dense := by
    have h : Submodule.span ℂ (Set.range fun q : ℂ × N => ContinuousLinearMap.lsmul ℂ ℂ q.1 q.2) = ⊤ :=
      eq_top_iff.mpr fun m _ => Submodule.subset_span ⟨(1, m), one_smul ℂ m⟩
    rw [h, Submodule.top_coe]
    exact dense_univ

@[simp] theorem scalar_ι (c : ℂ) (m : N) : (scalar N).ι c m = c • m := rfl

def pathι : C(I, ℂ) →L[ℂ] N →L[ℂ] C(I, N) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun φ m => weightedConstant φ m)
      (fun φ ψ m => ContinuousMap.ext fun t => add_smul (φ t) (ψ t) m)
      (fun c φ m => ContinuousMap.ext fun t => mul_smul c (φ t) m)
      (fun φ m n => map_add (weightedConstant φ) m n)
      (fun c φ m => map_smul (weightedConstant φ) c m))
    1 (fun φ m => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      change ‖φ t • m‖ ≤ ‖φ‖ * ‖m‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm t) (norm_nonneg m))

omit [IsScalarTower ℂ N N] [SMulCommClass ℂ N N] in
@[simp] theorem pathι_apply (φ : C(I, ℂ)) (m : N) (t : I) : pathι N φ m t = φ t • m := rfl

variable [CompleteSpace N]

def path : CoeffData C(I, ℂ) N C(I, N) where
  J := I
  χ t := ContinuousMap.evalCLM ℂ t
  e := 1
  χ_e _ := rfl
  e_mul b := one_mul b
  mul_e b := mul_one b
  χ_mul _ _ _ := rfl
  norm_χ t a := a.norm_coe_le_norm t
  ι := pathι N
  χD t := ContinuousMap.evalCLM ℂ t
  χD_ι _ _ _ := rfl
  norm_χD t d := d.norm_coe_le_norm t
  norm_le d _ hC h := (ContinuousMap.norm_le d hC).mpr h
  ι_mul φ m ψ n := ContinuousMap.ext fun t => smul_mul_smul_comm (φ t) m (ψ t) n
  dense := (dense_weightedConstants (𝕜 := ℂ) (J := I) (dense_univ (X := N))).mono
    (SetLike.coe_mono (Submodule.span_mono (by
      rintro _ ⟨v, -, f, rfl⟩
      exact ⟨(f, v), rfl⟩)))

omit [CompleteSpace N] in
@[simp] theorem path_ι_apply (φ : C(I, ℂ)) (m : N) (t : I) : (path N).ι φ m t = φ t • m := rfl

end CoeffData

section Hyp

variable {G : Type*} [Group G] [TopologicalSpace G] (N : Type*) [NonUnitalCStarAlgebra N]
  [PartialOrder N] [StarOrderedRing N] (ν : IsometricAction ℂ G N)

omit [TopologicalSpace G] in
theorem tensorHyp_scalar :
    TensorHyp (CoeffData.scalar N) (IsometricAction.trivial : IsometricAction ℂ G ℂ) ν ν where
  fix _ _ := rfl
  compat g φ m := ν.map_smul g φ m
  approx_left := cstar_approx_left N
  approx_right := cstar_approx_right N

omit [TopologicalSpace G] in
theorem tensorHyp_path :
    TensorHyp (CoeffData.path N) (sectionAction (J := I) (IsometricAction.trivial : IsometricAction ℂ G ℂ))
      ν (sectionAction (J := I) ν) where
  fix _ _ := ContinuousMap.ext fun _ => rfl
  compat g φ m := ContinuousMap.ext fun t => ν.map_smul g (φ t) m
  approx_left := cstar_approx_left N
  approx_right := cstar_approx_right N

end Hyp

end Bost.Lafforgue
