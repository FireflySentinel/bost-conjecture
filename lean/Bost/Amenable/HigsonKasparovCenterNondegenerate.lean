module

public import Bost.Amenable.HigsonKasparovStageCenter
public import Bost.Analytic.C0OpenClosed
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open Set Topology
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic

theorem stageCenter_nonDegenerate (m : ℕ) :
    Dense {f : Stage m | ∃ c g, stageCenterFunction c * g = f} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let K := {x : StageSpace m | ε/2 ≤ ‖f x‖}
  have hK : IsCompact K := isCompact_c0_superlevel f (half_pos hε)
  have hC : IsCompact (stageCenterPoint '' K) := hK.image (continuous_stageCenterPoint m)
  obtain ⟨φ,hφ,_,hφc,hφr⟩ := exists_continuous_one_zero_of_isCompact hC isClosed_empty (disjoint_empty _)
  let c : C₀(Center (RealVec m),ℂ) :=
    ⟨⟨fun y => (φ y : ℂ),Complex.continuous_ofReal.comp φ.continuous⟩,
      (hφc.comp_left (by simp : Complex.ofReal (0:ℝ) = 0)).is_zero_at_infty⟩
  let g := stageCenterFunction c * f
  refine ⟨g,⟨c,f,rfl⟩,?_⟩
  have hb : ‖(f-g).toBCF‖ ≤ ε/2 := by
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    let y := stageCenterPoint x
    change ‖f x - algebraMap ℂ (SpinOps m) (φ y : ℂ) * f x‖ ≤ ε/2
    have he : f x - algebraMap ℂ (SpinOps m) (φ y : ℂ) * f x = ((1-φ y : ℝ):ℂ) • f x := by
      rw [← Algebra.smul_def,Complex.ofReal_sub,Complex.ofReal_one]
      exact ((sub_smul (1:ℂ) (φ y : ℂ) (f x)).trans
        (congrArg (fun a : SpinOps m => a - (φ y : ℂ) • f x) (one_smul ℂ (f x)))).symm
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hφr y).2)]
    by_cases hx : x ∈ K
    · have hs : φ y = 1 := hφ ⟨x,hx,rfl⟩
      rw [hs,sub_self,zero_mul]
      exact (half_pos hε).le
    · have hx' : ‖f x‖ < ε/2 := lt_of_not_ge hx
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hφr y).1)).trans hx'.le
  calc
    dist f g = dist f.toBCF g.toBCF := ZeroAtInftyContinuousMap.dist_toBCF_eq_dist.symm
    _ = ‖(f-g).toBCF‖ := dist_eq_norm f.toBCF g.toBCF
    _ < ε := hb.trans_lt (half_lt_self hε)

end Bost.Amenable.HigsonKasparov
