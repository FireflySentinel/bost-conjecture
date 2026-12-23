module

public import Bost.Amenable.HigsonKasparovDilatedCalculus

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Polynomial Bost.Analytic Bost.KK.Factorization
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

section Multiplier

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Φ" => dualDiracMorphism H unitTime

local instance factDilatedCfc1 : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance cfcCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

omit [CompleteSpace H] in
theorem cfc_dilatedBott_dualDirac (s : Ici (1:ℝ)) {g : ℂ → ℂ} (hg : Continuous g)
    (k : C₀(ℝ,ℂ)) :
    (cfc g (dilatedBott A hlinear hcocycle s)).val (Φ k) =
      Φ (bottTimes g hg (s:ℝ)⁻¹ k) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hn : (0:ℝ) < 2*(‖Φ k‖+‖k‖+1) := by positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near (fun r : ℝ => g r) (a:=-3) (b:=3)
    (hg.comp Complex.continuous_ofReal).continuousOn (div_pos hε hn)
  have h₁ := norm_cfc_sub_aeval_le (dilatedBott_selfAdjoint A hlinear hcocycle s)
    (norm_dilatedBott_le A hlinear hcocycle s) hg p (div_pos hε hn).le hp
  have h₂ : ‖Φ (bottTimes (fun z => p.eval z) p.continuous (s:ℝ)⁻¹ k)-
      Φ (bottTimes g hg (s:ℝ)⁻¹ k)‖ ≤ ε/(2*(‖Φ k‖+‖k‖+1))*‖k‖ := by
    rw [← map_sub,show bottTimes (fun z => p.eval z) p.continuous (s:ℝ)⁻¹ k-
      bottTimes g hg (s:ℝ)⁻¹ k = -(bottTimes g hg (s:ℝ)⁻¹ k-
        bottTimes (fun z => p.eval z) p.continuous (s:ℝ)⁻¹ k) from (neg_sub _ _).symm,
      map_neg,norm_neg]
    refine (NonUnitalStarAlgHom.norm_apply_le Φ _).trans
      (norm_bottTimes_sub_le hg p.continuous _ k (div_pos hε hn).le fun r hr => hp r ?_)
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have h₃ : ‖(cfc g (dilatedBott A hlinear hcocycle s)).val (Φ k)-
      (aeval (dilatedBott A hlinear hcocycle s) p).val (Φ k)‖ ≤
      ε/(2*(‖Φ k‖+‖k‖+1))*‖Φ k‖ :=
    ((cfc g (dilatedBott A hlinear hcocycle s)).val-
      (aeval (dilatedBott A hlinear hcocycle s) p).val).le_of_opNorm_le h₁ (Φ k)
  rw [aeval_dilatedBott] at h₃
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Φ (bottTimes (fun z => p.eval z) p.continuous (s:ℝ)⁻¹ k)) _).trans
    ((add_le_add h₃ h₂).trans ?_)
  rw [← mul_add,div_mul_eq_mul_div,div_le_iff₀ hn]
  nlinarith [norm_nonneg (Φ k),norm_nonneg k]

omit [CompleteSpace H] in
theorem cfc_dilatedBott (s : Ici (1:ℝ)) {g : ℂ → ℂ} (hg : Continuous g) (f : C₀(ℝ,ℂ))
    (h : ∀ x : ℝ, f x = g (bottBoundedScalar ((s:ℝ)⁻¹*x))) :
    cfc g (dilatedBott A hlinear hcocycle s) = hilbertLeft A hlinear hcocycle (Φ f) := by
  refine eq_hilbertLeft A hlinear hcocycle _ _ fun k => ?_
  rw [cfc_dilatedBott_dualDirac A hlinear hcocycle s hg,← map_mul]
  congr 1
  ext x
  change g (bottBoundedScalar ((s:ℝ)⁻¹*x))*k x = f x*k x
  rw [h]

end Multiplier

end Bost.Amenable.HigsonKasparov
