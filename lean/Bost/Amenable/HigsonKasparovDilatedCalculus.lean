module

public import Bost.Amenable.HigsonKasparovDilatedBott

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

local instance factDilatedCalculus1 : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance calculusCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

omit [CompleteSpace H] in
theorem aeval_dilatedBott (s : Ici (1:ℝ)) (p : ℂ[X]) (k : C₀(ℝ,ℂ)) :
    (aeval (dilatedBott A hlinear hcocycle s) p).val (Φ k) =
      Φ (bottTimes (fun z => p.eval z) p.continuous (s:ℝ)⁻¹ k) := by
  induction p using Polynomial.induction_on generalizing k with
  | C a =>
    rw [aeval_C]
    change a • Φ k = _
    rw [← map_smul]
    congr 1
    ext x
    change a*k x = (Polynomial.C a).eval _*k x
    rw [eval_C]
  | add p q hp hq =>
    rw [map_add]
    change (aeval (dilatedBott A hlinear hcocycle s) p).val (Φ k)+
      (aeval (dilatedBott A hlinear hcocycle s) q).val (Φ k) = _
    rw [hp,hq,← map_add]
    congr 1
    ext x
    change p.eval _*k x+q.eval _*k x = (p+q).eval _*k x
    rw [eval_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    change (aeval (dilatedBott A hlinear hcocycle s) (Polynomial.C a*X^n)).val
      ((dilatedBott A hlinear hcocycle s).val (Φ k)) = _
    rw [dilatedBott_dualDirac,ih]
    congr 1
    ext x
    change (Polynomial.C a*X^n).eval _*(((bottBoundedScalar ((s:ℝ)⁻¹*x) : ℝ) : ℂ)*k x) =
      (Polynomial.C a*X^n*X).eval _*k x
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    ring

end Multiplier

end Bost.Amenable.HigsonKasparov
