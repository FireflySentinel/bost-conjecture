module

public import Bost.Almost.UntwistedDirac
public import Bost.Almost.DeRhamHilbertCycle
public import Bost.Almost.DiracCompactIntertwine

@[expose] public noncomputable section

open Set MeasureTheory LinearPMap ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Dirac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {d : E →ₗ.[ℂ] E} (hd : Dense (d.domain : Set E))
  (A A' : E →L[ℂ] E) (hA : star A' = A)
  (h : ∀ x y : E, (x,y) ∈ d.graph → (A x,A y) ∈ d.graph)
  (h' : ∀ x y : E, (x,y) ∈ d.graph → (A' x,A' y) ∈ d.graph)

include h h' hA hd in
theorem addAdjoint_covariant_exact {x : E} (hx : x ∈ (d+d†).domain) :
    A x ∈ (d+d†).domain ∧ tot (d+d†) (A x) = A (tot (d+d†) x) := by
  have H := addAdjoint_covariant hd A A' 0 0 hA
    (fun x y hxy => by simpa only [_root_.zero_apply,add_zero] using h x y hxy)
    (fun x y hxy => by simpa only [_root_.zero_apply,add_zero] using h' x y hxy) hx
  rw [star_zero,sub_zero,_root_.zero_apply] at H
  exact ⟨H.1,sub_eq_zero.mp H.2⟩

variable {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    (U : E →L[ℂ] E)
    (hU : ∀ x ∈ T.domain, U x ∈ T.domain ∧ tot T (U x) = U (tot T x))

include hU in
theorem btr_commute_exact : Commute (btr hT) U := by
  have hZ : ∀ x ∈ T.domain, tot T (U x)-U (tot T x)=(0 : E →L[ℂ] E) x :=
    fun x hx => by rw [(hU x hx).2,sub_self,_root_.zero_apply]
  have h := btr_intertwine_norm_le hT hT (fun x hx => (hU x hx).1) hZ
  rw [norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Bost.Lafforgue.Dirac

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "L2" => Lp (Lam V) 2 C.vol
local instance unweightedCovarianceExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance unweightedCovarianceInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance unweightedCovarianceComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

theorem unweightedEdom_parity (x y : L2) (h : (x,y) ∈ C.unweightedEdom) :
    (C.deRhamHilbertParity x,-C.deRhamHilbertParity y) ∈ C.unweightedEdom := by
  have he (a b : L2) : (a,b) ∈ C.twistedEdom 0 ↔ (a,b) ∈ C.unweightedEdom := by
    rw [C.twistedEdom_iff_unweighted]
    simp
  exact (he _ _).mp (C.deRhamHilbertParity_twistedGraph _ _ ((he _ _).mpr h))

theorem unweightedDirac_anticommute_parity (x : L2) (hx : x ∈ (C.unweightedDirac hs).domain) :
    C.deRhamParityOperator x ∈ (C.unweightedDirac hs).domain ∧
      Dirac.tot (C.unweightedDirac hs) (C.deRhamParityOperator x) =
        -C.deRhamParityOperator (Dirac.tot (C.unweightedDirac hs) x) :=
  @Dirac.addAdjoint_anticommute L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.unweightedExteriorDerivative hs) (C.unweightedExteriorDerivative_dense hs)
    C.deRhamParityOperator C.deRhamHilbertParity_selfAdjoint
    (fun x y h => (graphPartial_mem _ _).mpr (C.unweightedEdom_parity x y ((graphPartial_mem _ _).mp h))) x hx

theorem unweightedDirac_groupCovariant (g : Q) (x : L2) (hx : x ∈ (C.unweightedDirac hs).domain) :
    C.deRhamHilbertGroupOperator g x ∈ (C.unweightedDirac hs).domain ∧
      Dirac.tot (C.unweightedDirac hs) (C.deRhamHilbertGroupOperator g x) =
      C.deRhamHilbertGroupOperator g (Dirac.tot (C.unweightedDirac hs) x) :=
  @Dirac.addAdjoint_covariant_exact L2 (inferInstanceAs (NormedAddCommGroup L2))
    (inferInstanceAs (InnerProductSpace ℂ L2)) (inferInstanceAs (CompleteSpace L2))
    (C.unweightedExteriorDerivative hs) (C.unweightedExteriorDerivative_dense hs)
    (C.deRhamHilbertGroupOperator g) (C.deRhamHilbertGroupOperator g⁻¹)
    ((C.deRhamHilbertGroupOperator_star g⁻¹).trans (congrArg C.deRhamHilbertGroupOperator (inv_inv g)))
    (fun a b h => (graphPartial_mem _ _).mpr (C.unweightedEdom_act g a b ((graphPartial_mem _ _).mp h)))
    (fun a b h => (graphPartial_mem _ _).mpr (C.unweightedEdom_act g⁻¹ a b ((graphPartial_mem _ _).mp h))) x hx

theorem unweightedBtr_odd : Dirac.btr (C.unweightedDirac_selfAdjoint hs)*C.deRhamParityOperator =
    -(C.deRhamParityOperator*Dirac.btr (C.unweightedDirac_selfAdjoint hs)) :=
  Dirac.btr_anticommute (C.unweightedDirac_selfAdjoint hs) C.deRhamParityOperator
    (C.unweightedDirac_anticommute_parity hs)

theorem unweightedBtr_group_commute (g : Q) :
    Commute (Dirac.btr (C.unweightedDirac_selfAdjoint hs)) (C.deRhamHilbertGroupOperator g) :=
  Dirac.btr_commute_exact (C.unweightedDirac_selfAdjoint hs) (C.deRhamHilbertGroupOperator g)
    (C.unweightedDirac_groupCovariant hs g)

theorem unweightedBtr_equivariant (g : Q) :
    Bost.Lafforgue.scalarFredholmTranslate C.deRhamHilbertAct g (Dirac.btr (C.unweightedDirac_selfAdjoint hs)) =
      Dirac.btr (C.unweightedDirac_selfAdjoint hs) := by
  have h : C.deRhamHilbertGroupOperator g*C.deRhamHilbertGroupOperator g⁻¹=1 := by
    apply ContinuousLinearMap.ext
    intro x
    change C.deRhamHilbertAct g (C.deRhamHilbertAct g⁻¹ x)=x
    rw [← C.deRhamHilbertAct_mul,mul_inv_cancel,C.deRhamHilbertAct_one]
  change C.deRhamHilbertGroupOperator g*Dirac.btr (C.unweightedDirac_selfAdjoint hs)*
      C.deRhamHilbertGroupOperator g⁻¹ = _
  exact (congrArg (fun T : L2 →L[ℂ] L2 => T*C.deRhamHilbertGroupOperator g⁻¹)
    (C.unweightedBtr_group_commute hs g).eq.symm).trans
    ((mul_assoc _ _ _).trans ((congrArg (fun T : L2 →L[ℂ] L2 => Dirac.btr (C.unweightedDirac_selfAdjoint hs)*T) h).trans (mul_one _)))

end Bost.Lafforgue.Chart
