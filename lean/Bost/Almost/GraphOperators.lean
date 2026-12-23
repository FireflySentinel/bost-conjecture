module

public import Bost.Analytic.GraphLinearOperators
public import Bost.Lafforgue.Poincare.Transpose

@[expose] public section

noncomputable section
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)
  {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA t α p)

def augmentedRightDifferential : C.EhatA t α p →L[ℂ] C.EhatA t α p :=
  graphDifferential _ (C.mem_EhatA_d hz)

def augmentedLeftDifferential : C.EhatLA t α p q →L[ℂ] C.EhatLA t α p q :=
  graphDifferential _ (C.mem_EhatLA_d hz)

def augmentedRightContraction : C.EhatA t α p →L[ℂ] C.EhatA t α p :=
  graphContraction _ (C.JAop t α p) (C.JAop_mem_EhatA hz)

def augmentedLeftContraction : C.EhatLA t α p q →L[ℂ] C.EhatLA t α p q :=
  graphContraction _ (C.JAtop t α p q) (C.JAtop_mem_EhatLA hz)

def augmentedRightFredholm : C.EhatA t α p →L[ℂ] C.EhatA t α p :=
  graphFredholm _ (C.JAop t α p) (C.mem_EhatA_d hz) (C.JAop_mem_EhatA hz)

def augmentedLeftFredholm : C.EhatLA t α p q →L[ℂ] C.EhatLA t α p q :=
  graphFredholm _ (C.JAtop t α p q) (C.mem_EhatLA_d hz) (C.JAtop_mem_EhatLA hz)

end Bost.Lafforgue.Chart
