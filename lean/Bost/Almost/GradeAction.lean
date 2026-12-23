module

public import Bost.Almost.GradeGroup
public import Bost.Almost.GradeContraction
public import Bost.Almost.GraphOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem adjoint_anticomm {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : Y → X → ℂ) (hsep : ∀ y z, (∀ x, P y x = P z x) → y = z)
    (hnL : ∀ y x, P (-y) x = -P y x) (hnR : ∀ y x, P y (-x) = -P y x)
    (J G : X → X) (Jt Gt : Y → Y)
    (hJ : ∀ y x, P (Jt y) x = P y (J x)) (hG : ∀ y x, P (Gt y) x = P y (G x))
    (h : ∀ x, J (G x) = -G (J x)) (y : Y) : Jt (Gt y) = -Gt (Jt y) := by
  apply hsep
  intro x
  calc
    P (Jt (Gt y)) x = P (Gt y) (J x) := hJ _ _
    _ = P y (G (J x)) := hG _ _
    _ = -P y (-G (J x)) := by rw [hnR,neg_neg]
    _ = -P y (J (G x)) := by rw [h]
    _ = -P (Jt y) (G x) := congrArg Neg.neg (hJ _ _).symm
    _ = -P (Gt (Jt y)) x := congrArg Neg.neg (hG _ _).symm
    _ = P (-Gt (Jt y)) x := (hnL _ _).symm

theorem JAtop_zero_grade {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.regionA s 0 p) (y : ℂ × C.wLp (-s) q) :
    C.JAtop s 0 p q (C.hatGrading (-s) q y) = -C.hatGrading (-s) q (C.JAtop s 0 p q y) :=
  adjoint_anticomm (C.hatPair (s := s) (p := p) (q := q)) (C.hatPair_unique hz.2.2.1 hz.2.2.2.1)
    (fun y x => map_neg (C.hatPairLeftLin (s := s) (p := p) (q := q) x) y)
    (fun y x => (C.hatPairCLM (s := s) (p := p) (q := q) y).toLinearMap.map_neg x)
    (C.JAop s 0 p) (C.hatGrading s p) (C.JAtop s 0 p q) (C.hatGrading (-s) q)
    (C.JAtop_pair hz) (C.hatGrading_pair (s := s) (p := p) (q := q)) (C.JAop_zero_grade hz) y

end Bost.Lafforgue.Chart
