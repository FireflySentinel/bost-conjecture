module

public import Bost.Almost.GraphAugmentation
public import Bost.Almost.GraphCycle
public import Bost.Almost.GraphClosed
public import Bost.Almost.GraphGroup
public import Bost.Lafforgue.Poincare.SpacesDual

@[expose] public section

noncomputable section
open MeasureTheory ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

def formBilinear : C.wLp (-s) q →L[ℂ] C.wLp s p →L[ℂ] ℂ :=
  (2 : ℂ) • (C.hatBilinear (t := s) (p := p) (q := q)).bilinearComp
    (ContinuousLinearMap.inr ℂ ℂ (C.wLp (-s) q)) (ContinuousLinearMap.inr ℂ ℂ (C.wLp s p))

theorem formBilinear_apply (y : C.wLp (-s) q) (x : C.wLp s p) : C.formBilinear (s := s) y x =
    ∫ z, Lam.bil V (y.val z) (x.val z) ∂C.vol := by
  change (2 : ℂ) * C.hatBilinear (t := s) (p := p) (q := q) (0,y) (0,x) = _
  rw [C.hatBilinear_apply,show (2 : ℂ)*((1/2)*C.hatPair (s := s) (p := p) (q := q) (0,y) (0,x)) =
    C.hatPair (s := s) (p := p) (q := q) (0,y) (0,x) by ring]
  unfold hatPair
  simp only [zero_mul,zero_add]

theorem formBilinear_norm : ‖C.formBilinear (s := s) (p := p) (q := q)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
  intro y x
  rw [C.formBilinear_apply,one_mul]
  exact C.norm_integral_bil_le y x

theorem formBilinear_surj (hp : 1 < p) (hpt : p ≠ ∞) :
    Function.Surjective (C.formBilinear (s := s) (p := p) (q := q)) := by
  intro ℓ
  obtain ⟨y,hy,_⟩ := C.exists_dual_rep (q := q) hp hpt ℓ
  exact ⟨y,ContinuousLinearMap.ext (fun x => (C.formBilinear_apply y x).trans (hy x).symm)⟩

abbrev EdomDual := pairingDualGraph (C.formBilinear (s := s) (p := p) (q := q)) (C.Edom s p)

def deRhamPair : BanachPair ℂ ℂ :=
  graphBanachPair (C.formBilinear (s := s) (p := p) (q := q)) (C.Edom s p) (C.EdomDual (s := s) (p := p) (q := q))
    (C.formBilinear_norm (s := s) (p := p) (q := q)) ((C.testGraph s p).isClosed_topologicalClosure)
    (isClosed_pairingDualGraph _ _)

theorem EhatA_scalarAugmentRight (hz : C.region s p) :
    C.EhatA s 0 p = scalarAugmentRightGraph (C.Edom s p) (C.oneW hz) := by
  ext x
  rw [C.mem_EhatA_zero_iff,C.mem_Ehat_iff hz,scalarAugmentRight_mem,and_comm]

theorem scalarAugmentedPairing_eq (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    scalarAugmentPairing (C.formBilinear (s := s) (p := p) (q := q)) y x = C.hatPair y x := by
  rw [scalarAugmentPairing_apply,C.formBilinear_apply]
  rfl

theorem EhatLA_scalarAugmentLeft (hz : C.region s p) : C.EhatLA s 0 p q =
    scalarAugmentLeftGraph (C.formBilinear (s := s) (p := p) (q := q)) (C.Edom s p) (C.oneW hz) := by
  ext y
  change (∀ x ∈ C.EhatA s 0 p,C.hatPair y.2 x.1 = C.hatPair y.1 x.2) ↔
    ∀ x ∈ scalarAugmentRightGraph (C.Edom s p) (C.oneW hz),
      scalarAugmentPairing (C.formBilinear (s := s) (p := p) (q := q)) y.2 x.1 =
      scalarAugmentPairing (C.formBilinear (s := s) (p := p) (q := q)) y.1 x.2
  simp only [C.EhatA_scalarAugmentRight hz,C.scalarAugmentedPairing_eq]

def submoduleCLEq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D E : Submodule ℂ X} (h : D = E) : D ≃L[ℂ] E := by
  subst E
  exact ContinuousLinearEquiv.refl ℂ D

def deRhamAugmentedRightEquiv (hz : C.region s p) : (ℂ × C.Edom s p) ≃L[ℂ] C.EhatA s 0 p :=
  (scalarAugmentRightEquiv (C.Edom s p) (C.oneW hz)).trans (submoduleCLEq (C.EhatA_scalarAugmentRight hz).symm)

def deRhamAugmentedLeftEquiv (hz : C.region s p) : (ℂ × C.EdomDual (s := s) (p := p) (q := q)) ≃L[ℂ] C.EhatLA s 0 p q :=
  (scalarAugmentLeftEquiv (C.formBilinear (s := s) (p := p) (q := q)) (C.Edom s p) (C.oneW hz)).trans
    (submoduleCLEq (C.EhatLA_scalarAugmentLeft hz).symm)

end Bost.Lafforgue.Chart
