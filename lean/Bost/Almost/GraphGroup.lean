module

public import Bost.Almost.GraphAction
public import Bost.Lafforgue.Homotopy.Degenerate
public import Bost.Lafforgue.Poincare.Transpose
public import Bost.Lafforgue.Poincare.EquivariantGraphCompact

@[expose] public section

noncomputable section

open Bost.Analytic
open scoped ENNReal

namespace Bost.Lafforgue

def scalarWeightedAction {G : Type*} [Group G] [TopologicalSpace G] (L : ContinuousLength G) :
    WeightedAction (𝕜 := ℂ) L ℂ where
  action := 1
  continuous_orbit _ := continuous_const
  growth g v := by
    change ‖v‖ ≤ L.weight g * ‖v‖
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (L.nonneg g))

def diagInvariantAction {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {L : ContinuousLength G}
    (ρ : WeightedAction (𝕜 := ℂ) L V) (D : Submodule ℂ (V × V))
    (hD : ∀ g x, x ∈ D → (ρ.action g x.1, ρ.action g x.2) ∈ D) :
    WeightedAction (𝕜 := ℂ) L D :=
  restrictAction (supAction ρ ρ) D (fun g x hx => hD g x hx)

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

def hatFormAct (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) :
    (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) :=
  (ContinuousLinearMap.id ℂ ℂ).prodMap (C.chartAct s p g)

@[simp] theorem hatFormAct_apply (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) (x : ℂ × C.wLp s p) :
    C.hatFormAct s p g x = (x.1, C.chartAct s p g x.2) := rfl

theorem norm_hatFormAct_le (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) (x : ℂ × C.wLp s p) :
    ‖C.hatFormAct s p g x‖ ≤ Real.exp (|s| * ‖g • (0 : V)‖) * ‖x‖ := by
  have h := Real.one_le_exp (mul_nonneg (abs_nonneg s) (norm_nonneg (g • (0 : V))))
  rw [C.hatFormAct_apply, norm_prod_le_iff]
  refine ⟨(norm_fst_le x).trans ?_, (C.chartAct_norm s p g x.2).trans ?_⟩
  · exact le_mul_of_one_le_left (norm_nonneg x) h
  · exact mul_le_mul_of_nonneg_left (norm_snd_le x) (Real.exp_pos _).le

def hatWeightedAction (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    WeightedAction (𝕜 := ℂ) (C.orbitLength.scale |s| (abs_nonneg s)) (ℂ × C.wLp s p) :=
  supAction (scalarWeightedAction (C.orbitLength.scale |s| (abs_nonneg s))) (C.formWeightedAction s p hp)

theorem hatWeightedAction_apply (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (g : Q) (x : ℂ × C.wLp s p) :
    (C.hatWeightedAction s p hp).action g x = C.hatFormAct s p g x := rfl

theorem mem_EhatA_zero_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) :
    x ∈ C.EhatA s 0 p ↔ x ∈ C.Ehat s p := by
  rw [C.th_carrier_iff, C.Ehat_iff_Eamb]
  simp only [add_zero, neg_zero, C.th_thetaAmb_zero_left]

theorem rightGraphAct_mem {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) (g : Q)
    (x : (ℂ × C.wLp s p) × (ℂ × C.wLp s p)) (hx : x ∈ C.EhatA s 0 p) :
    (C.hatFormAct s p g x.1, C.hatFormAct s p g x.2) ∈ C.EhatA s 0 p :=
  (C.mem_EhatA_zero_iff _).2 (C.hatActOp_mem_Ehat hz g x ((C.mem_EhatA_zero_iff x).1 hx))

theorem leftGraphAct_mem {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.region s p) (g : Q) (y : (ℂ × C.wLp (-s) q) × (ℂ × C.wLp (-s) q))
    (hy : y ∈ C.EhatLA s 0 p q) :
    (C.hatFormAct (-s) q g y.1, C.hatFormAct (-s) q g y.2) ∈ C.EhatLA s 0 p q := by
  intro x hx
  have h := hy _ (C.rightGraphAct_mem hz g⁻¹ x hx)
  exact (C.hatAct_pair (s := s) g y.2 x.1).trans
    (h.trans (C.hatAct_pair (s := s) g y.1 x.2).symm)

def rightGraphWeightedAction {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    WeightedAction (𝕜 := ℂ) (C.orbitLength.scale |s| (abs_nonneg s)) (C.EhatA s 0 p) :=
  diagInvariantAction (C.hatWeightedAction s p hz.2.1) (C.EhatA s 0 p)
    (fun g x hx => C.rightGraphAct_mem hz g x hx)

def leftGraphWeightedAction {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hz : C.region s p) (hq : q ≠ ∞) :
    WeightedAction (𝕜 := ℂ) (C.orbitLength.scale |s| (abs_nonneg s)) (C.EhatLA s 0 p q) :=
  (diagInvariantAction (C.hatWeightedAction (-s) q hq) (C.EhatLA s 0 p q)
    (fun g x hx => C.leftGraphAct_mem hz g x hx)).enlargeLength (fun g => by
      change |-s| * C.orbitLength g ≤ |s| * C.orbitLength g
      rw [abs_neg])

end Chart

end Bost.Lafforgue
