module

public import Bost.Lafforgue.Poincare.BoundsEst
public import Bost.Lafforgue.Poincare.BoundsLin
public import Bost.Lafforgue.Poincare.BoundsLoc
public import Bost.Lafforgue.Poincare.BoundsLip

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem Kraw_congr_ae {f g : V → Lam V} (h : f =ᵐ[C.vol] g) : C.Kraw f = C.Kraw g := by
  exact C.sch_Kraw_congr_ae h

theorem Eraw_congr_ae {f g : V → Lam V} (h : f =ᵐ[C.vol] g) : C.Eraw f = C.Eraw g := by
  exact C.sch_Eraw_congr_ae h

theorem E0raw_congr_ae {f g : V → Lam V} (h : f =ᵐ[C.vol] g) : C.E0raw f = C.E0raw g := by
  exact C.sch_E0raw_congr_ae h

theorem Kraw_bound : ∃ c r : ℝ, 0 ≤ c ∧ 0 ≤ r ∧ ∀ (s : ℝ) (p : ℝ≥0∞) (f : V → Lam V),
    1 ≤ p → p ≠ ∞ → AEStronglyMeasurable f C.vol →
      AEStronglyMeasurable (C.Kraw f) C.vol ∧
        eLpNorm (fun A => wt s A • C.Kraw f A) p C.vol ≤
          ENNReal.ofReal (c * Real.exp (|s| * r)) * eLpNorm (fun A => wt s A • f A) p C.vol := by
  exact C.sch_Kraw_bound

theorem Eraw_bound : ∃ c r : ℝ, 0 ≤ c ∧ 0 ≤ r ∧ ∀ (s : ℝ) (p : ℝ≥0∞) (f : V → Lam V),
    1 ≤ p → p ≠ ∞ → AEStronglyMeasurable f C.vol →
      AEStronglyMeasurable (C.Eraw f) C.vol ∧
        eLpNorm (fun A => wt s A • C.Eraw f A) p C.vol ≤
          ENNReal.ofReal (c * Real.exp (|s| * r)) * eLpNorm (fun A => wt s A • f A) p C.vol := by
  exact C.sch_Eraw_bound

theorem Kraw_add (s : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) {f g : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) (hg : MemLp (fun A => wt s A • g A) p C.vol) :
    C.Kraw (f + g) =ᵐ[C.vol] C.Kraw f + C.Kraw g := by
  exact C.sch_Kraw_add s p hp hf hg

theorem Kraw_smul (c : ℂ) (f : V → Lam V) : C.Kraw (c • f) = c • C.Kraw f := by
  exact C.sch_Kraw_smul c f

theorem Eraw_add (s : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) {f g : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) (hg : MemLp (fun A => wt s A • g A) p C.vol) :
    C.Eraw (f + g) = C.Eraw f + C.Eraw g := by
  exact C.sch_Eraw_add s p hp hf hg

theorem Eraw_smul (c : ℂ) (f : V → Lam V) : C.Eraw (c • f) = c • C.Eraw f := by
  exact C.sch_Eraw_smul c f

theorem E0raw_add (s : ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) {f g : V → Lam V}
    (hf : MemLp (fun A => wt s A • f A) p C.vol) (hg : MemLp (fun A => wt s A • g A) p C.vol) :
    C.E0raw (f + g) = C.E0raw f + C.E0raw g := by
  exact C.sch_E0raw_add s p hp hf hg

theorem E0raw_smul (c : ℂ) (f : V → Lam V) : C.E0raw (c • f) = c • C.E0raw f := by
  exact C.sch_E0raw_smul c f

theorem Kraw_propagation : ∃ r : ℝ, ∀ (f : V → Lam V) (y : V),
    (∀ z, C.dist y z ≤ r → f z = 0) → C.Kraw f y = 0 := by
  exact C.sch_Kraw_propagation

theorem Eraw_propagation : ∃ r : ℝ, ∀ (f : V → Lam V) (y : V),
    (∀ z, C.dist y z ≤ r → f z = 0) → C.Eraw f y = 0 := by
  exact C.sch_Eraw_propagation

theorem Eraw_local : ∃ c r : ℝ, ∀ (f : V → Lam V) (_hf : LocallyIntegrable f C.vol) (y : V),
    ‖C.Eraw f y‖ ≤ c * ∫ z in {z | C.dist y z ≤ r}, ‖f z‖ ∂C.vol := by
  exact C.sch_Eraw_local

theorem Eraw_lipschitz : ∃ c r : ℝ, ∀ (f : V → Lam V) (_hf : LocallyIntegrable f C.vol) (y y' : V),
    C.dist y y' ≤ 1 →
    ‖C.Eraw f y - C.Eraw f y'‖ ≤ c * C.dist y y' * ∫ z in {z | C.dist y z ≤ r}, ‖f z‖ ∂C.vol := by
  exact C.sch_Eraw_lipschitz

theorem E0raw_local : ∃ c r : ℝ, ∀ (f : V → Lam V) (_hf : LocallyIntegrable f C.vol),
    ‖C.E0raw f‖ ≤ c * ∫ z in {z | ‖z‖ ≤ r}, ‖f z‖ ∂C.vol := by
  exact C.sch_E0raw_local

end Chart

end Bost.Lafforgue
