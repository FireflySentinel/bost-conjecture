module

public import Bost.Lafforgue.Poincare.EquivariantFrozenApprox

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem CompatibleOperator.normAt_region (T : C.CompatibleOperator) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p) :
    T.normAt C (s,p.toReal⁻¹) = ‖T.op s p hz‖ := by
  classical
  let f : ℝ≥0∞ → ℝ := fun p => if hp : C.region s p then
    letI : Fact (1 ≤ p) := ⟨hp.1.le⟩
    ‖T.op s p hp‖ else 0
  let ho := C.region_interpRegion hz
  have h₁ : T.normAt C (s,p.toReal⁻¹) = f (interpExponent p.toReal⁻¹) := by
    rw [T.normAt_eq C ho]
    dsimp [f]
    rw [dite_eq_left (C.interpRegion_region ho)]
  have h₂ : f p = ‖T.op s p hz‖ := dite_eq_left hz
  rw [h₁,interpExponent_recover hz.1 hz.2.1,h₂]

theorem CompatibleOperator.norm_nearby (F : (ℝ × Q) → C.CompatibleOperator) {z₀ : ℝ × ℝ × ℝ≥0∞}
    (hz₀ : C.regionA z₀.1 z₀.2.1 z₀.2.2) (g : Q) {δ H A η : ℝ}
    (hδ : 0 < δ) (hH : 0 ≤ H) (hA : 0 < A) (hη : (8*Real.exp (4*H))*A < η)
    (hbox : ∀ x ∈ interpBox (z₀.1+z₀.2.1,z₀.2.2.toReal⁻¹) δ, C.interpRegion x ∧ |x.1| ≤ H)
    (hcont : ∀ x, C.interpRegion x → ContinuousAt (fun w => (F w).normAt C x) (z₀.2.1,g))
    (hcenter : (F (z₀.2.1,g)).normAt C (z₀.1+z₀.2.1,z₀.2.2.toReal⁻¹) ≤ A/2) :
    ∃ U ∈ 𝓝 z₀, ∃ W ∈ 𝓝 g, ∀ z ∈ U, ∀ g' ∈ W, ∀ (_ : Fact (1 ≤ z.2.2)) (hz : C.regionA z.1 z.2.1 z.2.2),
      ‖(F (z.2.1,g')).op (z.1+z.2.1) z.2.2 hz.2.2‖ ≤ η := by
  let o := (z₀.1+z₀.2.1,z₀.2.2.toReal⁻¹)
  let w₀ := (z₀.2.1,g)
  have ho : C.interpRegion o := C.region_interpRegion hz₀.2.2
  have h₀ : ∀ᶠ w in 𝓝 w₀, (F w).normAt C o ≤ A :=
    (hcont o ho).eventually (Iic_mem_nhds (hcenter.trans_lt (half_lt_self hA)))
  obtain ⟨δ',hδ',hN⟩ := CompatibleOperator.normAt_eventually_small C F hδ hH hbox hA hη h₀
    (fun i j => hcont _ (hbox _ (interpCorner_mem_box _ hδ.le i j)).1)
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.1 (show {w : ℝ × Q | ∀ x ∈ interpBox o δ', (F w).normAt C x ≤ η} ∈ 𝓝 w₀ from hN)
  let xParam := fun z : ℝ × ℝ × ℝ≥0∞ => (z.1+z.2.1,z.2.2.toReal⁻¹)
  have hp0 : z₀.2.2.toReal ≠ 0 := (ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans hz₀.2.2.1)) hz₀.2.2.2.1).ne'
  have hP : ContinuousAt (fun z : ℝ × ℝ × ℝ≥0∞ => z.2.2.toReal) z₀ :=
    (ENNReal.continuousAt_toReal hz₀.2.2.2.1).comp (f := fun z : ℝ × ℝ × ℝ≥0∞ => z.2.2) (x := z₀) continuous_snd.snd.continuousAt
  have hInv : ContinuousAt (fun z : ℝ × ℝ × ℝ≥0∞ => z.2.2.toReal⁻¹) z₀ :=
    (continuousAt_inv₀ hp0).comp (f := fun z : ℝ × ℝ × ℝ≥0∞ => z.2.2.toReal) (x := z₀) hP
  have hxParam : ContinuousAt xParam z₀ := ((continuous_fst.add continuous_snd.fst).continuousAt).prodMk hInv
  let U := xParam ⁻¹' interpBox o δ' ∩ {z : ℝ × ℝ × ℝ≥0∞ | z.2.1 ∈ V}
  have hU : U ∈ 𝓝 z₀ := inter_mem (hxParam (interpBox_mem_nhds o hδ')) (continuous_snd.fst.continuousAt hV)
  refine ⟨U,hU,W,hW,?_⟩
  intro z hzU g' hg' inst hz
  have hQ := hVW (show (z.2.1,g') ∈ V ×ˢ W from ⟨hzU.2,hg'⟩)
  have hn := hQ (xParam z) hzU.1
  exact (CompatibleOperator.normAt_region C (F (z.2.1,g')) hz.2.2) ▸ hn

end Chart

end Bost.Lafforgue
