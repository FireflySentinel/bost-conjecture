module

public import Bost.Lafforgue.Poincare.EquivariantLocalApprox
public import Bost.Lafforgue.Poincare.EquivariantGluing

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem JA_almost_equivariant (K : Set (ℝ × ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.regionA z.1 z.2.1 z.2.2) (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (a : Fin N → ℂ × (V → Lam V)) (b : Fin N → ℂ × (V → Lam V))
      (c : Fin N → ℝ × ℝ × ℝ≥0∞ → ℂ),
      (∀ i, C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧ (∀ i, ContinuousOn (c i) K) ∧
      ∃ U ∈ 𝓝 g, ∀ g' ∈ U, ∀ z ∈ K, ∀ (_ : Fact (1 ≤ z.2.2)),
        C.EquivariantApproxAt z.1 z.2.2 (C.EhatA z.1 z.2.1 z.2.2) (C.JAAmb z.2.1) g' ε
          (fun i => c i z • a i) b := by
  exact C.JA_almost_equivariant_glue K hK hKr g ε (fun z hz => C.JA_almost_equivariant_local (hKr z hz) g ε hε)

theorem EhatA_zero_eq (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : C.EhatA s 0 p = C.Ehat s p := by
  apply Submodule.ext
  intro x
  have h := C.th_carrier_iff (α := 0) x
  simp only [neg_zero, C.th_thetaAmb_zero_left] at h
  have he : C.Eamb (s + 0) p = C.Eamb s p := congrArg (fun t => C.Eamb t p) (add_zero s)
  rw [he] at h
  exact h.trans (C.Ehat_iff_Eamb x).symm

theorem Jop_almost_equivariant (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.region z.1 z.2) (g : Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (a : Fin N → ℂ × (V → Lam V)) (b : Fin N → ℂ × (V → Lam V))
      (c : Fin N → ℝ × ℝ≥0∞ → ℂ),
      (∀ i, C.IsTestF (a i).2 ∧ C.IsTestF (b i).2) ∧ (∀ i, ContinuousOn (c i) K) ∧
      ∃ U ∈ 𝓝 g, ∀ g' ∈ U, ∀ z ∈ K, ∀ (_ : Fact (1 ≤ z.2)),
        C.EquivariantApproxAt z.1 z.2 (C.Ehat z.1 z.2) C.JAmb g' ε (fun i => c i z • a i) b := by
  let φ : ℝ × ℝ≥0∞ → ℝ × ℝ × ℝ≥0∞ := fun z => (z.1, 0, z.2)
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  have hKr' : ∀ w ∈ φ '' K, C.regionA w.1 w.2.1 w.2.2 := by
    rintro w ⟨z, hz, rfl⟩
    have hr := hKr z hz
    exact ⟨hr.2.2.1.le, le_rfl, by simpa [φ] using hr⟩
  obtain ⟨N, a, b, c, hab, hc, U, hU, ha⟩ := C.JA_almost_equivariant (φ '' K) (hK.image hφ) hKr' g ε hε
  refine ⟨N, a, b, fun i z => c i (φ z), hab, fun i => (hc i).comp hφ.continuousOn (mapsTo_image φ K),
    U, hU, fun g' hg' z hz hfact => ?_⟩
  have h : C.EquivariantApproxAt z.1 z.2 (C.EhatA z.1 0 z.2) (C.JAAmb 0) g' ε (fun i => c i (φ z) • a i) b :=
    ha g' hg' (φ z) ⟨z,hz,rfl⟩ hfact
  rw [C.EhatA_zero_eq, C.JAAmb_zero] at h
  exact h

end Chart

end Bost.Lafforgue
