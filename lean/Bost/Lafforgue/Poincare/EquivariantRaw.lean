module

public import Bost.Lafforgue.Poincare.ActionPairing
public import Bost.Lafforgue.Poincare.EquivariantFar

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def radialRaw (u : V) (f : V → Lam V) : V → Lam V :=
  C.frmT (C.radialAt u (C.unfrm f))

theorem actRaw_Kraw (g : Q) (f : V → Lam V) : C.actRaw g (C.Kraw f) = C.Kraw (C.actRaw g f) := by
  simp only [actRaw, Kraw, C.unfrm_frmT, C.act_Kloc]

theorem actRaw_Eraw (g : Q) (f : V → Lam V) : C.actRaw g (C.Eraw f) = C.Eraw (C.actRaw g f) := by
  simp only [actRaw, Eraw, C.unfrm_frmT, C.act_Eloc]

omit [MeasurableSpace V] [BorelSpace V] in
theorem actRaw_radialRaw (g : Q) (u : V) (f : V → Lam V) :
    C.actRaw g (C.radialRaw u f) = C.radialRaw (g • u) (C.actRaw g f) := by
  simp only [actRaw, radialRaw, C.unfrm_frmT, C.act_radialAt]

omit [MeasurableSpace V] [BorelSpace V] in
theorem actRaw_inv_cancel (g : Q) (f : V → Lam V) : C.actRaw g (C.actRaw g⁻¹ f) = f := by
  rw [C.pt_actRaw_mul, mul_inv_cancel, actRaw, pt_act_one, C.frmT_unfrm]

theorem Jraw_conj_snd (g : Q) (c : ℂ) (f : V → Lam V) :
    C.actRaw g (C.Jraw (c, C.actRaw g⁻¹ f)).2 = C.Kraw f + C.radialRaw (g • (0 : V)) (C.Eraw f) := by
  rw [C.Jraw_eq]
  change C.actRaw g (C.Kraw (C.actRaw g⁻¹ f) + C.radialRaw 0 (C.Eraw (C.actRaw g⁻¹ f))) = _
  rw [C.pt_actRaw_add, C.actRaw_Kraw, C.actRaw_radialRaw, C.actRaw_Eraw, C.actRaw_inv_cancel]

theorem Jraw_conj_fst (g : Q) (c : ℂ) (f : V → Lam V) :
    (C.Jraw (c, C.actRaw g⁻¹ f)).1 = evalZero (C.Eloc (C.unfrm f) 0 (g • (0 : V))) := by
  simp only [C.Jraw_eq, E0raw, actRaw, C.unfrm_frmT, ← C.act_Eloc]
  simp only [TForm.act, TForm.pullback, inv_inv, evalZero, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem Jraw_conj_fst_far (ρ : ℝ) : ∃ N : ℝ, ∀ (g : Q), ‖g • (0 : V)‖ ≤ ρ →
    ∀ (f : V → Lam V), (∀ A, ‖A‖ ≤ N → f A = 0) →
    (C.Jraw (0, C.actRaw g⁻¹ f)).1 = (C.Jraw (0, f)).1 := by
  obtain ⟨r,hr⟩ := C.Eraw_propagation
  refine ⟨|ρ| + |r|,fun g hg f hf => ?_⟩
  have hu : C.Eraw f (g • (0 : V)) = 0 := by
    apply hr f (g • (0 : V))
    intro z hz
    apply hf
    have h := C.dist_triangle 0 (g • (0 : V)) z
    rw [C.dist_zero_left, C.dist_zero_left] at h
    linarith [le_abs_self r, le_abs_self ρ]
  have h0 : C.Eraw f 0 = 0 := by
    apply hr f 0
    intro z hz
    apply hf
    rw [C.dist_zero_left] at hz
    linarith [abs_nonneg ρ, le_abs_self r]
  have he (u : V) (h : C.Eraw f u = 0) : C.Eloc (C.unfrm f) 0 u = 0 := by
    have hh := C.eqf_unfrm_eq_zero h 0
    simpa only [Eraw, C.unfrm_frmT] using hh
  rw [C.Jraw_conj_fst, C.Jraw_eq, E0raw, he _ hu, he _ h0]

theorem Jraw_conj_far (K : Set (ℝ × ℝ≥0∞)) (hK : IsCompact K)
    (hKr : ∀ z ∈ K, C.region z.1 z.2) (ρ ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℝ, ∀ (g : Q), ‖g • (0 : V)‖ ≤ ρ → ∀ z ∈ K, ∀ f : V → Lam V,
      MemLp (fun A => wt z.1 A • f A) z.2 C.vol → (∀ A, ‖A‖ ≤ N → f A = 0) →
      eLpNorm (fun A => wt z.1 A • (C.actRaw g (C.Jraw (0, C.actRaw g⁻¹ f)).2 A -
        (C.Jraw (0, f)).2 A)) z.2 C.vol ≤ ENNReal.ofReal ε * eLpNorm (fun A => wt z.1 A • f A) z.2 C.vol := by
  obtain ⟨N,hN⟩ := C.far_field K hK hKr ρ ε hε
  refine ⟨N,fun g hg z hz f hf hfN => ?_⟩
  rw [C.Jraw_conj_snd, C.Jraw_eq]
  simpa only [Pi.add_apply, add_sub_add_left_eq_sub, radialRaw] using hN (g • (0 : V)) hg z hz f hf hfN

end Chart

end Bost.Lafforgue
