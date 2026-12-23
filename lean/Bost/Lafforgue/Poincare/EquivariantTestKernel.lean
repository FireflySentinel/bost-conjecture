module

public import Bost.Lafforgue.Poincare.EquivariantFrameTransport

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution Pointwise

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

omit [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_unfrm {f : V → Lam V} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.unfrm f k) := by
  by_cases hk : k < Module.finrank ℝ V + 1
  · let P := (PiLp.proj (𝕜 := ℂ) 2 (fun j : Fin (Module.finrank ℝ V+1) => Fib V j) ⟨k,hk⟩).restrictScalars ℝ
    let F := ((toFib V k).symm.toLinearMap.toContinuousLinearMap).restrictScalars ℝ
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => F (P (f x))) := F.contDiff.comp (P.contDiff.comp hf)
    have he := funext (C.unfrm_apply_of_lt f hk)
    rw [he]
    exact CartanCalc.contDiff_cclm h1 C.contDiff_frame
  · rw [show C.unfrm f k = fun _ => 0 from funext (C.unfrm_apply_of_not_lt f hk)]
    exact contDiff_const

omit [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_frmT {ω : TForm V} (hω : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω k)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C.frmT ω) := by
  apply (contDiff_piLp 2).2
  intro k
  let := finiteDimensional_alt (V := V) (k : ℕ)
  let F := ((toFib V k).toLinearMap.toContinuousLinearMap).restrictScalars ℝ
  exact F.contDiff.comp (CartanCalc.contDiff_cclm (hω k) C.contDiff_frame_symm)

omit [MeasurableSpace V] [BorelSpace V] in
theorem isTestF_iff_contDiff_hasCompactSupport (f : V → Lam V) :
    C.IsTestF f ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f := by
  constructor
  · rintro ⟨ω,hω,rfl⟩
    exact ⟨C.contDiff_frmT (fun k => (hω k).1),C.pt_isTest_hasCompactSupport ω hω⟩
  · intro h
    refine ⟨C.unfrm f,fun k => ⟨C.contDiff_unfrm h.1 k,h.2.mono ?_⟩,(C.frmT_unfrm f).symm⟩
    exact fun x hx h0 => hx (C.eqf_unfrm_eq_zero h0 k)

end Chart

end Bost.Lafforgue
