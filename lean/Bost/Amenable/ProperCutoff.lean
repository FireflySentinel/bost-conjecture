module

public import Bost.KK.ProperSupportedObject
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.UrysohnsLemma

@[expose] public noncomputable section

open Set Topology
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov.ProperSupportedObject

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
    (P : ProperSupportedObject.{u,v} G) (R : SubMulAction G P.space)

theorem cutoff {K : Set P.space} (hK : IsCompact K) (hR : IsOpen (R : Set P.space))
    (hKR : K ⊆ R) :
    ∃ f : C₀(P.space,ℂ), (∀ x ∈ K, f x = 1) ∧ IsCompact (tsupport f) ∧
      tsupport f ⊆ R ∧ ∀ x, ‖f x‖ ≤ 1 := by
  obtain ⟨g,hg,hc,ht,hg'⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hR hKR
  let f : C₀(P.space,ℂ) := ⟨⟨fun x => (g x : ℂ),Complex.continuous_ofReal.comp g.continuous⟩,
    ((show HasCompactSupport g from hc).comp_left Complex.ofReal_zero).is_zero_at_infty⟩
  have he : tsupport f = tsupport g := by
    unfold tsupport
    congr 1
    ext x
    change (g x : ℂ) ≠ 0 ↔ g x ≠ 0
    simp
  refine ⟨f,?_,by rwa [he],by rwa [he],?_⟩
  · intro x hx
    change (g x : ℂ) = 1
    rw [show g x = (1 : ℝ) from hg hx, Complex.ofReal_one]
  · intro x
    change ‖(g x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg' x).1]
    exact (hg' x).2

end Bost.Amenable.HigsonKasparov.ProperSupportedObject
