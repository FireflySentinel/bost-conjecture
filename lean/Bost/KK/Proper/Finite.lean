module

public import Bost.KK.Proper.Induced
public import Bost.KK.Proper.SliceRetract
public import Bost.KK.Proper.Patch
public import Bost.KK.Proper.Retraction

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open Set Topology TopologicalSpace CategoryTheory

namespace Bost.KK.Proper

open Analytic Statement LocallyCompact Criterion.Haar

universe u v



variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

open Orbit

variable [T2Space G] [ProperSMul G Y] (𝕜 : Type) [RCLike 𝕜]

theorem slice_local (s : Slice G Y) (R : SubMulAction G Y) (h : (R : Set Y) ⊆ s.saturation) :
    Sequential (ideal 𝕜 R) := by
  have hm : Sequential (Orbit.stage (ideal 𝕜 R) s.index) := stage_local (ideal 𝕜 R) s.index
  intro X r hr
  exact Sequential.retract hm _ _ (s.separate_select (𝕜 := 𝕜) h) hr

omit [ProperSMul G Y] in
theorem empty_local (R : SubMulAction G Y) (h : ∀ y : Y, y ∉ R) : Sequential (ideal 𝕜 R) := by
  have hz : EquivHom.id (ideal 𝕜 R) = EquivHom.zero _ _ := by
    apply EquivHom.ext
    intro a
    apply forget_ext
    intro y
    exact (show (supported 𝕜 R) from a).prop y (h y)
  intro X r _ P h0 _ n a
  rw [← Category.id_comp a, ← ofHom_id, hz, ofHom_zero, Limits.zero_comp]
  exact h0 n

theorem cover_local (F : Finset (Patch G Y)) (R : SubMulAction G Y)
    (h : ∀ y ∈ R, ∃ p ∈ F, 1/2 < p.value y) : Sequential (ideal 𝕜 R) := by
  induction F using Finset.induction_on generalizing R with
  | empty =>
    apply empty_local
    intro y hy
    obtain ⟨p,hp,-⟩ := h y hy
    exact Finset.notMem_empty p hp
  | insert p F _ ih =>
    apply (p.split R).local_of_pair
    · exact slice_local 𝕜 p.slice _ (p.above_subset R)
    · apply ih
      intro y hy
      obtain ⟨q,hq,hv⟩ := h y hy.1
      rcases Finset.mem_insert.mp hq with he|hm
      · subst q
        exact (lt_asymm hy.2 hv).elim
      · exact ⟨q,hm,hv⟩
    · apply slice_local 𝕜 p.slice
      exact fun _ hy => p.above_subset R hy.1

theorem cocompact_local (K : Set Y) (hK : IsCompact K) (h : ∀ y : Y, ∃ g : G, g⁻¹ • y ∈ K) :
    Sequential (ideal 𝕜 (⊤ : SubMulAction G Y)) := by
  obtain ⟨F,hF⟩ := finite_cover K hK h
  exact cover_local 𝕜 F _ fun y _ => hF y

end Bost.KK.Proper
