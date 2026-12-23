module

public import Bost.KK.Proper.Sequential
public import Bost.KK.Orbit.OpenSubgroupInducedCoefficientAssembly

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}


theorem stage_local (X : Obj.{u} 𝕜 G) (U : CompactOpenStage G) :
    Sequential (Orbit.stage X U) := by
  let H := liftOpenSubgroup G U.val
  have h : Sequential (indObj H (X.res H.toSubgroup)) := by
    intro Y r hr P h0 hs
    obtain ⟨k,hk⟩ := hr U
    have hp (d n : ℕ) (hd : k ≤ n+d) (s : indObj H (X.res H.toSubgroup) ⟶ Y n) :
        P n s := by
      induction d generalizing n with
      | zero =>
        have hh : (res H.toSubgroup).map (r n) = 0 := hk n hd
        have hz : s ≫ r n = 0 := by
          apply (adjunction H _ _).injective
          rw [map_zero]
          change restriction H _ _ _ = 0
          unfold restriction
          erw [Functor.map_comp,hh,comp_zero,comp_zero]
        apply hs
        rw [hz]
        exact h0 _
      | succ d ih => exact hs n s (ih (n+1) (by omega) _)
    exact fun n s => hp k n (by omega) s
  intro Y r hr
  exact Sequential.iso h (twistIso H X) hr

end Bost.KK.Proper
