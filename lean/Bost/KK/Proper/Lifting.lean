module

public import Bost.KK.Proper.FiberMap

@[expose] public noncomputable section

namespace Bost.KK.Proper

open Analytic Orbit MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}

open KKCone Analytic.Approximation

variable (T : Sequence A) (F : ∀ n, SkandalisFactorization (T.e n))
    (hs : ∀ U : CompactOpenStage G, ∃ m, T.SplitAfter (restrictions U) m)

include hs in
theorem fiber_steps :
    ∃ r : Steps (fun n => obj (F n).η), EventuallyZero r ∧
      ∀ n, ofHom (incl (F n).η) ≫ r n = ofHom (incl (F (n+1)).η) := by
  choose r hr he using fun n => fiber_map (F n) (F (n+1)) (T.r n) (T.comm n)
  refine ⟨r,?_,hr⟩
  intro U
  obtain ⟨m,σ,hσ⟩ := hs U
  refine ⟨m,?_⟩
  intro n hn
  exact fiber_zero (F n) (F (n+1)) (T.r n) (acting U) (σ (n+1))
    (hσ (n+1) (by omega)).1 (hσ n hn).2 (r n) (he n)

include hs in
theorem fiber_killed (hW : Sequential W) (β : W ⟶ A.susp) :
    ∃ n, β ≫ ofHom (incl (F n).η) = 0 := by
  obtain ⟨r,hr,he⟩ := fiber_steps T F hs
  let P := fun k (s : W ⟶ obj (F k).η) => β ≫ ofHom (incl (F k).η) = s →
    ∃ n, β ≫ ofHom (incl (F n).η) = 0
  have h0 (k) : P k 0 := fun h => ⟨k,h⟩
  have ht (k) (s : W ⟶ obj (F k).η) (h : P (k+1) (s ≫ r k)) : P k s := by
    intro h'
    apply h
    rw [← h',Category.assoc,he]
  exact hW hr P h0 ht 0 _ rfl

include hs in
theorem lift_stage (hW : Sequential W.susp) (β : W ⟶ A) :
    ∃ (n : ℕ) (α : W ⟶ T.X n), α ≫ T.e n = β := by
  let R := fun n => Classical.choice (nonempty_skandalisFactorization (T.e n))
  obtain ⟨n,hn⟩ := fiber_killed T R hs hW (suspension.map β)
  obtain ⟨γ,hγ⟩ := factor_susp (R n).η _ hn
  let a := suspension.preimage (X := W) (Y := (R n).src) γ
  refine ⟨n,a ≫ ofHom (R n).θ,?_⟩
  rw [Category.assoc,(R n).fac]
  apply suspension.map_injective
  erw [Functor.map_comp,show suspension.map a = γ from suspension.map_preimage _,
    suspension_map_ofHom]
  exact hγ

end Bost.KK.Proper
