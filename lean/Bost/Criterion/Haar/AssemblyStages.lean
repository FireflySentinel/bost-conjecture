module

public import Bost.Criterion.Haar.AssemblyTelescope

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

open KK.Orbit Analytic.Approximation

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

variable (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

theorem assemble_of_compact_telescope (h : WeakVanishingAt.{u,v} 𝕜 μ)
    {A : Obj.{u} 𝕜 G} (T : Sequence A)
    (hc : ∀ (K : Subgroup G) (hK : IsCompact (K : Set G)),
      letI : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
      ∃ m, T.SplitAfter (res K) m)
    (hi : ∀ n, Function.Bijective ((family μ S).assemble (T.X n)))
    (hl : ∀ x : Top.space S A, ∃ (n : ℕ) (y : Top.space S (T.X n)),
      Top.map S (T.e n) y = x) :
    Function.Bijective ((family μ S).assemble A) := by
  have := lift_preserves μ 0 T.X
  have he := lift_telescope_compact μ h T hc
  exact bijective_of_telescope T (lift μ 0) (Top.functor S)
    (family μ S).assemble (family μ S).naturality hi hl he.1 (fun x => (he.2 x).mp)

theorem assemble_from_induced (h : WeakVanishingAt.{u,v} 𝕜 μ)
    (ho : ∀ (U : CompactOpenStage G) (D : Obj.{u} 𝕜 (acting U)),
      Function.Bijective ((family μ S).assemble (indObj (liftOpenSubgroup G U.val) D)))
    (A : Obj.{u} 𝕜 G) : Function.Bijective ((family μ S).assemble A) := by
  let T := tower finitePresentation A
  have hs : ∀ U : CompactOpenStage G, ∃ m, T.SplitAfter (restrictions U) m :=
    fun U => ⟨_,tower_split finitePresentation A U⟩
  have hi (n : ℕ) : Function.Bijective ((family μ S).assemble (T.X n)) :=
    (family μ S).finite_bijective (lift_exact μ 0)
      ((family μ S).orbit_iso ho) (tower_generated finitePresentation A n)
  have := lift_preserves μ 0 T.X
  exact (family μ S).telescope_bijective T hs hi (lift_telescope μ h T hs)


end Bost.Criterion.Haar
