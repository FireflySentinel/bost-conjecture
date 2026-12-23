module

public import Bost.Criterion.Haar.TopExact
public import Bost.Criterion.Haar.FiniteAssembly
public import Bost.Criterion.Haar.LiftTelescope
public import Bost.Criterion.Haar.Assembly
public import Bost.KK.Proper.TopLifting
public import Bost.KK.Orbit.OpenSubgroupSuspension

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

open Analytic.Approximation KK.Orbit

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
    {F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v}} [F.Additive]
    (p : Top.Family S F)

attribute [local instance] Top.group

omit [ProperSMul G S] in
theorem Top.Family.finite_bijective (hF : ConeExact F)
    (ho : ∀ (A : Obj.{u} 𝕜 G) (U : CompactOpenStage G),
      IsAssemblyIso (V := Top.functor S) (F := F) p.assemble (Orbit.stage A U))
    (hX : FiniteStage X) : Function.Bijective (p.assemble X) :=
  finite_assembly (V := Top.functor S) (F := F) p.assemble p.naturality
    (Top.coneExact S) hF ho hX 0

theorem Top.Family.telescope_bijective (T : Sequence X)
    [PreservesColimit (Discrete.functor T.X) F]
    (hs : ∀ U : CompactOpenStage G, ∃ m, T.SplitAfter (restrictions U) m)
    (hi : ∀ n, Function.Bijective (p.assemble (T.X n)))
    (he : Function.Surjective (F.map T.evaluate) ∧
      Exact (F.map (telescopeMap T.X T.r)) (F.map T.evaluate)) :
    Function.Bijective (p.assemble X) :=
  bijective_of_telescope T F (Top.functor S) p.assemble p.naturality hi
    (KK.Proper.top_lift_stage S T hs) he.1 (fun x => (he.2 x).mp)



omit [ProperSMul G S] in
theorem Top.Family.orbit_iso (ho : ∀ (U : CompactOpenStage G)
    (D : Obj.{u} 𝕜 (acting U)),
    Function.Bijective (p.assemble (indObj (liftOpenSubgroup G U.val) D)))
    (A : Obj.{u} 𝕜 G) (U : CompactOpenStage G) :
    IsAssemblyIso (V := Top.functor S) (F := F) p.assemble (Orbit.stage A U) := by
  intro n
  let H := liftOpenSubgroup G U.val
  let D := A.res (acting U)
  let e : indObj H (D.suspN n) ≅ (functorIterate suspension n).obj (Orbit.stage A U) :=
    indSuspensionIso H D n ≪≫ (suspensionN n).mapIso (twistIso H A) ≪≫
      (suspensionIterateIso n).app (Orbit.stage A U)
  exact bijective_iso (V := Top.functor S) (F := F) p.assemble p.naturality e (ho U _)


end Bost.Criterion.Haar
