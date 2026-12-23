module

public import Bost.Criterion.Simplicial.Theorem22
public import Bost.Criterion.Simplicial.ToTop
public import Bost.Criterion.Simplicial.Induce
public import Bost.Criterion.Simplicial.Colimit
public import Bost.Criterion.Simplicial.InducedLevel
public import Bost.Criterion.Simplicial.Induction
public import Bost.Criterion.Simplicial.InducedModel
public import Bost.KK.Excision.PairExcision


@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Criterion.Haar

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

local instance inducedBijectiveLocallyCompact : LocallyCompactSpace H := hH.locallyCompactSpace

local instance inducedBijectiveSecondCountable : SecondCountableTopology H :=
  inferInstanceAs (SecondCountableTopology {g : G | g ∈ H})

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

local instance inducedBijectiveVertices : ContinuousSMul H V :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedBijectiveSpace : ContinuousSMul H S :=
  ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩

local instance inducedBijectiveModel : ProperSMul G (S × E.Space) := properSMul_prod

local instance inducedBijectiveSuspension :
    (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G).IsEquivalence := {}

local instance inducedBijectiveSuspensionSubgroup :
    (KK.suspension : Obj.{max u v} ℂ H ⥤ Obj.{max u v} ℂ H).IsEquivalence := {}

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
  (B : Obj.{max u v} ℂ H)

omit [LocallyCompactSpace G] hc in
theorem indStab_shiftFunctorZero [LocallyCompactSpace G] :
    (indStab.{u,v} H μ).map ((shiftFunctorZero (Stabilized (G := H)) ℤ).hom.app (stab.obj B)) =
      (shiftFunctorZero (Stabilized (G := G)) ℤ).hom.app (stab.obj (B.ind.{u,v} H)) := by
  simp only [MeyerNest.Stable.shiftFunctorZero_stab,eqToIso.hom,eqToHom_app,eqToHom_map]
  rfl

omit [LocallyCompactSpace G] hc in
theorem indStab_shiftFunctorZero_inv [LocallyCompactSpace G] :
    (indStab.{u,v} H μ).map ((shiftFunctorZero (Stabilized (G := H)) ℤ).inv.app (stab.obj B)) =
      (shiftFunctorZero (Stabilized (G := G)) ℤ).inv.app (stab.obj (B.ind.{u,v} H)) := by
  simp only [MeyerNest.Stable.shiftFunctorZero_stab,eqToIso.inv,eqToHom_app,eqToHom_map]
  rfl

omit hc in
theorem indStab_stab {P Q : Obj.{max u v} ℂ H} (a : P ⟶ Q) :
    (indStab.{u,v} H μ).map (stab.map a) = stab.map ((ClosedInduction.indFunctor H μ).map a) :=
  MeyerNest.Stable.map_incl (ClosedInduction.indFunctor H μ) (indSuspNatIso H μ) 0 a

end Bost.Simplicial
