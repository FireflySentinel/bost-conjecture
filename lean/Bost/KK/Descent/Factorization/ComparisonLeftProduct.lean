module

public import Bost.KK.Descent.Factorization.CycleComparison
public import Bost.KK.Descent.Factorization.CycleAlgebraDiagonal
public import Bost.KK.Descent.Factorization.ComparisonPerturbation
public import Bost.KK.Unit
public import Bost.Criterion.Universal.Morita

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory
open scoped Matrix

namespace Bost.KK.Factorization

open Analytic Statement RealCStar _root_.Bost.KK.Group
open TripleModule

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "P" => evenProjection c
local notation "Q" => (1-evenProjection c)
local notation "W" => EquivariantHilbertModule.hilbert (TripleModule.equiv c.E)

local instance comparisonLeftProductCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency false

theorem left_hom_class {Z Z' B : Obj.{u} 𝕜 G} (f : EquivHom Z Z') (d : Z'.Cycle B)
    (hd : Uniqueness.IsSA d) :
    ofHom f ≫ cls d=cls (d.homPullback f.toHom f.norm_le f.equivariant) := by
  obtain ⟨e,he,he'⟩ := exists_isKasparovProduct_homCycle
    Z'.admissible.2.1 Z.admissible.2.1 B.admissible.2.1 f.toHom f.norm_le f.equivariant d hd
  rw [ofHom_eq_of_isHomomorphismCycle f _ (isHomomorphismCycle_homCycle Z'.admissible.2.1 f.toHom f.norm_le f.equivariant),
    comp_eq_of_isKasparovProduct _ _ _ he]
  exact he'


end Bost.KK.Factorization
