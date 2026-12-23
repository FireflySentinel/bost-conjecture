module

public import Bost.RealComplex.CompareK
public import Bost.RealComplex.Inclusion

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop WithLp

namespace Bost.RealComplex

variable (V : Type*) [NonUnitalNormedRing V] [NormedSpace ℂ V] [IsScalarTower ℂ V V]
    [SMulCommClass ℂ V V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ V V]
    [SMulCommClass ℝ V V]

variable [CompleteSpace V] (j : ℤ)

attribute [local irreducible] kEquiv Bost.TopK.map

theorem kernel_square (x : K ℝ (BanachUnitization ℂ V) j) :
    kEquiv j (map (augC V) j x) =
      map (scalarQuotient ℂ («I» := V)) j (kEquiv j x) :=
  kEquiv_natural (scalarQuotient ℂ («I» := V)) (augC V) (fun _ => rfl) x

end Bost.RealComplex
