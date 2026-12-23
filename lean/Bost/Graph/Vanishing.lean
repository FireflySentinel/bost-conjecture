module

public import Bost.Graph.Cells.Vanishing
public import Bost.Graph.Bott.Assembly
public import Bost.Graph.Bott.Exact.Continuous
public import Bost.Graph.Bott.Exact.Map
public import Bost.Graph.Bott.Exact.Exact
public import Bost.Graph.Bott.Scalar.Tower
public import Bost.Graph.Bott.Defect.Tower
public import Bost.Graph.Bott.Class.Iter
public import Bost.Graph.Bott.Propagation.Tower
public import Bost.Graph.Bott.Input.EntryWitness
public import Bost.Graph.Bott.Allowed.IdemFix
public import Bost.Graph.Bott.Input.PropagationInput

@[expose] public section

noncomputable section
open scoped Classical Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure

namespace Bost.Graph

universe u w

open Bost.Graph.Bott in
theorem bottConstruction : BottConstruction.{u, w} :=
  bottConstruction_of towerContinuous towerMap towerExact towerBoundary towerIsolated
    towerDefect classIter towerPropagates entryWitness allowedIdemFix propagationInput

end Bost.Graph
