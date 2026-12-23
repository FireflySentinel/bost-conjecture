module

public import Bost.Graph.Vanishing
public import Bost.Graph.General.Exhaustion
public import Bost.Graph.Degrees.Main
public import Bost.Graph.IdempotentReduction

@[expose] public section

namespace Bost.Graph

universe u w

theorem open_of_transfer (hT : Statement.TransferTheorem.{u, u, w}) :
    Statement.OpenTheorem.{u, w} :=
  open_of_compactlyGenerated (Degrees.compactlyGeneratedOpen_of_idempotentReduction
    (idempotentReduction hT bottConstruction cellsVanishing))

end Bost.Graph
