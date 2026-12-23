module

public import Bost.Graph.Open
public import Bost.Index.TransferTypeZero
public import Bost.Paper.Criterion
public import Bost.Paper.AssemblyIso
public import Bost.Paper.Complete
public import Bost.Criterion.Gamma.ProperDescentAssembly

@[expose] public section

namespace Bost

universe u v w

theorem transfer_theorem : Statement.TransferTheorem.{u,v,w} :=
  Index.transfer

theorem open_theorem : Statement.OpenTheorem.{u,w} :=
  Graph.open_of_transfer transfer_theorem

theorem bost : Statement.AssemblyIso.{u,v} ℝ ∧ Statement.AssemblyIso.{u,v} ℂ :=
  Paper.assemblyIso_of_remaining (Paper.bostTheorem_of_remaining
    (Paper.bostTheorem_of_smallGroup.{u} Criterion.Gamma.nonempty_properDescent.{u,0}))

end Bost
