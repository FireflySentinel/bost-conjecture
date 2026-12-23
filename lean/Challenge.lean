module

public import Definitions.Statement.AssemblyIso
public import Definitions.Statement.Theorems

@[expose] public section

namespace Bost

universe u v w

theorem bost : Statement.AssemblyIso.{u,v} ℝ ∧ Statement.AssemblyIso.{u,v} ℂ := by
  sorry

theorem open_theorem : Statement.OpenTheorem.{u,w} := by
  sorry

theorem transfer_theorem : Statement.TransferTheorem.{u,v,w} := by
  sorry

end Bost
