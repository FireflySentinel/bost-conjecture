module

public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

namespace Bost.Statement

def openCube (m : ℕ) : Set (Fin m → unitInterval) := (Cube.boundary (Fin m))ᶜ

end Bost.Statement
